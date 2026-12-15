#include <bits/stdc++.h>
using namespace std;

static constexpr int MAX_W = 64;
static constexpr int MAX_H = 64;
static constexpr int MAX_CELLS = MAX_W * MAX_H;
static constexpr int MAX_N = 8;
static constexpr int INF = 1000000;

static constexpr int DX[4] = {0, 0, -1, 1};
static constexpr int DY[4] = {-1, 1, 0, 0};
static constexpr char DC[4] = {'U', 'D', 'L', 'R'};
static constexpr int PERP[4][2] = {{2, 3}, {2, 3}, {0, 1}, {0, 1}};

inline int dirIndex(char c) {
    if (c == 'U') return 0;
    if (c == 'D') return 1;
    if (c == 'L') return 2;
    return 3;
}

struct Player {
    int x = 0, y = 0, dir = 0, trailLen = 0, area = 0, deaths = 0;
};

int W, H, MAX_TURNS, N, ME, MOVE_MS, INIT_MS;
int CELLS;
uint64_t ROW_MASK;
uint64_t BORDER_COL_MASK;

pair<int, int> spawns[MAX_N];
int initDirs[MAX_N];
bool eliminated[MAX_N];
Player prevPlayers[MAX_N];
bool hasPrev = false;

int8_t protOwner[MAX_CELLS];
uint64_t otherProtMask[MAX_H];
uint64_t myProtMask[MAX_H];
uint64_t centerMask[MAX_H];
uint64_t edgeMask[MAX_H];

// Dynamic empirical rate tracking
double empRate = 2.7;
int lastCaptureTurn = 0;

struct GameState {
    int turn = 0;
    Player p[MAX_N];
    int8_t owner[MAX_CELLS];
    int8_t trail[MAX_CELLS];
    uint64_t ownerMask[MAX_N][MAX_H];
    uint64_t neutralMask[MAX_H];
    uint64_t trailMask[MAX_N][MAX_H];
    vector<int> trailCells[MAX_N];
};

inline bool inb(int x, int y) {
    return (unsigned)x < (unsigned)W && (unsigned)y < (unsigned)H;
}

inline int idx(int x, int y) {
    return y * W + x;
}

// Branchless Kogge-Stone horizontal flood-fill across contiguous 1-bits of `open`
inline uint64_t floodRow(uint64_t r, uint64_t open) {
    uint64_t m = open;
    r |= (r << 1) & m; m &= (m << 1);
    r |= (r << 2) & m; m &= (m << 2);
    r |= (r << 4) & m; m &= (m << 4);
    r |= (r << 8) & m; m &= (m << 8);
    r |= (r << 16) & m; m &= (m << 16);
    r |= (r << 32) & m;

    m = open;
    r |= (r >> 1) & m; m &= (m >> 1);
    r |= (r >> 2) & m; m &= (m >> 2);
    r |= (r >> 4) & m; m &= (m >> 4);
    r |= (r >> 8) & m; m &= (m >> 8);
    r |= (r >> 16) & m; m &= (m >> 16);
    r |= (r >> 32) & m;
    return r;
}

struct CaptureEval {
    int totalCells = 0;
    int neutralCells = 0;
    int enemyCells[MAX_N] = {};
    double weightedGain = 0.0;
};

double cellWeight[MAX_N];
double neutralWeight = 1.0;
double centerBonusW = 0.0;
double edgeBonusW = 0.0;
int criticalTarget = -1;

// Exact bitboard flood-fill matching game.py's _enclosed() bit-for-bit (~0.5 microseconds!)
CaptureEval evalCaptureBitboard(const GameState& st, int pid, const uint64_t extraTrail[MAX_H],
                                bool includeExistingTrail, const uint64_t exclProt[MAX_H],
                                uint64_t outCapMask[MAX_H] = nullptr) {
    uint64_t open[MAX_H] = {};
    uint64_t reach[MAX_H] = {};
    const uint64_t* ownM = st.ownerMask[pid];
    const uint64_t* trM = st.trailMask[pid];

    for (int y = 0; y < H; y++) {
        uint64_t w = ownM[y] | extraTrail[y];
        if (includeExistingTrail) w |= trM[y];
        open[y] = (~w) & ROW_MASK;
    }

    reach[0] = open[0];
    reach[H - 1] = open[H - 1];
    for (int y = 1; y < H - 1; y++) {
        uint64_t b = open[y] & BORDER_COL_MASK;
        reach[y] = b ? floodRow(b, open[y]) : 0ULL;
    }

    bool changed = true;
    while (changed) {
        changed = false;
        for (int y = 1; y < H; y++) {
            uint64_t add = reach[y - 1] & open[y] & (~reach[y]);
            if (add) {
                reach[y] = floodRow(reach[y] | add, open[y]);
                changed = true;
            }
        }
        for (int y = H - 2; y >= 0; y--) {
            uint64_t add = reach[y + 1] & open[y] & (~reach[y]);
            if (add) {
                reach[y] = floodRow(reach[y] | add, open[y]);
                changed = true;
            }
        }
    }

    CaptureEval res;
    int centerHits = 0;
    int edgeHits = 0;
    for (int y = 0; y < H; y++) {
        uint64_t cap = (~reach[y]) & (~ownM[y]) & (~exclProt[y]) & ROW_MASK;
        if (outCapMask) outCapMask[y] = cap;
        if (!cap) continue;
        res.totalCells += __builtin_popcountll(cap);
        res.neutralCells += __builtin_popcountll(cap & st.neutralMask[y]);
        for (int e = 0; e < N; e++) {
            if (e == pid) continue;
            res.enemyCells[e] += __builtin_popcountll(cap & st.ownerMask[e][y]);
        }
        if (pid == ME) {
            if (centerBonusW > 0.0) centerHits += __builtin_popcountll(cap & centerMask[y]);
            if (edgeBonusW > 0.0) edgeHits += __builtin_popcountll(cap & edgeMask[y]);
        }
    }
    if (pid == ME) {
        res.weightedGain = res.neutralCells * neutralWeight
                           + centerHits * centerBonusW
                           + edgeHits * edgeBonusW;
        for (int e = 0; e < N; e++) {
            if (e == ME) continue;
            res.weightedGain += res.enemyCells[e] * cellWeight[e];
        }
    } else {
        res.weightedGain = (double)res.totalCells;
    }
    return res;
}

// Per-turn precomputed BFS arrays
int enemyDist[MAX_N][MAX_CELLS];
int minEnemyDist[MAX_CELLS];
int minEnemyDistSafe[MAX_CELLS];
int minEnemyDistExcl[MAX_N][MAX_CELLS];
int enemyHomeDist[MAX_N];
int enemyHomeCell[MAX_N];
int enemyPotCap[MAX_N];
int enemyStealFromMe[MAX_N];
uint64_t enemyCapMask[MAX_N][MAX_H];
uint64_t enemyRetMask[MAX_N][MAX_H];
uint64_t stableHomeMask[MAX_H];

int myDist[MAX_CELLS];
int myFirstDir[MAX_CELLS];
int distToMyHome[MAX_CELLS];
int distToStableHome[MAX_CELLS];

// Exact 2-state directional BFS for player `pid`: state = (cell << 1) | cleared
void computePlayerDist(const GameState& st, int pid, int outDist[MAX_CELLS],
                       int* outHomeDist, int* outHomeCell, uint64_t outRetMask[MAX_H]) {
    static int q[MAX_CELLS * 2 + 8];
    static int d2[MAX_CELLS * 2];
    static int par2[MAX_CELLS * 2];
    const int totalStates = CELLS * 2;
    for (int i = 0; i < totalStates; i++) {
        d2[i] = INF;
        par2[i] = -1;
    }
    for (int i = 0; i < CELLS; i++) outDist[i] = INF;
    if (outRetMask) memset(outRetMask, 0, sizeof(uint64_t) * H);

    const Player& pl = st.p[pid];
    int sx = pl.x, sy = pl.y, sdir = pl.dir;
    int startCleared = (pl.trailLen == 0) ? 1 : 0;

    int head = 0, tail = 0;
    int hDist = (pl.trailLen == 0) ? 0 : INF;
    int hCell = idx(sx, sy);
    int hState = -1;

    for (int d = 0; d < 4; d++) {
        if (d == (sdir ^ 1)) continue;
        int nx = sx + DX[d], ny = sy + DY[d];
        if (!inb(nx, ny)) continue;
        int nk = idx(nx, ny);
        if (!startCleared && st.trail[nk] == pid) continue;
        int nc = startCleared || (st.owner[nk] == pid) ? 1 : 0;
        int stId = (nk << 1) | nc;
        if (!startCleared && nc && hDist == INF) {
            hDist = 1;
            hCell = nk;
            hState = stId;
        }
        if (d2[stId] == INF) {
            d2[stId] = 1;
            par2[stId] = -1;
            if (1 < outDist[nk]) outDist[nk] = 1;
            q[tail++] = stId;
        }
    }

    while (head < tail) {
        int cur = q[head++];
        int dist = d2[cur];
        int k = cur >> 1;
        int cl = cur & 1;
        int x = k % W, y = k / W;
        int ndist = dist + 1;

        for (int d = 0; d < 4; d++) {
            int nx = x + DX[d], ny = y + DY[d];
            if (!inb(nx, ny)) continue;
            int nk = idx(nx, ny);
            if (!cl && st.trail[nk] == pid) continue;
            int nc = cl || (st.owner[nk] == pid) ? 1 : 0;
            int stId = (nk << 1) | nc;
            if (!cl && nc && hDist == INF) {
                hDist = ndist;
                hCell = nk;
                hState = stId;
            }
            if (d2[stId] == INF) {
                d2[stId] = ndist;
                par2[stId] = cur;
                if (ndist < outDist[nk]) outDist[nk] = ndist;
                q[tail++] = stId;
            }
        }
    }

    if (outRetMask && hState != -1) {
        int cur = par2[hState];
        while (cur != -1) {
            int ck = cur >> 1;
            outRetMask[ck / W] |= (1ULL << (ck % W));
            cur = par2[cur];
        }
    }

    if (outHomeDist) *outHomeDist = hDist;
    if (outHomeCell) *outHomeCell = hCell;
}

void computeMyDist(const GameState& st) {
    static int q[MAX_CELLS + 8];
    for (int i = 0; i < CELLS; i++) {
        myDist[i] = INF;
        myFirstDir[i] = -1;
    }
    const Player& me = st.p[ME];
    int head = 0, tail = 0;
    for (int d = 0; d < 4; d++) {
        if (d == (me.dir ^ 1)) continue;
        int nx = me.x + DX[d], ny = me.y + DY[d];
        if (!inb(nx, ny)) continue;
        int nk = idx(nx, ny);
        if (st.trail[nk] == ME) continue;
        if (myDist[nk] == INF) {
            myDist[nk] = 1;
            myFirstDir[nk] = d;
            q[tail++] = nk;
        }
    }
    while (head < tail) {
        int k = q[head++];
        int dist = myDist[k];
        int fdir = myFirstDir[k];
        int x = k % W, y = k / W;
        for (int d = 0; d < 4; d++) {
            int nx = x + DX[d], ny = y + DY[d];
            if (!inb(nx, ny)) continue;
            int nk = idx(nx, ny);
            if (st.trail[nk] == ME) continue;
            if (myDist[nk] == INF) {
                myDist[nk] = dist + 1;
                myFirstDir[nk] = fdir;
                q[tail++] = nk;
            }
        }
    }
}

void computeDistToHomeMask(const GameState& st, const uint64_t homeMask[MAX_H], int outDist[MAX_CELLS]) {
    static int q[MAX_CELLS + 8];
    int head = 0, tail = 0;
    for (int y = 0; y < H; y++) {
        uint64_t hm = homeMask[y];
        for (int x = 0; x < W; x++) {
            int k = y * W + x;
            if ((hm >> x) & 1ULL) {
                outDist[k] = 0;
                q[tail++] = k;
            } else {
                outDist[k] = INF;
            }
        }
    }
    while (head < tail) {
        int k = q[head++];
        int dist = outDist[k];
        int x = k % W, y = k / W;
        for (int d = 0; d < 4; d++) {
            int nx = x + DX[d], ny = y + DY[d];
            if (!inb(nx, ny)) continue;
            int nk = idx(nx, ny);
            if (st.trail[nk] == ME) continue;
            if (outDist[nk] == INF) {
                outDist[nk] = dist + 1;
                q[tail++] = nk;
            }
        }
    }
}

void computeWeights(const GameState& st) {
    int remTurns = MAX_TURNS - st.turn;
    neutralWeight = 1.0;

    if (N == 2) {
        // 1v1: aggressive opponent-territory stealing shrinks enemy frontier & launchpads!
        centerBonusW = 0.0;
        edgeBonusW = 0.0;
        int opp = 1 - ME;
        criticalTarget = opp;
        double phase = min(1.0, st.turn / 100.0);
        cellWeight[opp] = 2.50 + 0.45 * phase;
        cellWeight[ME] = 0.0;
    } else {
        // 4-player Melee: early center control + rank-aware rival targeting!
        centerBonusW = (st.turn < 140) ? (0.17 * (1.0 - st.turn / 140.0)) : 0.0;
        edgeBonusW = (st.turn >= 50 && remTurns > 50) ? 0.06 : 0.0;

        int myArea = st.p[ME].area;
        vector<pair<int, int>> opps;
        for (int e = 0; e < N; e++) {
            if (e == ME || eliminated[e]) continue;
            opps.push_back({st.p[e].area, e});
        }
        sort(opps.rbegin(), opps.rend());

        criticalTarget = opps.empty() ? -1 : opps[0].second;
        int justAbove = -1;
        for (auto [ar, e] : opps) {
            if (ar >= myArea) justAbove = e;
        }
        if (justAbove != -1 && remTurns <= 110) {
            criticalTarget = justAbove;
        }

        double lateBoost = (remTurns <= 100) ? 0.48 : ((remTurns <= 200) ? 0.22 : 0.0);
        for (int e = 0; e < N; e++) {
            if (e == ME) {
                cellWeight[e] = 0.0;
                continue;
            }
            if (eliminated[e]) {
                cellWeight[e] = 1.05;
                continue;
            }
            int diff = st.p[e].area - myArea;
            if (e == criticalTarget) {
                cellWeight[e] = 1.95 + lateBoost;
            } else if (!opps.empty() && e == opps[0].second) {
                cellWeight[e] = 1.85 + lateBoost * 0.65;
            } else if (diff >= -95) {
                cellWeight[e] = 1.55 + lateBoost * 0.30;
            } else {
                cellWeight[e] = 1.16;
            }
        }
    }
}

struct Step1Risk {
    bool legal = false;
    bool instantCleanKill = false;
    int killedEnemy = -1;
    bool canBeCutByEnemy = false;
    bool canHeadOnWithNoTrailEnemy = false;
    bool canHeadOnWithAnyEnemy = false;
    bool canBeTrappedIn2 = false;
    bool mutualKill = false;
    int headOnEnemy = -1;
};

Step1Risk analyzeStep1(const GameState& st, int d) {
    Step1Risk r;
    const Player& me = st.p[ME];
    if (d == (me.dir ^ 1)) return r;
    int nx = me.x + DX[d], ny = me.y + DY[d];
    if (!inb(nx, ny)) return r;
    int nk = idx(nx, ny);
    if (st.trail[nk] == ME) return r;
    r.legal = true;

    int myCur = idx(me.x, me.y);
    int trOwner = st.trail[nk];
    if (trOwner >= 0 && trOwner != ME) {
        r.killedEnemy = trOwner;
    }

    for (int e = 0; e < N; e++) {
        if (e == ME || eliminated[e]) continue;
        const Player& ep = st.p[e];
        int eCur = idx(ep.x, ep.y);
        for (int ed = 0; ed < 4; ed++) {
            if (ed == (ep.dir ^ 1)) continue;
            int ex = ep.x + DX[ed], ey = ep.y + DY[ed];
            if (!inb(ex, ey)) continue;
            int ek = idx(ex, ey);
            if (st.trail[ek] == e) continue;

            bool headOn = (ek == nk) || (nk == eCur && ek == myCur);
            if (headOn) {
                r.canHeadOnWithAnyEnemy = true;
                r.headOnEnemy = e;
                if (ep.trailLen <= 2) r.canHeadOnWithNoTrailEnemy = true;
                if (r.killedEnemy == e) r.mutualKill = true;
            }
            if (st.trail[ek] == ME) {
                r.canBeCutByEnemy = true;
            }
        }
    }

    if (r.killedEnemy != -1 && !r.canBeCutByEnemy && !r.canHeadOnWithAnyEnemy) {
        r.instantCleanKill = true;
    }

    // 2-ply close-quarters fork/trap check
    if (!r.canBeCutByEnemy && !r.canHeadOnWithAnyEnemy && st.owner[nk] != ME) {
        for (int e = 0; e < N; e++) {
            if (e == ME || eliminated[e] || e == r.killedEnemy) continue;
            const Player& ep = st.p[e];
            if (abs(ep.x - nx) + abs(ep.y - ny) > 4) continue;
            for (int ed = 0; ed < 4; ed++) {
                if (ed == (ep.dir ^ 1)) continue;
                int ex = ep.x + DX[ed], ey = ep.y + DY[ed];
                if (!inb(ex, ey)) continue;
                int ek = idx(ex, ey);
                if (st.trail[ek] == e) continue;
                bool eCleared = (ep.trailLen == 0) || (st.owner[ek] == e);

                bool eCutsOnTurn2 = false;
                for (int ed2 = 0; ed2 < 4; ed2++) {
                    if (ed2 == (ed ^ 1)) continue;
                    int ex2 = ex + DX[ed2], ey2 = ey + DY[ed2];
                    if (!inb(ex2, ey2)) continue;
                    int ek2 = idx(ex2, ey2);
                    if (!eCleared && st.trail[ek2] == e) continue;
                    if (ek2 == nk || st.trail[ek2] == ME) {
                        eCutsOnTurn2 = true;
                        break;
                    }
                }
                if (eCutsOnTurn2) {
                    r.canBeTrappedIn2 = true;
                    break;
                }

                bool hasSafe2 = false;
                for (int d2 = 0; d2 < 4; d2++) {
                    if (d2 == (d ^ 1)) continue;
                    int nx2 = nx + DX[d2], ny2 = ny + DY[d2];
                    if (!inb(nx2, ny2)) continue;
                    int nk2 = idx(nx2, ny2);
                    if (st.trail[nk2] == ME) continue;
                    bool headOn2 = false;
                    for (int ed2 = 0; ed2 < 4; ed2++) {
                        if (ed2 == (ed ^ 1)) continue;
                        int ex2 = ex + DX[ed2], ey2 = ey + DY[ed2];
                        if (!inb(ex2, ey2)) continue;
                        int ek2 = idx(ex2, ey2);
                        if (!eCleared && st.trail[ek2] == e) continue;
                        if (ek2 == nk2 || (nk2 == ek && ek2 == nk)) {
                            headOn2 = true;
                            break;
                        }
                    }
                    if (!headOn2) {
                        hasSafe2 = true;
                        break;
                    }
                }
                if (!hasSafe2) {
                    r.canBeTrappedIn2 = true;
                    break;
                }
            }
            if (r.canBeTrappedIn2) break;
        }
    }

    return r;
}

inline double futureValue(int remAfter, double rRate, bool meleeEndgame) {
    if (meleeEndgame) {
        if (remAfter <= 3) return 0.0;
        if (remAfter <= 13) return (remAfter - 3) * rRate * 0.42;
        if (remAfter <= 26) return 10.0 * rRate * 0.42 + (remAfter - 13) * rRate * 0.96;
        return (remAfter - 4.0) * rRate;
    }
    if (remAfter <= 2) return 0.0;
    if (remAfter >= 22) return remAfter * rRate;
    double frac = (remAfter - 2) / 20.0;
    return remAfter * rRate * (0.30 + 0.70 * frac);
}

int traceReturn(const GameState& st, int cx, int cy, int cdir,
                uint64_t extraMask[MAX_H], int preferDir, int maxSteps,
                int& outMinEnemyOnPath, int& outHomeCell, bool safestTieBreak, bool useStable) {
    int steps = 0;
    int x = cx, y = cy, dir = cdir;
    outMinEnemyOnPath = INF;
    outHomeCell = -1;
    const uint64_t* homeMask = useStable ? stableHomeMask : st.ownerMask[ME];
    const int* distH = useStable ? distToStableHome : distToMyHome;
    const int* eDistArr = useStable ? minEnemyDistSafe : minEnemyDist;

    auto isHome = [&](int tx, int ty) -> bool {
        return ((homeMask[ty] >> tx) & 1ULL) != 0;
    };

    if (preferDir >= 0 && preferDir != (dir ^ 1)) {
        int sx = x, sy = y;
        int ssteps = 0;
        int sMinE = INF;
        int pathCells[MAX_W + MAX_H];
        while (ssteps < maxSteps) {
            int nx = sx + DX[preferDir], ny = sy + DY[preferDir];
            if (!inb(nx, ny)) break;
            int nk = idx(nx, ny);
            if (st.trail[nk] == ME || ((extraMask[ny] >> nx) & 1ULL)) break;
            ssteps++;
            if (isHome(nx, ny)) {
                outHomeCell = nk;
                outMinEnemyOnPath = sMinE;
                for (int i = 0; i < ssteps - 1; i++) {
                    int ck = pathCells[i];
                    extraMask[ck / W] |= (1ULL << (ck % W));
                }
                return ssteps;
            }
            pathCells[ssteps - 1] = nk;
            if (eDistArr[nk] < sMinE) sMinE = eDistArr[nk];
            sx = nx; sy = ny;
        }
    }

    int pathCells[128];
    int pLen = 0;
    while (steps < maxSteps) {
        int bestD = -1;
        int bestH = INF;
        int bestE = -1;
        for (int d = 0; d < 4; d++) {
            if (d == (dir ^ 1)) continue;
            int nx = x + DX[d], ny = y + DY[d];
            if (!inb(nx, ny)) continue;
            int nk = idx(nx, ny);
            if (st.trail[nk] == ME || ((extraMask[ny] >> nx) & 1ULL)) continue;
            int h = distH[nk];
            if (h == INF) continue;
            int eDist = eDistArr[nk];
            bool better = false;
            if (h < bestH) {
                better = true;
            } else if (h == bestH) {
                if (safestTieBreak) {
                    if (eDist > bestE) better = true;
                } else {
                    if (d == dir && bestD != dir) better = true;
                    else if (bestD != dir && eDist > bestE) better = true;
                }
            }
            if (better) {
                bestH = h;
                bestE = eDist;
                bestD = d;
            }
        }
        if (bestD == -1) {
            for (int i = 0; i < pLen; i++) {
                int ck = pathCells[i];
                extraMask[ck / W] &= ~(1ULL << (ck % W));
            }
            return -1;
        }
        x += DX[bestD];
        y += DY[bestD];
        dir = bestD;
        steps++;
        int nk = idx(x, y);
        if (isHome(x, y)) {
            outHomeCell = nk;
            return steps;
        }
        extraMask[y] |= (1ULL << x);
        if (pLen < 128) pathCells[pLen++] = nk;
        if (eDistArr[nk] < outMinEnemyOnPath) outMinEnemyOnPath = eDistArr[nk];
    }

    for (int i = 0; i < pLen; i++) {
        int ck = pathCells[i];
        extraMask[ck / W] &= ~(1ULL << (ck % W));
    }
    return -1;
}

int bfsReturn(const GameState& st, int sx, int sy, int sdir,
              uint64_t extraMask[MAX_H], int maxSteps,
              int& outMinEnemyOnPath, int& outHomeCell, bool useStable = false) {
    static int q[MAX_CELLS + 8];
    static int par[MAX_CELLS];
    static int distArr[MAX_CELLS];
    for (int i = 0; i < CELLS; i++) distArr[i] = INF;

    const uint64_t* homeMask = useStable ? stableHomeMask : st.ownerMask[ME];
    auto isHome = [&](int tx, int ty) -> bool {
        return ((homeMask[ty] >> tx) & 1ULL) != 0;
    };

    int head = 0, tail = 0;
    for (int d = 0; d < 4; d++) {
        if (d == (sdir ^ 1)) continue;
        int nx = sx + DX[d], ny = sy + DY[d];
        if (!inb(nx, ny)) continue;
        int nk = idx(nx, ny);
        if (st.trail[nk] == ME || ((extraMask[ny] >> nx) & 1ULL)) continue;
        distArr[nk] = 1;
        par[nk] = -1;
        if (isHome(nx, ny)) {
            outMinEnemyOnPath = INF;
            outHomeCell = nk;
            return 1;
        }
        q[tail++] = nk;
    }

    int found = -1;
    while (head < tail) {
        int k = q[head++];
        int dist = distArr[k];
        if (dist >= maxSteps) continue;
        int x = k % W, y = k / W;
        for (int d = 0; d < 4; d++) {
            int nx = x + DX[d], ny = y + DY[d];
            if (!inb(nx, ny)) continue;
            int nk = idx(nx, ny);
            if (st.trail[nk] == ME || ((extraMask[ny] >> nx) & 1ULL)) continue;
            if (distArr[nk] != INF) continue;
            distArr[nk] = dist + 1;
            par[nk] = k;
            if (isHome(nx, ny)) {
                found = nk;
                break;
            }
            q[tail++] = nk;
        }
        if (found != -1) break;
    }

    if (found == -1) return -1;
    outHomeCell = found;
    outMinEnemyOnPath = INF;
    int cur = par[found];
    while (cur != -1) {
        extraMask[cur / W] |= (1ULL << (cur % W));
        if (minEnemyDist[cur] < outMinEnemyOnPath) outMinEnemyOnPath = minEnemyDist[cur];
        cur = par[cur];
    }
    return distArr[found];
}

struct LoopCand {
    int firstDir;
    double weightedGain;
    int totalTurns;
    int loopSteps;
    int margin;
    int homeMargin;
    double tieBreak;
};

inline bool isHomeStolenBefore(int homeCell, int loopSteps) {
    int hx = homeCell % W, hy = homeCell / W;
    if ((myProtMask[hy] >> hx) & 1ULL) return false;
    for (int e = 0; e < N; e++) {
        if (e == ME || eliminated[e] || enemyStealFromMe[e] == 0) continue;
        if (enemyHomeDist[e] <= loopSteps && ((enemyCapMask[e][hy] >> hx) & 1ULL)) {
            return true;
        }
    }
    return false;
}

int probeBridgeLen(const GameState& st, int vx, int vy, int vdir) {
    int homeNbrs = 0;
    for (int d = 0; d < 4; d++) {
        int nx = vx + DX[d], ny = vy + DY[d];
        if (inb(nx, ny) && st.owner[idx(nx, ny)] == ME) homeNbrs++;
    }
    if (homeNbrs >= 2) return 1;

    int x = vx, y = vy;
    for (int step = 1; step <= 14; step++) {
        x += DX[vdir];
        y += DY[vdir];
        if (!inb(x, y)) break;
        if (st.owner[idx(x, y)] == ME) return step + 1;
    }
    return 0;
}

void evalBridgeExit(const GameState& st, int firstDir, int startX, int startY, int startDir,
                    int transitTurns, int remTurns, int minRequiredMargin, vector<LoopCand>& outCands) {
    const int effTransitPenalty = min(transitTurns, 6);
    const int maxBud = min(remTurns - transitTurns, 24);
    if (maxBud < 2) return;

    const int* eDistArr = minEnemyDistSafe;
    const double midX = (W - 1) * 0.5;
    const double midY = (H - 1) * 0.5;
    const double startCenterBonus = -(fabs(startX - midX) + fabs(startY - midY)) * 1e-4;

    auto record = [&](const uint64_t mask[MAX_H], int loopSteps, int minPathE, int homeCell) {
        int totalTurns = transitTurns + loopSteps;
        if (totalTurns > remTurns) return;
        int effE = (transitTurns == 0) ? minPathE : (minPathE - effTransitPenalty);
        int margin = effE - loopSteps;
        int homeE = (transitTurns == 0) ? minEnemyDist[homeCell] : (minEnemyDist[homeCell] - effTransitPenalty);
        int homeMargin = homeE - loopSteps;
        if (margin < minRequiredMargin) return;
        CaptureEval ce = evalCaptureBitboard(st, ME, mask, false, otherProtMask);
        if (ce.totalCells <= 0) return;
        // In 1v1, only keep distant bridge exits if they are genuine huge C-shape detonations!
        if (N == 2 && transitTurns > 16 && ce.totalCells < 120) return;
        outCands.push_back({firstDir, ce.weightedGain, totalTurns, loopSteps, margin, homeMargin, startCenterBonus});
    };

    int startK = idx(startX, startY);
    int startE = eDistArr[startK];

    {
        uint64_t mask[MAX_H] = {};
        mask[startY] |= (1ULL << startX);
        int retE = INF, hCell = -1;
        int retSteps = traceReturn(st, startX, startY, startDir, mask, -1, maxBud - 1, retE, hCell, true, false);
        if (retSteps > 0) record(mask, 1 + retSteps, min(startE, retE), hCell);
    }

    {
        uint64_t mask[MAX_H] = {};
        mask[startY] |= (1ULL << startX);
        int x = startX, y = startY;
        int minE = startE;
        for (int step = 1; step < maxBud; step++) {
            x += DX[startDir];
            y += DY[startDir];
            if (!inb(x, y)) break;
            int nk = idx(x, y);
            if (st.owner[nk] == ME) {
                record(mask, 1 + step, minE, nk);
                break;
            }
            mask[y] |= (1ULL << x);
            if (eDistArr[nk] < minE) minE = eDistArr[nk];
        }
    }
}

void collectLoopFamily(const GameState& st, int firstDir, int startX, int startY, int startDir,
                       int existingMinE, int transitTurns, int remTurns,
                       bool includeExistingTrail, int minRequiredMargin,
                       vector<LoopCand>& outCands, bool runContourRollout) {
    const int effTransitPenalty = min(transitTurns, 5);
    const int maxLoopBudget = min(remTurns - transitTurns, (N == 4) ? 64 : 62);
    if (maxLoopBudget < 2) return;

    const int* eDistArr = minEnemyDistSafe;
    const double midX = (W - 1) * 0.5;
    const double midY = (H - 1) * 0.5;
    const double startCenterBonus = -(fabs(startX - midX) + fabs(startY - midY)) * 1e-4;

    auto recordComplete = [&](const uint64_t mask[MAX_H], int loopSteps, int minPathE, int homeCell) {
        int totalTurns = transitTurns + loopSteps;
        if (totalTurns > remTurns) return;
        if (transitTurns == 0 && isHomeStolenBefore(homeCell, loopSteps)) return;

        int minE = min(existingMinE, minPathE);
        int effEnemyDist = (transitTurns == 0) ? minE : (minE - effTransitPenalty);
        int margin = effEnemyDist - loopSteps;
        int homeE = (transitTurns == 0) ? minEnemyDist[homeCell] : (minEnemyDist[homeCell] - effTransitPenalty);
        int homeMargin = homeE - loopSteps;

        if (margin < minRequiredMargin) return;
        if (transitTurns == 0 && homeMargin < 0 && loopSteps <= 4) return;

        CaptureEval ce = evalCaptureBitboard(st, ME, mask, includeExistingTrail, otherProtMask);
        if (ce.totalCells <= 0) return;

        double tb = startCenterBonus + min(margin, 20) * 1e-4;
        outCands.push_back({firstDir, ce.weightedGain, totalTurns, loopSteps, margin, homeMargin, tb});
    };

    int startK = idx(startX, startY);
    int startE = eDistArr[startK];

    // Mode-tuned step grids (1v1: crisp 22 max avoids over-stretching; 48x48 Melee: 26 max!)
    static constexpr int A_STEPS_OUT_2[] = {0, 1, 2, 3, 4, 6, 8, 11, 14, 18, 22};
    static constexpr int B_STEPS_OUT_2[] = {1, 2, 3, 4, 6, 8, 11, 14, 18, 22};
    static constexpr int A_STEPS_OUT_4[] = {0, 1, 2, 3, 4, 6, 8, 11, 14, 18, 22, 26};
    static constexpr int B_STEPS_OUT_4[] = {1, 2, 3, 4, 6, 8, 11, 14, 18, 22, 26};
    static constexpr int A_STEPS_IN[]    = {0, 2, 4, 7, 10, 14, 18, 22};
    static constexpr int B_STEPS_IN[]    = {2, 4, 7, 10, 14, 18, 22};

    const int* aArr = (transitTurns == 0) ? ((N == 4) ? A_STEPS_OUT_4 : A_STEPS_OUT_2) : A_STEPS_IN;
    int aCount = (transitTurns == 0) ? ((N == 4) ? 12 : 11) : 8;
    const int* bArr = (transitTurns == 0) ? ((N == 4) ? B_STEPS_OUT_4 : B_STEPS_OUT_2) : B_STEPS_IN;
    int bCount = (transitTurns == 0) ? ((N == 4) ? 11 : 10) : 7;

    // 1. Direct return from (startX, startY)
    {
        uint64_t mask[MAX_H] = {};
        mask[startY] |= (1ULL << startX);
        int retE = INF, hCell = -1;
        int retSteps = traceReturn(st, startX, startY, startDir, mask, -1, maxLoopBudget - 1, retE, hCell, true, true);
        if (retSteps > 0) {
            recordComplete(mask, 1 + retSteps, min(startE, retE), hCell);
        }
        uint64_t mask2[MAX_H] = {};
        mask2[startY] |= (1ULL << startX);
        int retE2 = INF, hCell2 = -1;
        int retSteps2 = traceReturn(st, startX, startY, startDir, mask2, -1, maxLoopBudget - 1, retE2, hCell2, true, false);
        if (retSteps2 < 0) {
            retSteps2 = bfsReturn(st, startX, startY, startDir, mask2, maxLoopBudget - 1, retE2, hCell2, false);
        }
        if (retSteps2 > 0 && hCell2 != hCell) {
            recordComplete(mask2, 1 + retSteps2, min(startE, retE2), hCell2);
        }
    }

    // 2. Straight `a` + Turn `b` + Return (with exact board-edge sampling!)
    uint64_t aMask[MAX_H] = {};
    aMask[startY] |= (1ULL << startX);
    int ax = startX, ay = startY;
    int aMinE = startE;
    int curA = 0;

    int distToEdge = 0;
    if (startDir == 0) distToEdge = startY;
    else if (startDir == 1) distToEdge = H - 1 - startY;
    else if (startDir == 2) distToEdge = startX;
    else distToEdge = W - 1 - startX;

    int maxEdgeSample = (N == 4) ? 28 : 24;
    int aTargets[18];
    int aTargetCount = 0;
    for (int i = 0; i < aCount; i++) {
        if (aArr[i] <= distToEdge) aTargets[aTargetCount++] = aArr[i];
    }
    if (distToEdge > 0 && distToEdge <= maxEdgeSample && (aTargetCount == 0 || aTargets[aTargetCount - 1] != distToEdge)) {
        aTargets[aTargetCount++] = distToEdge;
    }

    for (int ai = 0; ai < aTargetCount; ai++) {
        int targetA = aTargets[ai];
        bool hitOwnTerritory = false;
        bool blocked = false;
        while (curA < targetA) {
            int nx = ax + DX[startDir], ny = ay + DY[startDir];
            if (!inb(nx, ny)) { blocked = true; break; }
            int nk = idx(nx, ny);
            if (st.trail[nk] == ME || ((aMask[ny] >> nx) & 1ULL)) { blocked = true; break; }
            curA++;
            ax = nx; ay = ny;
            if (st.owner[nk] == ME) {
                recordComplete(aMask, 1 + curA, aMinE, nk);
                hitOwnTerritory = true;
                break;
            }
            aMask[ny] |= (1ULL << nx);
            if (eDistArr[nk] < aMinE) aMinE = eDistArr[nk];
            int effE = (transitTurns == 0) ? min(existingMinE, aMinE) : (min(existingMinE, aMinE) - effTransitPenalty);
            if (effE - (1 + curA + distToStableHome[nk]) < minRequiredMargin) {
                blocked = true;
                break;
            }
        }
        if (hitOwnTerritory || blocked) break;

        if (curA > 0) {
            uint64_t mask[MAX_H];
            memcpy(mask, aMask, sizeof(uint64_t) * H);
            int retE = INF, hCell = -1;
            int retSteps = traceReturn(st, ax, ay, startDir, mask, -1, maxLoopBudget - 1 - curA, retE, hCell, false, true);
            if (retSteps > 0) {
                recordComplete(mask, 1 + curA + retSteps, min(aMinE, retE), hCell);
            }
        }

        for (int si = 0; si < 2; si++) {
            int sDir = PERP[startDir][si];
            uint64_t bMask[MAX_H];
            memcpy(bMask, aMask, sizeof(uint64_t) * H);
            int bx = ax, by = ay;
            int bMinE = aMinE;
            int curB = 0;

            int distToSideEdge = 0;
            if (sDir == 0) distToSideEdge = ay;
            else if (sDir == 1) distToSideEdge = H - 1 - ay;
            else if (sDir == 2) distToSideEdge = ax;
            else distToSideEdge = W - 1 - ax;

            int bTargets[18];
            int bTargetCount = 0;
            for (int i = 0; i < bCount; i++) {
                if (bArr[i] <= distToSideEdge) bTargets[bTargetCount++] = bArr[i];
            }
            if (distToSideEdge > 0 && distToSideEdge <= maxEdgeSample && (bTargetCount == 0 || bTargets[bTargetCount - 1] != distToSideEdge)) {
                bTargets[bTargetCount++] = distToSideEdge;
            }

            for (int bi = 0; bi < bTargetCount; bi++) {
                int targetB = bTargets[bi];
                bool bHitHome = false;
                bool bBlocked = false;
                while (curB < targetB) {
                    int nx = bx + DX[sDir], ny = by + DY[sDir];
                    if (!inb(nx, ny)) { bBlocked = true; break; }
                    int nk = idx(nx, ny);
                    if (st.trail[nk] == ME || ((bMask[ny] >> nx) & 1ULL)) { bBlocked = true; break; }
                    curB++;
                    bx = nx; by = ny;
                    if (st.owner[nk] == ME) {
                        recordComplete(bMask, 1 + curA + curB, bMinE, nk);
                        bHitHome = true;
                        break;
                    }
                    bMask[ny] |= (1ULL << nx);
                    if (eDistArr[nk] < bMinE) bMinE = eDistArr[nk];
                    int effE = (transitTurns == 0) ? min(existingMinE, bMinE) : (min(existingMinE, bMinE) - effTransitPenalty);
                    if (effE - (1 + curA + curB + distToStableHome[nk]) < minRequiredMargin) {
                        bBlocked = true;
                        break;
                    }
                }
                if (bHitHome || bBlocked) break;

                int remBud = maxLoopBudget - 1 - curA - curB;
                if (remBud <= 0) break;

                uint64_t rMask[MAX_H];
                memcpy(rMask, bMask, sizeof(uint64_t) * H);
                int retE = INF, hCell = -1;
                int retSteps = traceReturn(st, bx, by, sDir, rMask, startDir ^ 1, remBud, retE, hCell, false, true);
                if (retSteps > 0) {
                    recordComplete(rMask, 1 + curA + curB + retSteps, min(bMinE, retE), hCell);
                }

                // Dual return in 4-player melee (handles irregular 48x48 territories!)
                if (N == 4 && transitTurns == 0 && retSteps != distToStableHome[idx(bx, by)]) {
                    uint64_t rMask2[MAX_H];
                    memcpy(rMask2, bMask, sizeof(uint64_t) * H);
                    int retE2 = INF, hCell2 = -1;
                    int retSteps2 = traceReturn(st, bx, by, sDir, rMask2, -1, remBud, retE2, hCell2, true, true);
                    if (retSteps2 > 0 && hCell2 != hCell) {
                        recordComplete(rMask2, 1 + curA + curB + retSteps2, min(bMinE, retE2), hCell2);
                    }
                }
            }
        }
    }

    // 3. Adaptive Contour-Following Rollouts
    if (runContourRollout) {
        int maxStep = (N == 4) ? 24 : 22;
        for (int mode = 0; mode < 2; mode++) {
            uint64_t cMask[MAX_H] = {};
            cMask[startY] |= (1ULL << startX);
            int cx = startX, cy = startY, cdir = startDir;
            int cMinE = startE;

            for (int step = 1; step <= maxStep; step++) {
                int bestD = -1;
                double bestStepSc = -1e18;
                for (int d = 0; d < 4; d++) {
                    if (d == (cdir ^ 1)) continue;
                    int nx = cx + DX[d], ny = cy + DY[d];
                    if (!inb(nx, ny)) continue;
                    int nk = idx(nx, ny);
                    if (st.trail[nk] == ME || ((cMask[ny] >> nx) & 1ULL)) continue;
                    if (st.owner[nk] == ME) continue;
                    int nextMinE = min(cMinE, eDistArr[nk]);
                    int effE = (transitTurns == 0) ? min(existingMinE, nextMinE) : (min(existingMinE, nextMinE) - effTransitPenalty);
                    if (effE - (1 + step + distToStableHome[nk]) < minRequiredMargin) continue;

                    double sc = 0.0;
                    if (mode == 0) {
                        int ow = st.owner[nk];
                        sc += (ow >= 0 && ow != ME) ? (cellWeight[ow] * 8.0) : 4.0;
                        sc += min(distToStableHome[nk], 11) * 1.5;
                        sc += min(eDistArr[nk], 20) * 0.6;
                        if (d == cdir) sc += 2.5;
                    } else {
                        int edgeD = min({nx, W - 1 - nx, ny, H - 1 - ny});
                        sc += (edgeD == 0 ? 12.0 : (edgeD == 1 ? 6.0 : -edgeD * 0.5));
                        sc += min(eDistArr[nk], 22) * 1.0;
                        sc += min(distToStableHome[nk], 12) * 0.8;
                        if (d == cdir) sc += 3.0;
                    }
                    if (sc > bestStepSc) {
                        bestStepSc = sc;
                        bestD = d;
                    }
                }
                if (bestD == -1) break;
                cx += DX[bestD];
                cy += DY[bestD];
                cdir = bestD;
                int nk = idx(cx, cy);
                cMask[cy] |= (1ULL << cx);
                if (eDistArr[nk] < cMinE) cMinE = eDistArr[nk];

                if (step % 3 == 0 || step == maxStep) {
                    int remBud = maxLoopBudget - 1 - step;
                    if (remBud <= 0) break;
                    uint64_t rMask[MAX_H];
                    memcpy(rMask, cMask, sizeof(uint64_t) * H);
                    int retE = INF, hCell = -1;
                    int retSteps = traceReturn(st, cx, cy, cdir, rMask, -1, remBud, retE, hCell, false, true);
                    if (retSteps > 0) {
                        recordComplete(rMask, 1 + step + retSteps, min(cMinE, retE), hCell);
                    }
                }
            }
        }
    }
}

int emergencyEscapeMove(const GameState& st, const Step1Risk risk[4]) {
    const Player& me = st.p[ME];
    int bestD = -1;
    double bestScore = -1e18;

    for (int d = 0; d < 4; d++) {
        if (!risk[d].legal) continue;
        int nx = me.x + DX[d], ny = me.y + DY[d];
        int nk = idx(nx, ny);
        double sc = 0.0;

        if (risk[d].instantCleanKill) {
            int ke = risk[d].killedEnemy;
            int minOtherE = INF;
            for (int c : st.trailCells[ME]) {
                minOtherE = min(minOtherE, minEnemyDistExcl[ke][c]);
            }
            if (minOtherE >= 2) {
                sc += 6500.0 + (st.owner[nk] == ME ? 1000.0 : -distToMyHome[nk] * 5.0);
            } else {
                sc += 650.0;
            }
        } else if (risk[d].killedEnemy != -1 && risk[d].mutualKill) {
            sc -= 200.0;
        }

        if (risk[d].canBeCutByEnemy) sc -= 3500.0;
        if (risk[d].canHeadOnWithNoTrailEnemy) sc -= 2000.0;
        else if (risk[d].canHeadOnWithAnyEnemy) sc -= 1400.0;
        if (risk[d].canBeTrappedIn2) sc -= 900.0;

        if (st.owner[nk] == ME) {
            sc += 4000.0;
        } else {
            uint64_t mask[MAX_H] = {};
            mask[ny] |= (1ULL << nx);
            int retE = INF, hCell = -1;
            int ret = bfsReturn(st, nx, ny, d, mask, 60, retE, hCell, false);
            if (ret < 0) {
                sc -= 5000.0;
            } else {
                int minExisting = INF;
                for (int c : st.trailCells[ME]) minExisting = min(minExisting, minEnemyDist[c]);
                int margin = min({minExisting, minEnemyDist[nk], retE}) - (1 + ret);
                sc += margin * 180.0 - ret * 25.0 + min(minEnemyDist[nk], 15) * 4.0;
            }
        }

        if (sc > bestScore) {
            bestScore = sc;
            bestD = d;
        }
    }
    return bestD;
}

struct HuntDecision {
    bool active = false;
    int dir = -1;
    double score = -1e18;
    bool urgent = false;
};

HuntDecision evaluateHunting(const GameState& st, const Step1Risk risk[4], int remTurns, bool endgameLeading) {
    HuntDecision best;
    const Player& me = st.p[ME];
    bool outside = (me.trailLen > 0);
    double rRef = clamp(empRate, 2.0, 3.2);

    // 1. Instant 1-step clean kill check
    for (int d = 0; d < 4; d++) {
        if (!risk[d].legal || !risk[d].instantCleanKill) continue;
        int ke = risk[d].killedEnemy;
        int nx = me.x + DX[d], ny = me.y + DY[d];
        int nk = idx(nx, ny);
        bool safeAfter = true;
        if (st.owner[nk] != ME) {
            uint64_t mask[MAX_H] = {};
            mask[ny] |= (1ULL << nx);
            int retE = INF, hCell = -1;
            int ret = bfsReturn(st, nx, ny, d, mask, remTurns - 1, retE, hCell, false);
            if (ret < 0) {
                safeAfter = false;
            } else if (N > 2) {
                int otherE = minEnemyDistExcl[ke][nk];
                for (int c : st.trailCells[ME]) otherE = min(otherE, minEnemyDistExcl[ke][c]);
                if (otherE <= 1 + ret) safeAfter = false;
            }
        }
        if (safeAfter) {
            double val = 280.0 + enemyPotCap[ke] * (N == 2 ? 2.6 : 1.6) + enemyStealFromMe[ke] * 2.6;
            if (val > best.score) {
                best.active = true;
                best.dir = d;
                best.score = val;
                best.urgent = true;
            }
        }
    }
    if (best.active) return best;

    // 2. Emergency head-on trade to stop a MASSIVE enemy capture on turn 1 (only when we have 0 trail!)
    if (!outside) {
        for (int e = 0; e < N; e++) {
            if (e == ME || eliminated[e] || st.p[e].trailLen == 0) continue;
            if (enemyHomeDist[e] != 1) continue;
            bool gameDeciding = (remTurns <= 25 && st.p[e].area + enemyPotCap[e] >= me.area - enemyStealFromMe[e]);
            int threshold = (N == 2) ? 45 : 70;
            bool worthTrade = (enemyPotCap[e] >= threshold) || (enemyStealFromMe[e] >= 35) || gameDeciding;
            if (!worthTrade) continue;
            int hc = enemyHomeCell[e];
            if (myDist[hc] == 1) {
                int d = myFirstDir[hc];
                if (d >= 0 && risk[d].legal) {
                    best.active = true;
                    best.dir = d;
                    best.score = 195.0 + enemyPotCap[e];
                    best.urgent = true;
                    return best;
                }
            }
        }
    }

    // 3. Multi-step GUARANTEED kills + disciplined short-range pressure
    for (int e = 0; e < N; e++) {
        if (e == ME || eliminated[e] || st.p[e].trailLen == 0) continue;
        int eHome = enemyHomeDist[e];
        if (eHome >= INF) continue;

        int bestCutDist = INF;
        int bestCutCell = -1;
        int bestTie = -1;
        for (int tc : st.trailCells[e]) {
            int md = myDist[tc];
            if (md >= INF) continue;
            int headDist = abs((tc % W) - st.p[e].x) + abs((tc / W) - st.p[e].y);
            int tie = -headDist;
            if (md < bestCutDist || (md == bestCutDist && tie > bestTie)) {
                bestCutDist = md;
                bestCutCell = tc;
                bestTie = tie;
            }
        }
        if (bestCutCell == -1) continue;

        int d = myFirstDir[bestCutCell];
        if (d < 0 || !risk[d].legal) continue;
        if (risk[d].canBeCutByEnemy) continue;
        if (risk[d].canHeadOnWithAnyEnemy) continue;
        if (outside && risk[d].canBeTrappedIn2) continue;

        bool guaranteed = (bestCutDist <= eHome);

        if (outside) {
            int eDistToMyTrail = INF;
            for (int c : st.trailCells[ME]) eDistToMyTrail = min(eDistToMyTrail, enemyDist[e][c]);
            if (eDistToMyTrail <= bestCutDist) continue;
            if (N > 2) {
                int otherMin = INF;
                for (int c : st.trailCells[ME]) otherMin = min(otherMin, minEnemyDistExcl[e][c]);
                if (otherMin <= bestCutDist + distToMyHome[bestCutCell] + 2) continue;
            }
        }

        if (guaranteed) {
            bool endgameClutchKill = (remTurns <= 30 && st.p[e].area + enemyPotCap[e] >= me.area - enemyStealFromMe[e] &&
                                      (N == 2 || e == criticalTarget));
            int maxChase = (N == 2) ? (18 + min(20, enemyPotCap[e] / 12))
                                    : (9 + min(15, (enemyPotCap[e] + enemyStealFromMe[e] * 2) / 20));
            if (endgameClutchKill) maxChase = max(maxChase, remTurns);
            if (bestCutDist > maxChase) continue;
            if (remTurns <= bestCutDist + 2 && !endgameClutchKill && enemyStealFromMe[e] < 10 && N > 2) continue;

            double spawnTravel = abs(spawns[e].first - st.p[e].x) + abs(spawns[e].second - st.p[e].y);
            double killVal;
            if (N == 2) {
                killVal = enemyPotCap[e] * 2.0 + spawnTravel * 1.8 + 38.0;
                if (endgameLeading || endgameClutchKill) killVal += 70.0;
            } else {
                double threatW = (cellWeight[e] - 1.0);
                killVal = enemyStealFromMe[e] * 2.3 + enemyPotCap[e] * (0.35 + threatW * 1.35) + spawnTravel * threatW + 14.0;
                if (endgameClutchKill) killVal += 55.0;
            }
            double cost = bestCutDist * rRef * (outside ? 1.42 : 1.0);
            if (killVal > cost + (N == 2 ? 12.0 : 22.0)) {
                double sc = killVal - cost;
                if (sc > best.score) {
                    best.active = true;
                    best.dir = d;
                    best.score = sc;
                    best.urgent = (enemyPotCap[e] >= 78 || enemyStealFromMe[e] >= 32 || bestCutDist <= 6 ||
                                   endgameLeading || endgameClutchKill);
                }
            }
        } else if (!outside && bestCutDist <= eHome + (N == 2 ? 3 : 2) && bestCutDist <= (N == 2 ? 12 : 7)) {
            int nx = me.x + DX[d], ny = me.y + DY[d];
            bool staysInside = (st.owner[idx(nx, ny)] == ME);
            bool enemyBigOrInvading = (enemyStealFromMe[e] >= 22) || (N == 2 && enemyPotCap[e] >= 48) ||
                                      (N == 4 && e == criticalTarget && enemyPotCap[e] >= 95);
            if (staysInside && enemyBigOrInvading) {
                double sc = (enemyStealFromMe[e] * 1.3 + enemyPotCap[e] * 0.40) - bestCutDist * rRef;
                if (sc > 24.0 && sc > best.score) {
                    best.active = true;
                    best.dir = d;
                    best.score = sc;
                    best.urgent = false;
                }
            }
        }
    }

    return best;
}

int decide(const GameState& st) {
    const Player& me = st.p[ME];
    int remTurns = MAX_TURNS - st.turn;

    computeWeights(st);

    if (hasPrev && st.turn > 1 && prevPlayers[ME].trailLen > 0 && me.trailLen == 0 &&
        me.deaths == prevPlayers[ME].deaths) {
        int gainedArea = max(0, me.area - prevPlayers[ME].area);
        int dt = max(1, st.turn - lastCaptureTurn);
        double obsRate = (double)gainedArea * 1.25 / (double)dt;
        obsRate = clamp(obsRate, 1.5, 4.0);
        empRate = 0.72 * empRate + 0.28 * obsRate;
        lastCaptureTurn = st.turn;
    }

    for (int i = 0; i < CELLS; i++) {
        minEnemyDist[i] = INF;
        for (int e = 0; e < N; e++) minEnemyDistExcl[e][i] = INF;
    }

    memcpy(stableHomeMask, st.ownerMask[ME], sizeof(uint64_t) * H);

    int soonestEnemyStealHome = INF;
    int maxImminentStealFromMe = 0;

    for (int e = 0; e < N; e++) {
        enemyHomeDist[e] = INF;
        enemyHomeCell[e] = -1;
        enemyPotCap[e] = 0;
        enemyStealFromMe[e] = 0;
        memset(enemyCapMask[e], 0, sizeof(uint64_t) * H);
        memset(enemyRetMask[e], 0, sizeof(uint64_t) * H);
        if (e == ME || eliminated[e]) {
            for (int i = 0; i < CELLS; i++) enemyDist[e][i] = INF;
            continue;
        }
        computePlayerDist(st, e, enemyDist[e], &enemyHomeDist[e], &enemyHomeCell[e], enemyRetMask[e]);
        for (int i = 0; i < CELLS; i++) {
            if (enemyDist[e][i] < minEnemyDist[i]) minEnemyDist[i] = enemyDist[e][i];
        }
        if (st.p[e].trailLen > 0 && enemyHomeDist[e] < INF) {
            uint64_t eExclProt[MAX_H] = {};
            for (int p = 0; p < N; p++) {
                if (p == e) continue;
                int sx = spawns[p].first, sy = spawns[p].second;
                for (int dy = -1; dy <= 1; dy++)
                    for (int dx = -1; dx <= 1; dx++)
                        if (inb(sx + dx, sy + dy)) eExclProt[sy + dy] |= (1ULL << (sx + dx));
            }
            CaptureEval ece = evalCaptureBitboard(st, e, enemyRetMask[e], true, eExclProt, enemyCapMask[e]);
            enemyPotCap[e] = ece.totalCells;
            enemyStealFromMe[e] = ece.enemyCells[ME];
            if (enemyStealFromMe[e] > 0 && enemyHomeDist[e] <= 20) {
                for (int y = 0; y < H; y++) {
                    stableHomeMask[y] &= ~(enemyCapMask[e][y] & (~myProtMask[y]));
                }
                if (enemyStealFromMe[e] >= 30 && enemyHomeDist[e] <= 12) {
                    soonestEnemyStealHome = min(soonestEnemyStealHome, enemyHomeDist[e]);
                    maxImminentStealFromMe = max(maxImminentStealFromMe, enemyStealFromMe[e]);
                }
            }
        }
    }

    memcpy(minEnemyDistSafe, minEnemyDist, sizeof(int) * CELLS);
    for (int e = 0; e < N; e++) {
        if (e == ME || eliminated[e]) continue;
        if (st.p[e].trailLen > 0) {
            int sx = spawns[e].first, sy = spawns[e].second;
            int fx = sx + DX[initDirs[e]], fy = sy + DY[initDirs[e]];
            int baseCap = (N == 4) ? 5 : 8;
            for (int dy = -1; dy <= 1; dy++) {
                for (int dx = -1; dx <= 1; dx++) {
                    int px = sx + dx, py = sy + dy;
                    if (!inb(px, py)) continue;
                    int dSpawn = abs(px - fx) + abs(py - fy) + 1;
                    int eff = baseCap + dSpawn;
                    int k = idx(px, py);
                    if (eff < minEnemyDistSafe[k]) minEnemyDistSafe[k] = eff;
                }
            }
        }
    }

    for (int excl = 0; excl < N; excl++) {
        for (int e = 0; e < N; e++) {
            if (e == ME || e == excl || eliminated[e]) continue;
            for (int i = 0; i < CELLS; i++) {
                if (enemyDist[e][i] < minEnemyDistExcl[excl][i])
                    minEnemyDistExcl[excl][i] = enemyDist[e][i];
            }
        }
    }

    computeMyDist(st);
    computeDistToHomeMask(st, st.ownerMask[ME], distToMyHome);
    computeDistToHomeMask(st, stableHomeMask, distToStableHome);

    Step1Risk risk[4];
    for (int d = 0; d < 4; d++) risk[d] = analyzeStep1(st, d);

    int myArea = me.area;
    int bestOppArea = 0;
    for (int e = 0; e < N; e++) {
        if (e != ME && !eliminated[e]) bestOppArea = max(bestOppArea, st.p[e].area);
    }
    bool meleeEndgame = (N == 4 && remTurns <= 50);
    bool endgameMode = (N == 4) ? meleeEndgame : (remTurns <= 35);
    bool endgameTrailing = (remTurns <= 40 && myArea <= bestOppArea + (N == 4 ? 15 : 0));
    bool endgameLeading = (remTurns <= 35 && myArea > bestOppArea + (N == 2 ? 75 : 60));

    bool outside = (me.trailLen > 0);
    int minExistingE = INF;
    for (int c : st.trailCells[ME]) {
        if (minEnemyDist[c] < minExistingE) minExistingE = minEnemyDist[c];
    }

    // 3. Immediate danger check when outside
    if (outside) {
        int bestFastHome = INF;
        for (int d = 0; d < 4; d++) {
            if (!risk[d].legal) continue;
            int nx = me.x + DX[d], ny = me.y + DY[d];
            int nk = idx(nx, ny);
            int h = (st.owner[nk] == ME) ? 1 : (distToMyHome[nk] + 1);
            if (h < bestFastHome) bestFastHome = h;
        }
        if (minExistingE <= bestFastHome) {
            int esc = emergencyEscapeMove(st, risk);
            if (esc >= 0) return esc;
        }
    }

    // 4. Disciplined tactical hunting
    HuntDecision hunt = evaluateHunting(st, risk, remTurns, endgameLeading);
    double huntThresh = outside ? ((N == 4 && me.trailLen <= 10) ? 55.0 : 85.0) : 40.0;
    if (hunt.active && (hunt.urgent || hunt.score > huntThresh)) {
        return hunt.dir;
    }

    // 5. Main Loop Planner
    //    - 1v1: Units-consistent Dinkelbach (0.94 * maxCycleRate) + low overhead + wide exit search!
    //    - 4p Melee: V6 Champion Melee engine (Bridge Radar + Dual Return + Endgame Sync + tuned Dinkelbach)!
    int minMargin = (N == 4) ? 2 : 1;
    if (endgameLeading) minMargin = max(minMargin, 2);
    if (endgameTrailing) minMargin = 1;

    if (outside) {
        static const uint64_t ZERO_MASK[MAX_H] = {};
        CaptureEval curCe = evalCaptureBitboard(st, ME, ZERO_MASK, true, otherProtMask);
        double curBanked = curCe.weightedGain;
        double cycleOverhead = (N == 2) ? 2.0 : 2.5;

        int extMargin = minMargin;
        if (!endgameTrailing && (me.trailLen >= (N == 2 ? 28 : 24) || curBanked >= (N == 2 ? 120.0 : 85.0))) {
            extMargin = max(extMargin, 2);
        }

        vector<LoopCand> cands;
        cands.reserve(1024);

        for (int d = 0; d < 4; d++) {
            if (!risk[d].legal) continue;
            if (risk[d].canBeCutByEnemy) continue;
            if (risk[d].canHeadOnWithAnyEnemy) continue;
            if (risk[d].canBeTrappedIn2) continue;

            int nx = me.x + DX[d], ny = me.y + DY[d];
            int nk = idx(nx, ny);
            if (st.owner[nk] == ME) {
                int homeM = minEnemyDist[nk] - 1;
                double tb = min(minExistingE - 1, 20) * 1e-4;
                cands.push_back({d, curBanked, 1, 1, minExistingE - 1, homeM, tb});
            } else {
                size_t before = cands.size();
                collectLoopFamily(st, d, nx, ny, d, minExistingE, 0, remTurns, true, extMargin, cands, true);
                if (cands.size() == before && extMargin > 1) {
                    collectLoopFamily(st, d, nx, ny, d, minExistingE, 0, remTurns, true, 1, cands, false);
                }
            }
        }

        if (!cands.empty()) {
            double maxCycleRate = 0.0;
            for (const auto& c : cands) {
                double rate = c.weightedGain / ((double)(me.trailLen + c.loopSteps) + cycleOverhead);
                if (rate > maxCycleRate) maxCycleRate = rate;
            }
            double rEff;
            if (N == 2) {
                // Units-consistent Dinkelbach optimal rate for 1v1!
                rEff = clamp(maxCycleRate * 0.94, 1.2, 12.5);
            } else {
                // Melee: units-consistent Dinkelbach with balanced upper cap
                rEff = clamp(maxCycleRate * 0.92, 1.2, 9.5);
            }

            int bestD = -1;
            double bestScore = -1e18;
            for (const auto& c : cands) {
                int remAfter = remTurns - c.loopSteps;
                double riskPen = 0.0;
                if (c.loopSteps >= 2) {
                    if (c.margin == 1) {
                        riskPen += (N == 4 ? 18.0 : 8.0) + curBanked * (N == 4 ? 0.22 : 0.12);
                    } else if (c.margin == 2 && curBanked >= 100.0) {
                        riskPen += curBanked * (N == 4 ? 0.04 : 0.02);
                    }
                    if (c.homeMargin <= 0) riskPen += 10.0;
                    int totTrail = me.trailLen + c.loopSteps;
                    if (!endgameMode && totTrail > 38) {
                        riskPen += (totTrail - 38) * (N == 4 ? 0.65 : 0.45);
                    }
                }

                double raceBonus = 0.0;
                if (N == 4 && maxImminentStealFromMe >= 30 && c.loopSteps < soonestEnemyStealHome && c.weightedGain >= 40.0) {
                    raceBonus = min(45.0, maxImminentStealFromMe * 0.35);
                }
                double endgameFinalBonus = (meleeEndgame && remAfter <= 3) ? (c.weightedGain * 0.14) : 0.0;

                double sc = c.weightedGain + futureValue(remAfter, rEff, meleeEndgame)
                            + endgameFinalBonus + raceBonus - riskPen + c.tieBreak;
                if (sc > bestScore) {
                    bestScore = sc;
                    bestD = c.firstDir;
                }
            }
            if (bestD >= 0) return bestD;
        }

        int esc = emergencyEscapeMove(st, risk);
        if (esc >= 0) return esc;
    } else {
        // INSIDE territory: Full-board BFS + Wide Exit Sampling + Full-Board Bridge Radar!
        static int q[MAX_CELLS + 8];
        static int inDist[MAX_CELLS];
        static int inFdir[MAX_CELLS];
        static int inLastDir[MAX_CELLS];
        for (int i = 0; i < CELLS; i++) {
            inDist[i] = INF;
            inFdir[i] = -1;
            inLastDir[i] = -1;
        }

        struct ExitCand {
            int vx, vy, vdir;
            int transit;
            int firstDir;
            double quickScore;
            int bridgeLen;
        };
        vector<ExitCand> exits;
        vector<ExitCand> bridges;
        exits.reserve(320);
        bridges.reserve(64);

        int head = 0, tail = 0;
        int startK = idx(me.x, me.y);
        inDist[startK] = 0;
        inLastDir[startK] = me.dir;

        const double midX = (W - 1) * 0.5;
        const double midY = (H - 1) * 0.5;

        for (int d = 0; d < 4; d++) {
            if (!risk[d].legal) continue;
            if (risk[d].canHeadOnWithAnyEnemy) continue;
            if (risk[d].canBeTrappedIn2) continue;
            int nx = me.x + DX[d], ny = me.y + DY[d];
            int nk = idx(nx, ny);
            if (st.owner[nk] != ME) {
                int bl = probeBridgeLen(st, nx, ny, d);
                double qs = 220.0 + min(minEnemyDist[nk], 22) * 2.0;
                if (st.owner[nk] >= 0) qs += 25.0 * cellWeight[st.owner[nk]];
                if (bl > 0) qs += 35.0;
                exits.push_back({nx, ny, d, 0, d, qs, bl});
                if (bl > 0) bridges.push_back({nx, ny, d, 0, d, qs, bl});
            } else {
                inDist[nk] = 1;
                inFdir[nk] = d;
                inLastDir[nk] = d;
                q[tail++] = nk;
            }
        }

        int minExitTransit = INF;
        const int maxSearchDist = min(42, remTurns - 2);
        const int normalTransitSpan = (N == 2) ? 20 : 16;
        while (head < tail) {
            int k = q[head++];
            int dist = inDist[k];
            if (dist >= maxSearchDist) continue;

            int x = k % W, y = k / W;
            int fdir = inFdir[k];
            int ldir = inLastDir[k];

            for (int d = 0; d < 4; d++) {
                if (d == (ldir ^ 1)) continue;
                int nx = x + DX[d], ny = y + DY[d];
                if (!inb(nx, ny)) continue;
                int nk = idx(nx, ny);
                if (st.owner[nk] != ME) {
                    if (dist < minExitTransit) minExitTransit = dist;
                    int eDist = minEnemyDist[nk];
                    int bl = probeBridgeLen(st, nx, ny, d);

                    if (bl > 0 && eDist > min(dist, 5) + 1) {
                        double bqs = -dist * 2.0 - bl * 1.5 + min(eDist, 20) * 1.0;
                        bridges.push_back({nx, ny, d, dist, fdir, bqs, bl});
                    }

                    if (dist <= minExitTransit + normalTransitSpan && eDist > min(dist, 5) + 2) {
                        double qs = -dist * 3.0 + min(eDist, 22) * 1.4;
                        if (st.owner[nk] >= 0) qs += 18.0 * cellWeight[st.owner[nk]];
                        else qs += 8.0;
                        int fx = nx + DX[d] * 3, fy = ny + DY[d] * 3;
                        if (inb(fx, fy) && st.owner[idx(fx, fy)] != ME) qs += 10.0;
                        if (N == 4 && st.turn < 140) qs -= (fabs(nx - midX) + fabs(ny - midY)) * 0.35;
                        exits.push_back({nx, ny, d, dist, fdir, qs, bl});
                    }
                } else {
                    if (inDist[nk] == INF) {
                        inDist[nk] = dist + 1;
                        inFdir[nk] = fdir;
                        inLastDir[nk] = d;
                        q[tail++] = nk;
                    }
                }
            }
        }

        sort(exits.begin(), exits.end(), [](const ExitCand& a, const ExitCand& b) {
            return a.quickScore > b.quickScore;
        });

        vector<ExitCand> selected;
        selected.reserve(52);
        int otherAdded = 0;
        int maxOtherExits = (N == 2) ? 42 : 36;
        for (const auto& ex : exits) {
            if (ex.transit == 0) {
                selected.push_back(ex);
            } else if (otherAdded < maxOtherExits) {
                bool tooClose = false;
                for (const auto& s : selected) {
                    if (s.transit > 0 && s.vdir == ex.vdir && abs(s.vx - ex.vx) + abs(s.vy - ex.vy) <= 2) {
                        tooClose = true;
                        break;
                    }
                }
                if (!tooClose) {
                    selected.push_back(ex);
                    otherAdded++;
                }
            }
        }

        vector<LoopCand> cands;
        cands.reserve(3072);
        int contourCount = 0;
        for (const auto& ex : selected) {
            if (risk[ex.firstDir].canHeadOnWithAnyEnemy) continue;
            bool doContour = (ex.transit == 0) || (contourCount < 8);
            if (ex.transit > 0 && doContour) contourCount++;
            collectLoopFamily(st, ex.firstDir, ex.vx, ex.vy, ex.vdir, INF, ex.transit,
                              remTurns, false, minMargin, cands, doContour);
        }

        // Dedicated Full-Board Bridge/Gap Radar
        if (!bridges.empty()) {
            sort(bridges.begin(), bridges.end(), [](const ExitCand& a, const ExitCand& b) {
                return a.quickScore > b.quickScore;
            });
            vector<ExitCand> selBridges;
            selBridges.reserve(24);
            for (const auto& br : bridges) {
                if ((int)selBridges.size() >= 20) break;
                bool dup = false;
                for (const auto& sb : selBridges) {
                    if (abs(sb.vx - br.vx) + abs(sb.vy - br.vy) <= 2) { dup = true; break; }
                }
                if (!dup) selBridges.push_back(br);
            }
            for (const auto& br : selBridges) {
                if (risk[br.firstDir].canHeadOnWithAnyEnemy) continue;
                evalBridgeExit(st, br.firstDir, br.vx, br.vy, br.vdir, br.transit, remTurns, minMargin, cands);
            }
        }

        if (!cands.empty()) {
            double inOh = (N == 2) ? 1.0 : 2.0;
            double maxRate = 0.0;
            for (const auto& c : cands) {
                double rate = c.weightedGain / ((double)c.totalTurns + inOh);
                if (rate > maxRate) maxRate = rate;
            }
            double rEff;
            if (N == 2) {
                rEff = clamp(maxRate * 0.94, 1.2, 12.5);
            } else {
                rEff = clamp(maxRate * 0.92, 1.2, 9.5);
            }

            int bestD = -1;
            double bestScore = -1e18;
            for (const auto& c : cands) {
                int remAfter = remTurns - c.totalTurns;
                double riskPen = (c.margin == 1 ? (N == 4 ? 12.0 : 4.0) : 0.0) + (c.homeMargin <= 0 ? 6.0 : 0.0);
                double endgameFinalBonus = (meleeEndgame && remAfter <= 3) ? (c.weightedGain * 0.14) : 0.0;
                double sc;
                if (endgameMode) {
                    sc = c.weightedGain + futureValue(remAfter, rEff, meleeEndgame) + endgameFinalBonus - riskPen + c.tieBreak;
                } else {
                    sc = c.weightedGain + futureValue(remAfter, rEff, false)
                         + (c.weightedGain / (double)(c.totalTurns + 2)) * 4.0 - riskPen + c.tieBreak;
                }
                if (sc > bestScore) {
                    bestScore = sc;
                    bestD = c.firstDir;
                }
            }

            if (hunt.active && hunt.score > 25.0 && maxRate < 2.2) {
                return hunt.dir;
            }
            if (bestD >= 0) return bestD;
        }

        if (!exits.empty()) {
            int nearestIdx = 0;
            for (int i = 1; i < (int)exits.size(); i++) {
                if (exits[i].transit < exits[nearestIdx].transit) nearestIdx = i;
            }
            int fd = exits[nearestIdx].firstDir;
            if (fd >= 0 && risk[fd].legal && !risk[fd].canHeadOnWithAnyEnemy) return fd;
        }
    }

    for (int d : {me.dir, 0, 1, 2, 3}) {
        if (risk[d].legal && !risk[d].canBeCutByEnemy && !risk[d].canHeadOnWithAnyEnemy) return d;
    }
    for (int d : {me.dir, 0, 1, 2, 3}) {
        if (risk[d].legal) return d;
    }
    return me.dir;
}

bool readState(GameState& st) {
    string tok;
    if (!(cin >> tok)) return false;
    cin >> st.turn;
    for (int i = 0; i < N; i++) {
        int id;
        char d;
        Player q;
        cin >> tok >> id >> q.x >> q.y >> d >> q.trailLen >> q.area >> q.deaths;
        q.dir = dirIndex(d);
        st.p[id] = q;
    }

    if (st.turn == 0) {
        for (int i = 0; i < N; i++) {
            initDirs[i] = st.p[i].dir;
            eliminated[i] = false;
        }
        empRate = (N == 2) ? 2.8 : 2.6;
        lastCaptureTurn = 0;
    } else if (hasPrev) {
        for (int i = 0; i < N; i++) {
            if (i == ME) continue;
            if (st.p[i].x == prevPlayers[i].x && st.p[i].y == prevPlayers[i].y &&
                st.p[i].deaths == prevPlayers[i].deaths) {
                eliminated[i] = true;
            }
        }
    }

    for (int p = 0; p < N; p++) {
        memset(st.ownerMask[p], 0, sizeof(uint64_t) * H);
        memset(st.trailMask[p], 0, sizeof(uint64_t) * H);
        st.trailCells[p].clear();
    }
    memset(st.neutralMask, 0, sizeof(uint64_t) * H);

    cin >> tok; // OWNER
    string row;
    for (int y = 0; y < H; y++) {
        cin >> row;
        for (int x = 0; x < W; x++) {
            char c = row[x];
            int k = y * W + x;
            if (c == '.') {
                st.owner[k] = -1;
                st.neutralMask[y] |= (1ULL << x);
            } else {
                int p = c - '0';
                st.owner[k] = (int8_t)p;
                st.ownerMask[p][y] |= (1ULL << x);
            }
        }
    }

    cin >> tok; // TRAIL
    for (int y = 0; y < H; y++) {
        cin >> row;
        for (int x = 0; x < W; x++) {
            char c = row[x];
            int k = y * W + x;
            if (c == '.') {
                st.trail[k] = -1;
            } else {
                int p = c - '0';
                st.trail[k] = (int8_t)p;
                st.trailMask[p][y] |= (1ULL << x);
                st.trailCells[p].push_back(k);
            }
        }
    }
    cin >> tok; // END
    return true;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);

    string tok;
    if (!(cin >> tok)) return 0;
    cin >> W >> H >> MAX_TURNS >> N >> ME >> MOVE_MS >> INIT_MS;
    CELLS = W * H;
    ROW_MASK = (W == 64) ? ~0ULL : ((1ULL << W) - 1ULL);
    BORDER_COL_MASK = 1ULL | (1ULL << (W - 1));

    memset(protOwner, -1, sizeof(protOwner));
    memset(otherProtMask, 0, sizeof(otherProtMask));
    memset(myProtMask, 0, sizeof(myProtMask));
    memset(centerMask, 0, sizeof(centerMask));
    memset(edgeMask, 0, sizeof(edgeMask));

    int cPadX = W / 4;
    int cPadY = H / 4;
    for (int y = 0; y < H; y++) {
        for (int x = 0; x < W; x++) {
            if (x >= cPadX && x < W - cPadX && y >= cPadY && y < H - cPadY) {
                centerMask[y] |= (1ULL << x);
            }
            if (x == 0 || x == W - 1 || y == 0 || y == H - 1) {
                edgeMask[y] |= (1ULL << x);
            }
        }
    }

    for (int i = 0; i < N; i++) {
        int id, x, y;
        cin >> tok >> id >> x >> y;
        spawns[id] = {x, y};
        for (int dy = -1; dy <= 1; dy++) {
            for (int dx = -1; dx <= 1; dx++) {
                int px = x + dx, py = y + dy;
                if (inb(px, py)) {
                    protOwner[idx(px, py)] = (int8_t)id;
                    if (id == ME) myProtMask[py] |= (1ULL << px);
                    else otherProtMask[py] |= (1ULL << px);
                }
            }
        }
    }

    GameState st;
    while (readState(st)) {
        int d = decide(st);
        for (int i = 0; i < N; i++) prevPlayers[i] = st.p[i];
        hasPrev = true;
        cout << st.turn << ' ' << DC[d] << '\n' << flush;
    }
    return 0;
}
