// Territory battle bot: safe rectangular loop planner + tactical cuts.
#include <bits/stdc++.h>
using namespace std;

static const int DX[4] = {0, 0, -1, 1};
static const int DY[4] = {-1, 1, 0, 0};
static const char DC[4] = {'U', 'D', 'L', 'R'};
static int OPP[4] = {1, 0, 3, 2};
static inline int dirIndex(char c) { return string("UDLR").find(c); }

#ifndef HUNT_T0
#define HUNT_T0 3.5
#endif
#ifndef HUNT_MID
#define HUNT_MID 11.0
#endif
#ifndef HUNT_OUT
#define HUNT_OUT 8.0
#endif

#ifndef TRAVEL_MAX
#define TRAVEL_MAX 14
#endif

static const int MAXC = 48 * 48;
int W, H, MAXT, N, ME, MOVE_MS, INIT_MS;
int SPAWNX[4], SPAWNY[4];
int ownerG[MAXC], trailG[MAXC], protG[MAXC];
int turnNow;

struct Player {
    int x, y, dir, trailLen, area, deaths;
};
Player P[4];

struct State {
    int turn;
    Player p[4];
};

inline int cellOf(int x, int y) { return y * W + x; }
inline bool inb(int x, int y) { return x >= 0 && x < W && y >= 0 && y < H; }

// ---------- input ----------
bool readState(State& s) {
    string tok;
    if (!(cin >> tok)) return false;
    cin >> s.turn;
    for (int i = 0; i < N; i++) {
        int id; char d;
        cin >> tok >> id >> P[id].x >> P[id].y >> d >> P[id].trailLen >> P[id].area >> P[id].deaths;
        P[id].dir = dirIndex(d);
    }
    cin >> tok; // OWNER
    string row;
    for (int y = 0; y < H; y++) {
        cin >> row;
        for (int x = 0; x < W; x++) {
            char c = row[x];
            ownerG[y * W + x] = (c == '.') ? -1 : (c - '0');
        }
    }
    cin >> tok; // TRAIL
    for (int y = 0; y < H; y++) {
        cin >> row;
        for (int x = 0; x < W; x++) {
            char c = row[x];
            trailG[y * W + x] = (c == '.') ? -1 : (c - '0');
        }
    }
    cin >> tok; // END
    for (int i = 0; i < N; i++) s.p[i] = P[i];
    return true;
}

// ---------- scratch ----------
static unsigned char wallB[MAXC], seenB[MAXC];
static int stk[MAXC];
static int prefixCap[49 * 49];     // capturable count prefix
static int prefixEnemy[49 * 49];   // enemy-owned capturable prefix
static bool ownMask[MAXC];

inline int prefixRect(int* pref, int x1, int y1, int x2, int y2) {
    // inclusive coords
    int Wp = W + 1;
    return pref[(y2 + 1) * Wp + (x2 + 1)] - pref[y1 * Wp + (x2 + 1)]
         - pref[(y2 + 1) * Wp + x1] + pref[y1 * Wp + x1];
}

struct GainRes { int gain; int neutral; int enemy; int enemyBy[4]; };

inline void addGained(GainRes& res, int k) {
    if (protG[k] != -1 && protG[k] != ME) return;
    int o = ownerG[k];
    res.gain++;
    if (o == -1) res.neutral++;
    else if (o != ME) { res.enemy++; if (o >= 0 && o < 4) res.enemyBy[o]++; }
}

double gThreatScale = 0.5;
double gBaseThreat = 0.5;
int gDeathStreak = 0;
int gLastDeathTurn = -1000;
double enemyWeight(int j) {
    int maxOther = 1;
    for (int k = 0; k < N; k++) if (k != ME) maxOther = max(maxOther, P[k].area);
    double ratio = (double)P[j].area / maxOther;
    double w = 1.55 + 0.50 * ratio;
    if (P[j].area > P[ME].area) w += 0.30;
    return w;
}
double weightedOf(const GainRes& g) {
    double w = g.neutral;
    for (int j = 0; j < N; j++) if (j != ME) w += enemyWeight(j) * g.enemyBy[j];
    return w;
}

// compute gain if given trail cells were closed into our territory now
GainRes computeGain(const int* tc, int ntc, bool addExisting) {
    memset(wallB, 0, W * H);
    for (int k = 0; k < W * H; k++) if (ownerG[k] == ME) wallB[k] = 1;
    if (addExisting) {
        for (int k = 0; k < W * H; k++) if (trailG[k] == ME) wallB[k] = 1;
    }
    for (int i = 0; i < ntc; i++) wallB[tc[i]] = 1;
    memset(seenB, 0, W * H);
    int sp = 0;
    auto push = [&](int k) {
        if (!wallB[k] && !seenB[k]) { seenB[k] = 1; stk[sp++] = k; }
    };
    for (int x = 0; x < W; x++) { push(x); push((H - 1) * W + x); }
    for (int y = 0; y < H; y++) { push(y * W); push(y * W + W - 1); }
    while (sp) {
        int k = stk[--sp];
        int x = k % W;
        if (k >= W) push(k - W);
        if (k < W * (H - 1)) push(k + W);
        if (x > 0) push(k - 1);
        if (x < W - 1) push(k + 1);
    }
    GainRes res{};
    res.gain = res.neutral = res.enemy = 0;
    for (int j = 0; j < 4; j++) res.enemyBy[j] = 0;
    for (int k = 0; k < W * H; k++) {
        if (wallB[k] || seenB[k]) continue;
        addGained(res, k);
    }
    // trail cells themselves
    if (addExisting) {
        for (int k = 0; k < W * H; k++) if (trailG[k] == ME) {
            addGained(res, k);
        }
    }
    for (int i = 0; i < ntc; i++) {
        int k = tc[i];
        if (addExisting && trailG[k] == ME) continue; // avoid double count existing
        addGained(res, k);
    }
    return res;
}

// ---------- plan state ----------
vector<int> planDirs;
int planIdx = 0;
int prevDeaths = 0;
bool insideMode = true;
bool planHunt = false;

void clearPlan() { planDirs.clear(); planIdx = 0; planHunt = false; }
inline bool planActive() { return planIdx < (int)planDirs.size(); }
inline int planSize() { return (int)planDirs.size() - planIdx; }
inline int planNext() { return planDirs[planIdx]; }

int gRiskOffset = 0;
double gLongBase = 0.985;
double pTotal(const int* mdJ, int totalTime);
double longFactor(int totalTime) {
    if (totalTime <= 22) return 1.0;
    return pow(gLongBase, totalTime - 22);
}
double riskProb(const int* mdJ, int totalTime) {
    double p0 = pTotal(mdJ, totalTime);
    if (p0 >= 0.995) return p0; // opponent cannot reach any trail cell even by beeline
    return p0 * longFactor(totalTime);
}
double threatOpp(int d, int totalTime) {
    if (d > 99990) return 0.0;
    if (d <= 1) return 0.95;
    if (d == 2) return 0.85;
    if (d == 3) return 0.73;
    if (d == 4) return 0.61;
    if (d == 5) return 0.50;
    int margin = d - totalTime + gRiskOffset;
    if (margin >= 5) return 0.0;
    if (margin >= 3) return 0.02;
    if (margin >= 1) return 0.06;
    if (margin >= 0) return 0.11;
    if (margin >= -2) return 0.20;
    if (margin >= -5) return 0.32;
    if (margin >= -9) return 0.44;
    if (margin >= -15) return 0.55;
    return 0.65;
}
double pTotal(const int* mdJ, int totalTime) {
    double prod = 1.0;
    for (int j = 0; j < N; j++) {
        if (j == ME) continue;
        int d = mdJ[j];
        double thr = threatOpp(d, totalTime) * gThreatScale;
        // Proximity floor: an opponent right next to our trail is dangerous regardless of style.
        double floorThr = 0.0;
        if (d <= 1) floorThr = 0.90;
        else if (d == 2) floorThr = 0.80;
        else if (d == 3) floorThr = 0.66;
        else if (d == 4) floorThr = 0.52;
        else if (d == 5) floorThr = 0.42;
        if (thr < floorThr) thr = floorThr;
        if (thr > 0.95) thr = 0.95;
        double surv = 1.0 - thr;
        // cautious when ahead late: lower survival estimate
        if (gRiskOffset < 0) surv *= (gRiskOffset <= -3 ? 0.65 : 0.9);
        else if (gRiskOffset > 0) surv = min(1.0, surv * 1.25 + 0.05);
        prod *= max(0.02, surv);
    }
    return max(prod, 0.05);
}
double safeProb(int margin) {
    // used for simple single-threshold comparisons: approximate with margin only
    int m = margin + gRiskOffset;
    if (m >= 4) return 1.0;
    if (m >= 2) return 0.93;
    if (m >= 0) return 0.84;
    if (m >= -3) return 0.68;
    if (m >= -6) return 0.55;
    if (m >= -10) return 0.45;
    return 0.30;
}

// BFS inside own territory: state = cell*4 + dir
static int bfsDist[MAXC * 4];
static int bfsPar[MAXC * 4];
static int bfsQ[MAXC * 4];

void computeTravelBFS() {
    int start = cellOf(P[ME].x, P[ME].y) * 4 + P[ME].dir;
    fill(bfsDist, bfsDist + W * H * 4, -1);
    int qh = 0, qt = 0;
    bfsDist[start] = 0;
    bfsPar[start] = -1;
    bfsQ[qt++] = start;
    while (qh < qt) {
        int st = bfsQ[qh++];
        int k = st >> 2, d = st & 3;
        int x = k % W, y = k / W;
        int cd = bfsDist[st];
        for (int nd = 0; nd < 4; nd++) {
            if (nd == OPP[d]) continue;
            int nx = x + DX[nd], ny = y + DY[nd];
            if (!inb(nx, ny)) continue;
            int nk = ny * W + nx;
            if (ownerG[nk] != ME) continue;
            int ns = nk * 4 + nd;
            if (bfsDist[ns] != -1) continue;
            bfsDist[ns] = cd + 1;
            bfsPar[ns] = st;
            bfsQ[qt++] = ns;
        }
    }
}

vector<int> reconstructTravel(int S, int arrDir) {
    vector<int> res;
    int cur = S * 4 + arrDir;
    int start = cellOf(P[ME].x, P[ME].y) * 4 + P[ME].dir;
    while (cur != start) {
        res.push_back(cur & 3);
        cur = bfsPar[cur];
    }
    reverse(res.begin(), res.end());
    return res;
}

struct Cand {
    short S, d, p, a, b, s3;
    int travelDist, arrDir, L, minDist, approxCap, approxEnemy;
    short mdJ[4];
    double key;
};

vector<Cand> cands;
int oppTrailCntGlobal[4];

// geometric score for loop candidate
void considerCand(int S, int d, int p, int a, int b, int s3,
                  int travelDist, int arrDir, const int* trail, int nt, int turn) {
    if (nt == 0) return;
    int L = nt + 1;
    int totalTime = travelDist + L;
    if (turn + totalTime > MAXT) return;
#ifndef MAXPLAN
#define MAXPLAN 1000
#endif
    if (totalTime > MAXPLAN) return;
    int minx = W, maxx = -1, miny = H, maxy = -1;
    int hitMask = 0;
    for (int i = 0; i < nt; i++) {
        int k = trail[i];
        int x = k % W, y = k / W;
        minx = min(minx, x); maxx = max(maxx, x);
        miny = min(miny, y); maxy = max(maxy, y);
        int tr = trailG[k];
        if (tr >= 0 && tr != ME) hitMask |= (1 << tr);
    }
    int cap = prefixRect(prefixCap, minx, miny, maxx, maxy);
    if (cap <= 0) return;
    int enemy = prefixRect(prefixEnemy, minx, miny, maxx, maxy);
    int killBonus = 0;
    for (int j = 0; j < N; j++) if (j != ME && (hitMask & (1 << j))) {
        killBonus += min(oppTrailCntGlobal[j], 18);
    }
    int minDist = 1000000;
    int mdJ[4] = {99999, 99999, 99999, 99999};
    for (int j = 0; j < N; j++) {
        if (j == ME) continue;
        int px = P[j].x, py = P[j].y;
        int mj = 1000000;
        for (int i = 0; i < nt; i++) {
            int k = trail[i];
            int x = k % W, y = k / W;
            int md = abs(px - x) + abs(py - y);
            if (md < mj) mj = md;
        }
        mdJ[j] = mj;
        if (mj < minDist) minDist = mj;
    }
    double pr = riskProb(mdJ, totalTime);
    double weighted = cap + 0.65 * enemy + 0.75 * killBonus;
    double key = weighted / totalTime * pr - (1.0 - pr) * 0.9;
    if (key <= -1e8) return;
    Cand cc{};
    cc.S = (short)S; cc.d = (short)d; cc.p = (short)p; cc.a = (short)a; cc.b = (short)b; cc.s3 = (short)s3;
    cc.travelDist = travelDist; cc.arrDir = arrDir; cc.L = L; cc.minDist = minDist;
    cc.approxCap = cap; cc.approxEnemy = enemy;
    for (int j = 0; j < 4; j++) cc.mdJ[j] = (short)mdJ[j];
    cc.key = key;
    cands.push_back(cc);
}

void reconstructTrail(const Cand& c, vector<int>& trail) {
    trail.clear();
    int sx = c.S % W, sy = c.S / W;
    int x = sx, y = sy;
    int od = OPP[c.d];
    for (int i = 0; i < c.a; i++) { x += DX[c.d]; y += DY[c.d]; trail.push_back(y * W + x); }
    for (int i = 0; i < c.b; i++) { x += DX[c.p]; y += DY[c.p]; trail.push_back(y * W + x); }
    for (int i = 0; i < c.s3; i++) { x += DX[od]; y += DY[od]; trail.push_back(y * W + x); }
}

// plan from inside own territory. returns true if plan set.
bool planInside(int turn) {
#ifdef DBG
    auto tPlan0 = chrono::steady_clock::now();
#endif
    computeTravelBFS();
    // prefix sums
    int Wp = W + 1;
    fill(prefixCap, prefixCap + Wp * (H + 1), 0);
    fill(prefixEnemy, prefixEnemy + Wp * (H + 1), 0);
    for (int y = 0; y < H; y++) {
        for (int x = 0; x < W; x++) {
            int k = y * W + x;
            int cap = (ownerG[k] != ME && (protG[k] == -1 || protG[k] == ME)) ? 1 : 0;
            int en = (cap && ownerG[k] >= 0 && ownerG[k] != ME) ? 1 : 0;
            prefixCap[(y + 1) * Wp + (x + 1)] = prefixCap[y * Wp + (x + 1)] + prefixCap[(y + 1) * Wp + x] - prefixCap[y * Wp + x] + cap;
            prefixEnemy[(y + 1) * Wp + (x + 1)] = prefixEnemy[y * Wp + (x + 1)] + prefixEnemy[(y + 1) * Wp + x] - prefixEnemy[y * Wp + x] + en;
        }
    }
    cands.clear();
    for (int j = 0; j < 4; j++) oppTrailCntGlobal[j] = 0;
    for (int k = 0; k < W * H; k++) {
        int tr = trailG[k];
        if (tr >= 0 && tr != ME) oppTrailCntGlobal[tr]++;
    }
    int remaining = MAXT - turn;
    if (remaining < 3) return false;
    int maxDepth = min(22, remaining - 2);
    int maxWidth = min(24, remaining - 2);
    int maxSeg3 = 28;
    // If no boundary cell is reachable within 14 travel steps (e.g., just respawned deep inside),
    // first walk through own territory toward the nearest boundary cell.
    {
        bool anyNear = false;
        int bestS = -1, bestA = -1, bestD = 1e9;
        for (int S = 0; S < W * H; S++) {
            if (ownerG[S] != ME) continue;
            int sx = S % W, sy = S / W;
            bool boundary = false;
            for (int d = 0; d < 4; d++) {
                int nx = sx + DX[d], ny = sy + DY[d];
                if (inb(nx, ny) && ownerG[ny * W + nx] != ME) { boundary = true; break; }
            }
            if (!boundary) continue;
            for (int a2 = 0; a2 < 4; a2++) {
                int dd = bfsDist[S * 4 + a2];
                if (dd < 0) continue;
                if (dd <= TRAVEL_MAX) anyNear = true;
                if (dd < bestD) { bestD = dd; bestS = S; bestA = a2; }
            }
        }
        if (!anyNear) {
            if (bestS < 0) return false;
            clearPlan();
            planDirs = reconstructTravel(bestS, bestA);
            planIdx = 0;
            return true;
        }
    }
    int pathBuf[128];
    // iterate own boundary cells
    for (int S = 0; S < W * H; S++) {
        if (ownerG[S] != ME) continue;
        int sx = S % W, sy = S / W;
        bool boundary = false;
        for (int d = 0; d < 4; d++) {
            int nx = sx + DX[d], ny = sy + DY[d];
            if (inb(nx, ny) && ownerG[ny * W + nx] != ME) { boundary = true; break; }
        }
        if (!boundary) continue;
        for (int d = 0; d < 4; d++) {
            int nx = sx + DX[d], ny = sy + DY[d];
            if (!inb(nx, ny)) continue;
            int nk = ny * W + nx;
            if (ownerG[nk] == ME) continue;
            // best travel
            int bestDist = -1, bestArr = -1;
            for (int a2 = 0; a2 < 4; a2++) {
                if (a2 == OPP[d]) continue;
                int dd = bfsDist[S * 4 + a2];
                if (dd >= 0 && (bestDist < 0 || dd < bestDist)) { bestDist = dd; bestArr = a2; }
            }
            if (bestDist < 0 || bestDist > TRAVEL_MAX) continue;
            if (bestDist + 3 > remaining) continue;
            for (int p = 0; p < 4; p++) {
                if (p == d || p == OPP[d]) continue;
                int cx = sx, cy = sy;
                int maxA = min(maxDepth, remaining - bestDist - 2);
                int od = OPP[d];
                for (int a = 1; a <= maxA; a++) {
                    int ax = cx + DX[d], ay = cy + DY[d];
                    if (!inb(ax, ay)) break;
                    int ak = ay * W + ax;
                    if (ownerG[ak] == ME) break;
                    cx = ax; cy = ay;
                    pathBuf[a - 1] = ak;
                    int maxB = min(maxWidth, remaining - bestDist - a - 1);
                    int tx = cx, ty = cy;
                    int baseAB = a;
                    for (int b = 1; b <= maxB; b++) {
                        int bx = tx + DX[p], by = ty + DY[p];
                        if (!inb(bx, by)) break;
                        int bk = by * W + bx;
                        if (ownerG[bk] == ME) break;
                        tx = bx; ty = by;
                        pathBuf[a + b - 1] = bk;
                        int len = a + b;
                        int ux = tx, uy = ty;
                        int maxS3 = min(maxSeg3, remaining - bestDist - a - b - 1);
                        if (maxS3 < 0) break;
                        for (int s3 = 0; s3 <= maxS3; s3++) {
                            int vx = ux + DX[od], vy = uy + DY[od];
                            if (!inb(vx, vy)) break;
                            int vk = vy * W + vx;
                            if (ownerG[vk] == ME) {
                                considerCand(S, d, p, a, b, s3, bestDist, bestArr, pathBuf, len, turn);
                                break;
                            }
                            if (s3 == maxS3) break;
                            pathBuf[len++] = vk;
                            ux = vx; uy = vy;
                        }
                    }
                    (void)baseAB;
                }
            }
        }
    }
    if (cands.empty()) return false;
    // shortlist: keep top candidates per total-time bucket to preserve diversity
    static const int BTH[8] = {13, 17, 21, 27, 34, 43, 56, 100000};
    vector<int> bucketIds[8];
    for (int i = 0; i < (int)cands.size(); i++) {
        int tt = cands[i].travelDist + cands[i].L;
        int b = 0;
        while (b < 7 && tt >= BTH[b]) b++;
        bucketIds[b].push_back(i);
    }
    vector<int> evalIds;
    evalIds.reserve(700);
    for (int b = 0; b < 8; b++) {
        auto& v = bucketIds[b];
        int lim = (b >= 5) ? 45 : ((b == 0) ? 60 : 85);
        if ((int)v.size() > lim) {
            nth_element(v.begin(), v.begin() + lim, v.end(),
                        [&](int A, int B) { return cands[A].key > cands[B].key; });
            v.resize(lim);
        }
        for (int id : v) evalIds.push_back(id);
    }
    // exact evaluation
    int bestIdx = -1;
    double bestScore = -1e18;
    vector<int> tr;
    int exactBestGain = 0;
    for (int id : evalIds) {
        Cand& c = cands[id];
        reconstructTrail(c, tr);
        GainRes g = computeGain(tr.data(), (int)tr.size(), false);
        if (g.gain <= 0) continue;
        int totalTime = c.travelDist + c.L;
        int mdArr[4]; for (int j = 0; j < 4; j++) mdArr[j] = c.mdJ[j];
        double pr = riskProb(mdArr, totalTime);
        int hitMask = 0;
        for (int k : tr) {
            int trr = trailG[k];
            if (trr >= 0 && trr != ME) hitMask |= (1 << trr);
        }
        int killBonus = 0;
        for (int j = 0; j < N; j++) if (j != ME && (hitMask & (1 << j))) {
            killBonus += min(oppTrailCntGlobal[j], 18);
        }
        double weighted = weightedOf(g) + 0.75 * killBonus;
        double score = weighted / totalTime * pr - (1.0 - pr) * 1.6;
        // slight preference for safety if equal efficiency? small
        if (score > bestScore) { bestScore = score; bestIdx = id; exactBestGain = g.gain; }
    }
    if (bestIdx < 0) return false;
    if (bestScore < -0.2) return false; // prefer waiting if terrible
    Cand best = cands[bestIdx];
#ifdef DBG
    {
        vector<int> tr2; reconstructTrail(best, tr2);
        GainRes gg = computeGain(tr2.data(), (int)tr2.size(), false);
        double ms = chrono::duration<double, milli>(chrono::steady_clock::now() - tPlan0).count();
        fprintf(stderr, "T%d PLAN S(%d,%d) d%d p%d a%d b%d s3%d travel%d L%d gain%d/%d/%d margin%d score%.2f cands%d ms%.1f\n",
                turn, best.S % W, best.S / W, best.d, best.p, best.a, best.b, best.s3,
                best.travelDist, best.L, gg.gain, gg.neutral, gg.enemy, best.minDist - (best.travelDist + best.L), bestScore,
                (int)cands.size(), ms);
    }
#endif
    clearPlan();
    vector<int> travel = reconstructTravel(best.S, best.arrDir);
    planDirs = travel;
    int od = OPP[best.d];
    for (int i = 0; i < best.a; i++) planDirs.push_back(best.d);
    for (int i = 0; i < best.b; i++) planDirs.push_back(best.p);
    for (int i = 0; i < best.s3; i++) planDirs.push_back(od);
    planDirs.push_back(od); // final entering own
    planIdx = 0;
    return true;
}

// ---------- abort / escape BFS ----------
static int abDist[MAXC * 4], abPar[MAXC * 4], abQ[MAXC * 4], abParDir[MAXC * 4];
static bool abDanger[MAXC];

bool bfsHomeOnce(int avoidDanger, vector<int>& path) {
    int hk = cellOf(P[ME].x, P[ME].y);
    int start = hk * 4 + P[ME].dir;
    fill(abDist, abDist + W * H * 4, -1);
    int qh = 0, qt = 0;
    abDist[start] = 0; abPar[start] = -1;
    abQ[qt++] = start;
    while (qh < qt) {
        int st = abQ[qh++];
        int k = st >> 2, d = st & 3;
        int x = k % W, y = k / W;
        for (int nd = 0; nd < 4; nd++) {
            if (nd == OPP[d]) continue;
            int nx = x + DX[nd], ny = y + DY[nd];
            if (!inb(nx, ny)) continue;
            int nk = ny * W + nx;
            if (trailG[nk] == ME) continue; // own trail => self death
            if (avoidDanger && abDanger[nk]) continue;
            if (ownerG[nk] == ME) {
                vector<int> rev;
                rev.push_back(nd);
                int cur = st;
                while (abPar[cur] != -1) {
                    rev.push_back(cur & 3);
                    cur = abPar[cur];
                }
                reverse(rev.begin(), rev.end());
                path = rev;
                return true;
            }
            int ns = nk * 4 + nd;
            if (abDist[ns] != -1) continue;
            abDist[ns] = abDist[st] + 1;
            abPar[ns] = st;
            abQ[qt++] = ns;
        }
    }
    return false;
}

bool bfsHome(const State& s, vector<int>& path, int& outLen) {
    path.clear();
    int hk = cellOf(P[ME].x, P[ME].y);
    if (ownerG[hk] == ME) { outLen = 0; return true; }
    memset(abDanger, 0, W * H);
    for (int j = 0; j < N; j++) {
        if (j == ME) continue;
        int x = P[j].x, y = P[j].y, d = P[j].dir;
        for (int nd = 0; nd < 4; nd++) {
            if (nd == OPP[d]) continue;
            int nx = x + DX[nd], ny = y + DY[nd];
            if (inb(nx, ny)) abDanger[ny * W + nx] = true;
        }
    }
    if (bfsHomeOnce(1, path)) { outLen = (int)path.size(); return true; }
    if (bfsHomeOnce(0, path)) { outLen = (int)path.size(); return true; }
    return false;
}

// ---------- hunt (go cut opponent trail within a few steps) ----------
static int huDist[MAXC * 4], huPar[MAXC * 4], huQ[MAXC * 4];
struct HuntGoal { int state, dir, plen, owner; double baseVal; };
bool findHunt(const State& s, vector<int>& path, double& bestValOut) {
    path.clear();
    bestValOut = -1e9;
    int hk = cellOf(P[ME].x, P[ME].y);
    int start = hk * 4 + P[ME].dir;
    fill(huDist, huDist + W * H * 4, -1);
    int qh = 0, qt = 0;
    huDist[start] = 0; huPar[start] = -1;
    huQ[qt++] = start;
    int trailCnt[4] = {0, 0, 0, 0};
    int ownLandTrailCnt[4] = {0, 0, 0, 0};
    for (int k = 0; k < W * H; k++) {
        int t = trailG[k];
        if (t >= 0 && t != ME) {
            trailCnt[t]++;
            if (ownerG[k] == ME) ownLandTrailCnt[t]++;
        }
    }
    int ownLandTotal = 0;
    for (int j = 0; j < 4; j++) if (j != ME) ownLandTotal += ownLandTrailCnt[j];
    int maxDepth = (ownLandTotal > 0) ? 22 : 14;
    vector<HuntGoal> goals;
    while (qh < qt) {
        int st = huQ[qh++];
        int k = st >> 2, d = st & 3;
        int cd = huDist[st];
        if (cd >= maxDepth) continue;
        int x = k % W, y = k / W;
        for (int nd = 0; nd < 4; nd++) {
            if (nd == OPP[d]) continue;
            int nx = x + DX[nd], ny = y + DY[nd];
            if (!inb(nx, ny)) continue;
            int nk = ny * W + nx;
            if (trailG[nk] == ME) continue; // self death
            int tr = trailG[nk];
            if (tr >= 0 && tr != ME) {
                int plen = cd + 1;
                if (plen <= 2) continue; // adjacent handled directly
                int far = abs(P[tr].x - SPAWNX[tr]) + abs(P[tr].y - SPAWNY[tr]);
                double val = 0.9 * trailCnt[tr] + 0.15 * far - 1.7 * plen - 1.0;
                if (ownLandTrailCnt[tr] > 0) val += min(30.0, 2.0 * ownLandTrailCnt[tr]) + 4.0;
                if (gRiskOffset < 0) val -= 2.0;
                if (enemyWeight(tr) > 2.0) val += 0.8; // leader target slightly better
                goals.push_back({st, nd, plen, tr, val});
                continue;
            }
            int ns = nk * 4 + nd;
            if (huDist[ns] != -1) continue;
            huDist[ns] = cd + 1;
            huPar[ns] = st;
            huQ[qt++] = ns;
        }
    }
    if (goals.empty()) return false;
    sort(goals.begin(), goals.end(), [](const HuntGoal& A, const HuntGoal& B) {
        return A.baseVal > B.baseVal;
    });
    int maxEval = min((int)goals.size(), 40);
    double bestAdj = -1e9;
    vector<int> bestPath;
    for (int gi = 0; gi < maxEval; gi++) {
        const HuntGoal& g = goals[gi];
        if (g.baseVal <= -5.0 && bestAdj > -1e8) break;
        vector<int> rev;
        rev.push_back(g.dir);
        int cur = g.state;
        while (huPar[cur] != -1) {
            rev.push_back(cur & 3);
            cur = huPar[cur];
        }
        reverse(rev.begin(), rev.end());
        // simulate path to find exposed trail cells
        int x = P[ME].x, y = P[ME].y, d = P[ME].dir;
        int exposed[64]; int ne = 0;
        bool valid = true;
        for (int nd : rev) {
            if (nd == OPP[d]) { valid = false; break; }
            int nx = x + DX[nd], ny = y + DY[nd];
            if (!inb(nx, ny)) { valid = false; break; }
            int nk = ny * W + nx;
            if (trailG[nk] == ME) { valid = false; break; }
            if (ownerG[nk] != ME) exposed[ne++] = nk;
            if (trailG[nk] >= 0 && trailG[nk] != ME && nk != ny * W + nx) {}
            x = nx; y = ny; d = nd;
        }
        if (!valid) continue;
        int plen = (int)rev.size();
        double psafe = 1.0;
        if (ne > 0) {
            int totalExpo = plen * 2 + 2;
            for (int j = 0; j < N; j++) {
                if (j == ME) continue;
                int md = 1000000;
                for (int ei = 0; ei < ne; ei++) {
                    int ex = exposed[ei] % W, ey = exposed[ei] / W;
                    int dd = abs(P[j].x - ex) + abs(P[j].y - ey);
                    if (dd < md) md = dd;
                }
                double thr = threatOpp(md, totalExpo) * gThreatScale;
                if (thr > 0.92) thr = 0.92;
                psafe *= (1.0 - thr);
            }
            psafe = max(psafe, 0.04);
        }
        double adj = g.baseVal * psafe - (1.0 - psafe) * (plen * 0.7);
        if (adj > bestAdj) { bestAdj = adj; bestPath = rev; }
    }
    if (bestAdj <= -1e8) return false;
    path = bestPath;
    bestValOut = bestAdj;
#ifdef NOHUNT
    return false;
#endif
    return true;
}

// ---------- tactical helpers ----------
// enumerate legal directions (not reverse, in board)
inline void oppPossibleTargets(int j, int* arr, int& cnt) {
    cnt = 0;
    int x = P[j].x, y = P[j].y, d = P[j].dir;
    for (int nd = 0; nd < 4; nd++) {
        if (nd == OPP[d]) continue;
        int nx = x + DX[nd], ny = y + DY[nd];
        if (!inb(nx, ny)) continue;
        arr[cnt++] = ny * W + nx;
    }
}

bool isDangerCell(int cell) {
    int arr[4], cnt;
    for (int j = 0; j < N; j++) {
        if (j == ME) continue;
        oppPossibleTargets(j, arr, cnt);
        for (int i = 0; i < cnt; i++) if (arr[i] == cell) return true;
    }
    return false;
}

// can opponent j retaliate swap/head-on if we target cell `tgt` from our current cell
bool survivesAttack(int target) {
    int curCell = cellOf(P[ME].x, P[ME].y);
    int arr[4], cnt;
    for (int j = 0; j < N; j++) {
        if (j == ME) continue;
        oppPossibleTargets(j, arr, cnt);
        for (int i = 0; i < cnt; i++) {
            if (arr[i] == target) return false; // same target head-on
            if (target == cellOf(P[j].x, P[j].y) && arr[i] == curCell) return false; // swap
        }
    }
    return true;
}

// if any opponent can cut our trail on THIS turn (pre-move trail)
bool currentlyCuttable() {
    if (P[ME].trailLen == 0) {
        // our trail grid may still empty
    }
    int arr[4], cnt;
    for (int j = 0; j < N; j++) {
        if (j == ME) continue;
        oppPossibleTargets(j, arr, cnt);
        for (int i = 0; i < cnt; i++) {
            if (trailG[arr[i]] == ME) return true;
        }
    }
    return false;
}

int opponentTrailCount(int j) {
    int c = 0;
    for (int k = 0; k < W * H; k++) if (trailG[k] == j) c++;
    return c;
}

// choose an inside waiting move
int waitingMove() {
    int cur = P[ME].dir;
    int cx = P[ME].x, cy = P[ME].y;
    int best = -1, bestScore = -1000000;
    int arr[4], cnt;
    vector<int> danger(W * H, 0);
    for (int j = 0; j < N; j++) {
        if (j == ME) continue;
        oppPossibleTargets(j, arr, cnt);
        for (int i = 0; i < cnt; i++) danger[arr[i]]++;
    }
    for (int d = 0; d < 4; d++) {
        if (d == OPP[cur]) continue;
        int nx = cx + DX[d], ny = cy + DY[d];
        if (!inb(nx, ny)) continue;
        int nk = ny * W + nx;
        if (trailG[nk] == ME) continue;
        int sc = 0;
        if (ownerG[nk] == ME) sc += 100;
        else sc -= 100; // prefer staying inside
        sc -= danger[nk] * 30;
        // prefer moving toward far side / center? just distance from others
        int md = 1000;
        for (int j = 0; j < N; j++) if (j != ME) md = min(md, abs(P[j].x - nx) + abs(P[j].y - ny));
        sc += md;
        if (sc > bestScore) { bestScore = sc; best = d; }
    }
    if (best < 0) return cur;
    return best;
}

// evaluate future trail set from current state + plan dirs (remaining)
bool simulatePlanTrail(const vector<int>& dirs, int from, vector<int>& trailSet, int& L, int& finalGainFallback) {
    // returns true if plan valid and ends in own cell
    trailSet.clear();
    for (int k = 0; k < W * H; k++) if (trailG[k] == ME) trailSet.push_back(k);
    int x = P[ME].x, y = P[ME].y, d = P[ME].dir;
    int total = (int)dirs.size() - from;
    for (int idx = from; idx < (int)dirs.size(); idx++) {
        int nd = dirs[idx];
        if (nd == OPP[d]) return false;
        int nx = x + DX[nd], ny = y + DY[nd];
        if (!inb(nx, ny)) return false;
        int nk = ny * W + nx;
        bool last = (idx == (int)dirs.size() - 1);
        if (trailG[nk] == ME) return false;
        if (ownerG[nk] == ME) {
            if (!last) return false; // unexpected early capture
            L = idx - from + 1;
            return true;
        }
        if (last) return false; // doesn't end at home
        trailSet.push_back(nk);
        x = nx; y = ny; d = nd;
    }
    return false;
}

int minOppDistToSet(const vector<int>& cells) {
    if (cells.empty()) return 1000000;
    int md = 1000000;
    for (int j = 0; j < N; j++) {
        if (j == ME) continue;
        int px = P[j].x, py = P[j].y;
        for (int k : cells) {
            int x = k % W, y = k / W;
            int dd = abs(px - x) + abs(py - y);
            if (dd < md) md = dd;
        }
    }
    return md;
}

// main decision for one turn
int decide(const State& s) {
    int turn = s.turn;
    int curDir = P[ME].dir;
    int hx = P[ME].x, hy = P[ME].y;
    int hcell = cellOf(hx, hy);
    bool trailExists = (P[ME].trailLen > 0);
    bool inside = (ownerG[hcell] == ME) && !trailExists;
    if (P[ME].deaths != prevDeaths) {
        prevDeaths = P[ME].deaths;
        if (turn - gLastDeathTurn <= 35) gDeathStreak++;
        else gDeathStreak = 1;
        gLastDeathTurn = turn;
        clearPlan();
    } else if (turn - gLastDeathTurn > 90) {
        gDeathStreak = 0;
    }
    {
        double mult = 1.0;
        if (gDeathStreak >= 2) mult = min(2.2, 1.0 + 0.4 * (gDeathStreak - 1));
        gThreatScale = min(1.0, gBaseThreat * mult);
        int greater = 0;
        for (int j = 0; j < N; j++) if (j != ME && P[j].area > P[ME].area) greater++;
        int rank = greater + 1;
        gRiskOffset = 0;
#ifndef RISK_AHEAD
#define RISK_AHEAD -3
#endif
#ifndef RISK_BEHIND
#define RISK_BEHIND 3
#endif
        if (turn >= 500) gRiskOffset = (rank == 1) ? RISK_AHEAD : RISK_BEHIND;
        else if (turn >= 430 && rank == 1) gRiskOffset = -1;
        else if (turn >= 430 && rank >= 3) gRiskOffset = 2;
    }
    // safety: if state has no own trail but plan was outside... handled by death; also if inside mode changed unexpectedly clear
    if (!trailExists && planActive()) {
        // could be travel inside (valid). If plan next... keep. But if we unexpectedly captured/teleported, plan may be invalid; validate below.
    }

    // helper lambda to test basic legal move
    auto legalMove = [&](int d) -> bool {
        if (d == OPP[curDir]) return false;
        int nx = hx + DX[d], ny = hy + DY[d];
        if (!inb(nx, ny)) return false;
        if (trailG[ny * W + nx] == ME) return false;
        return true;
    };
    auto targetOf = [&](int d) -> int {
        return (hy + DY[d]) * W + (hx + DX[d]);
    };

    // 1. If currently cuttable this turn: try mutual kill
    if (trailExists && currentlyCuttable()) {
        int bestD = -1, bestVal = -1;
        for (int d = 0; d < 4; d++) {
            if (!legalMove(d)) continue;
            int t = targetOf(d);
            int tr = trailG[t];
            int val = 0;
            if (tr >= 0 && tr != ME) {
                val = 10 + opponentTrailCount(tr);
            } else {
                // head-on same target possibility
                int arr[4], cnt;
                for (int j = 0; j < N; j++) if (j != ME) {
                    oppPossibleTargets(j, arr, cnt);
                    for (int i = 0; i < cnt; i++) if (arr[i] == t) val = max(val, 1);
                }
            }
            if (val > bestVal) { bestVal = val; bestD = d; }
        }
        clearPlan();
        if (bestD >= 0) return bestD;
        return waitingMove();
    }

    // 2. Attack opportunities: legal move onto opponent trail cell, safe kill
    int bestKillD = -1;
    double bestKillVal = 0;
    for (int d = 0; d < 4; d++) {
        if (!legalMove(d)) continue;
        int t = targetOf(d);
        int tr = trailG[t];
        if (tr >= 0 && tr != ME) {
            bool safe = survivesAttack(t);
            int tcnt = opponentTrailCount(tr);
            int farBonus = abs(P[tr].x - SPAWNX[tr]) + abs(P[tr].y - SPAWNY[tr]);
            double val = 2.0 + tcnt + 0.35 * farBonus;
            if (ownerG[t] == ME) val += 2.0; // stays inside, free
            if (!safe) val *= 0.35;
            if (val > bestKillVal) { bestKillVal = val; bestKillD = d; }
        }
    }
    bool plannedNextIsKill = false;
    if (planActive()) {
        int pd = planNext();
        if (legalMove(pd)) {
            int t = targetOf(pd);
            int tr = trailG[t];
            if (tr >= 0 && tr != ME) plannedNextIsKill = true;
        }
    }
    if (bestKillD >= 0 && !plannedNextIsKill) {
        // when inside, take good kills; when outside, only divert for valuable kills
        bool take = false;
        if (!trailExists) {
            if (bestKillVal >= 2.5 || planActive() == false) take = true;
        } else {
            if (bestKillVal >= HUNT_OUT) take = true;
        }
        if (take) {
            int d = bestKillD;
            clearPlan();
            return d;
        }
    }

    // 2.5 mid-travel opportunistic hunt (only while no trail)
    if (!trailExists && planActive() && !planHunt) {
        vector<int> huntPath; double huntVal = -1e9;
        if (findHunt(s, huntPath, huntVal) && huntVal >= HUNT_MID) {
#ifdef DBG
            fprintf(stderr, "T%d MIDHUNT len%d val%.1f\n", turn, (int)huntPath.size(), huntVal);
#endif
            clearPlan();
            planDirs = huntPath;
            planIdx = 0;
            planHunt = true;
        }
    }

    // 3. Ensure plan
    if (!planActive()) {
        clearPlan();
        if (!trailExists) {
            if (ownerG[hcell] == ME) {
                vector<int> huntPath;
                double huntVal = -1e9;
                bool doHunt = false;
                if (findHunt(s, huntPath, huntVal) && huntVal >= HUNT_T0) {
                    planDirs = huntPath;
                    planIdx = 0;
                    planHunt = true;
                    doHunt = true;
#ifdef DBG
                    fprintf(stderr, "T%d HUNT len%d val%.1f\n", turn, (int)huntPath.size(), huntVal);
#endif
                }
                if (!doHunt) {
                    bool ok = planInside(turn);
                    if (!ok) {
                        // fall back to a hunt even if modest, else wait
                        if (findHunt(s, huntPath, huntVal) && huntVal >= 0.5) {
                            planDirs = huntPath;
                            planIdx = 0;
                            planHunt = true;
                            doHunt = true;
                        } else return waitingMove();
                        (void)doHunt;
                    }
                }
            } else {
                // outside somehow no trail: find any safe
                return waitingMove();
            }
        } else {
            // outside with trail and no plan: abort home
            vector<int> hp;
            int hl;
            if (bfsHome(s, hp, hl)) {
                planDirs = hp;
                planIdx = 0;
            } else {
                return waitingMove();
            }
        }
    }

    // validate next plan dir
    auto validateNext = [&]() -> bool {
        if (!planActive()) return false;
        int d = planNext();
        return legalMove(d);
    };
    if (!validateNext()) {
        clearPlan();
        if (ownerG[hcell] == ME && !trailExists) {
            if (!planInside(turn)) return waitingMove();
        } else {
            vector<int> hp; int hl;
            if (bfsHome(s, hp, hl)) { planDirs = hp; planIdx = 0; }
            else return waitingMove();
        }
        if (!validateNext()) { clearPlan(); return waitingMove(); }
    }

    // 4. If outside with trail, check continue vs abort when safety tight
    if (trailExists && !planHunt) {
        vector<int> contSet; int contL = 0; int dummy = 0;
        bool contValid = simulatePlanTrail(planDirs, planIdx, contSet, contL, dummy);
        if (contValid) {
            int md = minOppDistToSet(contSet);
            int margin = md - contL;
            if (margin <= 1) {
                // evaluate abort
                vector<int> hp; int hl = 0;
                if (bfsHome(s, hp, hl) && hl > 0) {
                    // abort trail set = existing + hp except final
                    vector<int> abSet;
                    for (int k = 0; k < W * H; k++) if (trailG[k] == ME) abSet.push_back(k);
                    {
                        int x = hx, y = hy, d = curDir;
                        bool okp = true;
                        for (int i = 0; i < (int)hp.size() - 1; i++) {
                            int nd = hp[i];
                            if (nd == OPP[d]) { okp = false; break; }
                            int nx = x + DX[nd], ny = y + DY[nd];
                            if (!inb(nx, ny)) { okp = false; break; }
                            int nk = ny * W + nx;
                            if (trailG[nk] == ME) { okp = false; break; }
                            if (ownerG[nk] == ME) { okp = false; break; }
                            abSet.push_back(nk);
                            x = nx; y = ny; d = nd;
                        }
                        if (okp) {
                            GainRes gc = computeGain(contSet.data(), (int)contSet.size(), true);
                            int mdc[4] = {99999, 99999, 99999, 99999};
                            for (int j = 0; j < N; j++) if (j != ME) {
                                int mj = 1000000;
                                for (int k : contSet) {
                                    int dd = abs(P[j].x - k % W) + abs(P[j].y - k / W);
                                    if (dd < mj) mj = dd;
                                }
                                mdc[j] = mj;
                            }
                            double pc = pTotal(mdc, contL);
                            double vc = weightedOf(gc) * pc - (1.0 - pc) * contL * 1.6;

                            GainRes ga = computeGain(abSet.data(), (int)abSet.size(), true);
                            int mda[4] = {99999, 99999, 99999, 99999};
                            for (int j = 0; j < N; j++) if (j != ME) {
                                int mj = 1000000;
                                for (int k : abSet) {
                                    int dd = abs(P[j].x - k % W) + abs(P[j].y - k / W);
                                    if (dd < mj) mj = dd;
                                }
                                mda[j] = mj;
                            }
                            double pa = pTotal(mda, hl);
                            double va = weightedOf(ga) * pa - (1.0 - pa) * hl * 1.6;
                            if (va > vc * 1.05) {
#ifdef DBG
                                fprintf(stderr, "T%d ABORT md%d contL%d gc%d pc%.2f vc%.1f -> abort hl%d ga%d pa%.2f va%.1f\n",
                                        turn, md, contL, gc.gain, pc, vc, hl, ga.gain, pa, va);
#endif
                                planDirs = hp;
                                planIdx = 0;
                            }
                        }
                    }
                }
            }
        } else {
            // invalid continuation: abort
            vector<int> hp; int hl = 0;
            if (bfsHome(s, hp, hl)) { planDirs = hp; planIdx = 0; }
            else { clearPlan(); return waitingMove(); }
        }
        if (!validateNext()) { clearPlan(); return waitingMove(); }
    }

    int d = planNext();
    planIdx++;
    if (planIdx >= (int)planDirs.size()) clearPlan();
    return d;
}

int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string tok;
    if (!(cin >> tok)) return 0; // INIT
    cin >> W >> H >> MAXT >> N >> ME >> MOVE_MS >> INIT_MS;
#ifndef TS_DUEL
#define TS_DUEL 0.28
#endif
#ifndef TS_MELEE
#define TS_MELEE 0.45
#endif
    gBaseThreat = (N == 2) ? TS_DUEL : TS_MELEE;
    gThreatScale = gBaseThreat;
#ifndef LG_DUEL
#define LG_DUEL 0.90
#endif
#ifndef LG_MELEE
#define LG_MELEE 0.985
#endif
    gLongBase = (N == 2) ? LG_DUEL : LG_MELEE;
    for (int i = 0; i < N; i++) {
        int id, x, y;
        cin >> tok >> id >> x >> y;
        SPAWNX[id] = x; SPAWNY[id] = y;
    }
    for (int k = 0; k < MAXC; k++) protG[k] = -1;
    for (int i = 0; i < N; i++) {
        for (int dy = -1; dy <= 1; dy++)
            for (int dx = -1; dx <= 1; dx++) {
                int x = SPAWNX[i] + dx, y = SPAWNY[i] + dy;
                if (x >= 0 && x < W && y >= 0 && y < H) protG[y * W + x] = i;
            }
    }
    State s;
    prevDeaths = 0;
    while (true) {
        if (!readState(s)) break;
        turnNow = s.turn;
        int d = decide(s);
        cout << s.turn << ' ' << DC[d] << '\n' << flush;
    }
    return 0;
}
