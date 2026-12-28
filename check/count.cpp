// Counts the faces of L(G) for every connected graph G with at most seven vertices, by a method
// that is independent of graphs.py. A face is a choice, for every edge ij, of x_i - x_j = 1,
// x_i - x_j = -1 or |x_i - x_j| < 1 that is possible for some point. Such a system of
// differences is solvable if and only if it has no cycle of negative weight. The strict
// inequality < 1 is stored as <= M - 1 in units of 1/M, where M is larger than any cycle.
#include <algorithm>
#include <array>
#include <cstdio>
#include <set>
#include <vector>
using namespace std;
typedef array<unsigned, 8> G;   // neighbour sets as bit masks
const int M = 1000;
int n;
vector<pair<int, int>> E;

struct Dist { int d[7][7]; };
bool add(Dist &D, int i, int j, int w) {      // impose x_i - x_j <= w; D.d[a][b] bounds x_a - x_b
    if (D.d[j][i] + w < 0) return false;
    if (w >= D.d[i][j]) return true;
    Dist o = D;
    for (int a = 0; a < n; a++) for (int b = 0; b < n; b++) D.d[a][b] = min(o.d[a][b], o.d[a][i] + w + o.d[j][b]);
    return true;
}
long count(const Dist &D, size_t k) {
    if (k == E.size()) return 1;
    int i = E[k].first, j = E[k].second;
    long s = 0;
    Dist a = D; if (add(a, j, i, -M)) s += count(a, k + 1);
    Dist b = D; if (add(b, i, j, -M)) s += count(b, k + 1);
    Dist c = D; if (add(c, i, j, M - 1) && add(c, j, i, M - 1)) s += count(c, k + 1);
    return s;
}
long faces(const G &g) {
    E.clear();
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (g[i] >> j & 1) E.push_back({i, j});
    Dist D;
    for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) D.d[i][j] = i == j ? 0 : (g[i] >> j & 1) ? M : 1000000;
    for (int k = 0; k < n; k++) for (int i = 0; i < n; i++) for (int j = 0; j < n; j++)
        D.d[i][j] = min(D.d[i][j], D.d[i][k] + D.d[k][j]);
    return count(D, 0);
}

unsigned component(const G &g, unsigned set, int i) {
    unsigned c = 1u << i, old = 0;
    while (c != old) { old = c; for (int j = 0; j < n; j++) if (old >> j & 1) c |= g[j] & set; }
    return c;
}
// every component of the graph on Y has a common outside neighbourhood, inside one of the parts
bool uniform(const G &g, unsigned Y, vector<unsigned> parts) {
    for (int i = 0; i < n; i++) if (Y >> i & 1) {
        unsigned C = component(g, Y, i), S = g[i] & ~C;
        for (int j = 0; j < n; j++) if ((C >> j & 1) && (g[j] & ~C) != S) return false;
        bool in = false;
        for (unsigned p : parts) in |= (S & ~p) == 0;
        if (!in) return false;
    }
    return true;
}
bool thm1(const G &g) {                        // sum of 2^deg 3^(n-1-deg) at most 3^(n-1)
    long s = 0, t = 1;
    for (int i = 0; i + 1 < n; i++) t *= 3;
    for (int i = 0; i < n; i++) {
        long p = 1; int d = __builtin_popcount(g[i]);
        for (int k = 0; k < n - 1; k++) p *= k < d ? 2 : 3;
        s += p;
    }
    return s <= t;
}
bool thm2(const G &g, bool independent) {
    unsigned all = (1u << n) - 1;
    for (int o = 0; o < n; o++) {
        unsigned Y = all & ~g[o] & ~(1u << o);
        bool ok = true;
        if (independent) { for (int i = 0; i < n; i++) if ((Y >> i & 1) && (g[i] & Y)) ok = false; }
        else ok = uniform(g, Y, {all});
        if (ok) return true;
    }
    return false;
}
bool thm3(const G &g) {
    unsigned all = (1u << n) - 1;
    for (int o = 0; o < n; o++) for (int v = 0; v < n; v++) if (o != v) {
        unsigned rest = all & ~(1u << o) & ~(1u << v), A = g[o] & ~g[v] & rest, D = g[v] & ~g[o] & rest, B = g[o] & g[v];
        bool ok = true;
        for (int i = 0; i < n; i++) if ((A >> i & 1) && (g[i] & D)) ok = false;
        if (ok && uniform(g, rest & ~A & ~D & ~B, {A, B, D})) return true;
    }
    return false;
}

bool universal(const G &g) {
    for (int i = 0; i < n; i++) if (__builtin_popcount(g[i]) == n - 1) return true;
    return false;
}
// is there a cycle of even length? paths start at their smallest vertex
bool path(const G &g, int start, int at, unsigned used, int length) {
    for (int j = start; j < n; j++) if (g[at] >> j & 1) {
        if (j == start && length > 2 && length % 2 == 0) return true;
        if (!(used >> j & 1) && path(g, start, j, used | 1u << j, length + 1)) return true;
    }
    return false;
}
bool evencycle(const G &g) {
    for (int i = 0; i < n; i++) if (path(g, i, i, 1u << i, 1)) return true;
    return false;
}

vector<int> code(const G &g) {
    vector<int> p(n), best;
    for (int i = 0; i < n; i++) p[i] = i;
    auto deg = [&](int i) { return __builtin_popcount(g[i]); };
    sort(p.begin(), p.end(), [&](int a, int b) { return deg(a) != deg(b) ? deg(a) < deg(b) : a < b; });
    vector<int> cls(n);
    for (int i = 0; i < n; i++) cls[i] = deg(p[i]);
    vector<int> q = p; sort(q.begin(), q.end());
    do {                                       // all orders of the vertices with increasing degrees
        bool fits = true;
        for (int i = 0; i < n && fits; i++) fits = deg(q[i]) == cls[i];
        if (!fits) continue;
        vector<int> w;
        for (int i = 0; i < n; i++) { int r = 0; for (int j = 0; j < i; j++) r |= (g[q[i]] >> q[j] & 1) << j; w.push_back(r); }
        if (best.empty() || w < best) best = w;
    } while (next_permutation(q.begin(), q.end()));
    return best;
}

int main() {
    vector<G> list(1, G{});
    for (n = 2; n <= 7; n++) {
        set<vector<int>> seen;
        vector<G> next;
        for (const G &g : list) for (unsigned S = 1; S < (1u << (n - 1)); S++) {
            G h = g; h[n - 1] = S;
            for (int i = 0; i < n - 1; i++) if (S >> i & 1) h[i] |= 1u << (n - 1);
            if (seen.insert(code(h)).second) next.push_back(h);
        }
        list = next;
        long total = 0, least = 0, power = 1; int a = 0, i = 0, b = 0, c = 0, any = 0, known = 0, fresh = 0, only2 = 0, only3 = 0;
        for (int k = 1; k < n; k++) power *= 3;
        for (const G &g : list) {
            long f = faces(g);
            total += f; if (!least || f < least) least = f;
            if (f < power) { puts("BOUND VIOLATED"); return 1; }
            bool x = thm1(g), y = thm2(g, false), z = thm3(g);
            a += x; i += thm2(g, true); b += y; c += z; any += x || y || z;
            bool k = universal(g) || !evencycle(g);
            known += k; fresh += (x || y || z) && !k;
            only2 += y && !z; only3 += z && !y;
        }
        printf("n=%d graphs=%zu least=%ld sum=%ld thm1=%d independent=%d thm2=%d thm3=%d any=%d\n", n, list.size(), least, total, a, i, b, c, any);
        if (n == 7) printf("  n=7: a vertex adjacent to all others or no even cycle: %d. Among the other graphs %d satisfy one of the criteria.\n"
                           "  Theorem 2 but not 3: %d, Theorem 3 but not 2: %d\n", known, fresh, only2, only3);
    }
}
