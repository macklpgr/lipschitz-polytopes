"""Exact tests on every connected graph with at most six vertices. Needs Python 3.8, nothing else.

Faces are recorded by arcs: for a point x the arc i -> j is present if ij is an edge and
x_i - x_j equals the length of ij. The faces of the polytope L(G) are found without using
any statement of the paper, as the intersections of the arc sets of its vertices.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import random

ONE = 8  # all coordinates are multiplied by eight, so that they are integers


# ---------- graphs ----------
def neighbours(n, edges):
    N = [set() for _ in range(n)]
    for i, j in edges:
        N[i].add(j)
        N[j].add(i)
    return N


def components(verts, N):
    left, out = set(verts), []
    while left:
        todo, C = [left.pop()], set()
        while todo:
            i = todo.pop()
            C.add(i)
            new = N[i] & left
            left -= new
            todo.extend(new)
        out.append(C)
    return out


def canonical(n, edges):
    N = neighbours(n, edges)
    key = [(len(N[i]), sorted(len(N[j]) for j in N[i])) for i in range(n)]
    classes = [[i for i in range(n) if key[i] == k] for k in sorted({(a, tuple(b)) for a, b in key})
               for k in [(k[0], list(k[1]))]]
    best = None
    for parts in product(*(permutations(c) for c in classes)):
        pos = {v: p for p, v in enumerate(v for part in parts for v in part)}
        word = tuple(sorted(tuple(sorted((pos[i], pos[j]))) for i, j in edges))
        if best is None or word < best:
            best = word
    return best


def connected_graphs(n):
    """All connected graphs on n vertices up to isomorphism. Every one of them has a vertex
    whose removal leaves a connected graph."""
    if n == 1:
        return [()]
    found = set()
    for E in connected_graphs(n - 1):
        for k in range(1, n):
            for S in combinations(range(n - 1), k):
                found.add(canonical(n, E + tuple((i, n - 1) for i in S)))
    return sorted(found)


# ---------- true faces ----------
def record(x, edges, length):
    """Arc set of a point, or None if the point violates an edge."""
    m = 0
    for k, (i, j) in enumerate(edges):
        d = x[i] - x[j]
        if abs(d) > length[k]:
            return None
        if d == length[k]:
            m |= 1 << 2 * k
        elif d == -length[k]:
            m |= 2 << 2 * k
    return m


def rank(n, edges, m):
    """Number of vertices minus number of components of the graph of the arcs."""
    up = list(range(n))
    def find(i):
        while up[i] != i:
            i = up[i]
        return i
    r = 0
    for k, (i, j) in enumerate(edges):
        if m >> 2 * k & 3:
            a, b = find(i), find(j)
            if a != b:
                up[a] = b
                r += 1
    return r


def polytope(n, edges, length=None):
    """Vertices (integral points at which the arcs connect all vertices) and faces of L(G)."""
    length = length or [1] * len(edges)
    N = neighbours(n, edges)
    order, parent, seen = [0], {}, {0}
    for i in order:
        for j in sorted(N[i] - seen):
            seen.add(j)
            parent[j] = i
            order.append(j)
    assert len(order) == n
    size = {frozenset(e): l for e, l in zip(edges, length)}
    points = [{0: 0}]
    for j in order[1:]:
        l = size[frozenset((parent[j], j))]
        new = []
        for x in points:
            for y in range(x[parent[j]] - l, x[parent[j]] + l + 1):
                if all(abs(y - x[i]) <= size[frozenset((i, j))] for i in N[j] if i in x):
                    new.append({**x, j: y})
        points = new
    verts = {}
    for x in points:
        m = record(x, edges, length)
        if rank(n, edges, m) == n - 1:
            verts[m] = x
    faces = set()
    for m in verts:
        faces |= {m & f for f in faces}
        faces.add(m)
    return verts, faces


def euler(n, edges, faces):
    return sum((-1) ** (n - 1 - rank(n, edges, m)) for m in faces)


# ---------- hypotheses, written as in the paper ----------
def dense(n, N):
    return sum(Q(2, 3) ** len(N[i]) for i in range(n)) <= 1


def independent_rest(n, N, o):
    rest = set(range(n)) - N[o] - {o}
    return all(not (N[i] & rest) for i in rest)


def one_root(n, N, o):
    rest = set(range(n)) - N[o] - {o}
    return all(len({frozenset(N[i] - C) for i in C}) == 1 for C in components(rest, N))


def two_roots(n, N, o, v):
    others = set(range(n)) - {o, v}
    A = {i for i in others if o in N[i] and v not in N[i]}
    D = {i for i in others if v in N[i] and o not in N[i]}
    B = {i for i in others if v in N[i] and o in N[i]}
    Y = others - A - B - D
    if any(N[i] & D for i in A):
        return None
    side = {'A': [], 'B': [], 'D': []}
    for C in components(Y, N):
        outside = {frozenset(N[i] - C) for i in C}
        if len(outside) > 1:
            return None
        S = next(iter(outside))
        home = [k for k, T in (('A', A), ('B', B), ('D', D)) if S <= T]
        if not home:
            return None
        side[home[0]].append(C)
    return A, B, D, side


# ---------- the constructions ----------
def interval_values(C, N, mark, a, b):
    """Values on a component C of Z whose common interval is [a,b]."""
    if a == b or b - a <= ONE:
        return {z: b if mark[z] == 1 else a if mark[z] == -1 else (a + b) // 2 for z in C}
    x = {z: b for z in C if mark[z] == 1}
    top = set(x)
    late = []
    for z in C - top:
        if N[z] & top:
            x[z] = b - ONE if mark[z] == -1 else b - ONE // 2
        elif mark[z] == 0:
            x[z] = (a + b) // 2
        else:
            late.append(z)
    early = dict(x)
    for z in late:
        x[z] = max([a] + [early[j] - ONE for j in N[z] if j in early])
    return x


def lemma(X, comps, N, label, mark, W):
    """The construction of the lemma on components with a common interval.
    X: neighbours of the root. comps: components of Z. W: prescribed values in [0,1]."""
    block = {i: i for i in X}
    less = []
    for C in comps:
        B = N[min(C)] - C
        assert B and B <= X
        sign = 1 if any(mark[z] == 1 for z in C) else -1 if any(mark[z] == -1 for z in C) else 0
        if sign:
            m = min(sign * label[i] for i in B)
            tied = {i for i in B if sign * label[i] == m}
            old = {block[i] for i in tied}
            new = min(old)
            for i in X:
                if block[i] in old:
                    block[i] = new
            t = min(tied)
            less += [(t, i) if sign == 1 else (i, t) for i in B - tied]
    order = {(block[i], block[j]) for i, j in less}
    order |= {(a, d) for a, b in order for c, d in order if b == c}
    assert all(label[a] < label[b] for a, b in order)
    low, high = {a for a, _ in order}, {b for _, b in order}
    blocks = set(block.values())
    y = {}
    for b in blocks:
        if b in low and b in high:
            y[b] = ONE // 2
        elif b in high:
            y[b] = ONE if label[b] == 0 else 3 * ONE // 4
        elif b not in low and label[b] == 1:
            y[b] = ONE
    caps = {b for b in y if y[b] == ONE}
    for a, b in order:
        if b in caps and a not in high:
            assert label[a] == -1
            y[a] = 0
    def around(b):
        inside = {i for i in X if block[i] == b}
        out = set().union(*(N[i] for i in inside)) - inside
        return [y.get(block[j]) for j in out if j in X] + [W[j] for j in out if j in W]
    rest = [b for b in blocks if b not in y]
    near = [b for b in rest if ONE in around(b)]
    for b in near:
        y[b] = 0 if label[b] == -1 else ONE // 4
    new = {}
    for b in rest:
        if b not in near:
            p = max([0] + [v for v in around(b) if v is not None])
            new[b] = p - ONE if label[b] == -1 else 0
    y.update(new)
    x = {i: y[block[i]] for i in X}
    for C in comps:
        B = N[min(C)] - C
        x.update(interval_values(C, N, mark, max(x[i] for i in B) - ONE, min(x[i] for i in B) + ONE))
    return x


def words(keys):
    keys = sorted(keys)
    for w in product((-1, 0, 1), repeat=len(keys)):
        yield dict(zip(keys, w))


def points_one_root(n, N, o):
    comps = components(set(range(n)) - N[o] - {o}, N)
    for w in words(set(range(n)) - {o}):
        yield {o: 0, **lemma(N[o], comps, N, w, w, {})}


def points_two_roots(n, N, o, v, data):
    A, B, D, side = data
    # section t = 0
    M = [set(s) for s in N]
    for i in range(n):
        if v in M[i]:
            M[i] = (M[i] - {v}) | {o}
    allc = side['A'] + side['B'] + side['D']
    for w in words(set(range(n)) - {o, v}):
        yield 0, {o: 0, v: 0, **lemma(A | B | D, allc, M, w, w, {})}
    # t > 0, and the negatives
    joined = v in N[o]
    YA, YB, YD = (set().union(*side[k]) if side[k] else set() for k in 'ABD')
    for w in words(B):
        t, xb = ONE, {b: ONE // 2 * (w[b] + 1) for b in B}
        if not joined and all(w[b] == 0 for b in B):
            assert B
            t, xb = 2 * ONE, {b: ONE for b in B}
        refl = {b: t - xb[b] for b in B}
        first = [lemma(A, side['A'], N, u, u, xb) for u in words(A | YA)]
        second = [{i: t - y for i, y in lemma(D, side['D'], N, u, u, refl).items()} for u in words(D | YD)]
        third = []
        for u in words(YB):
            z = {}
            for C in side['B']:
                S = N[min(C)] - C
                a, b = max(xb[i] for i in S) - ONE, min(xb[i] for i in S) + ONE
                assert b - a >= ONE
                z.update(interval_values(C, N, u, a, b))
            third.append(z)
        for p, q, z in product(first, second, third):
            x = {o: 0, v: t, **xb, **p, **q, **z}
            yield 1, x
            yield -1, {i: -y for i, y in x.items()}


def try_points(pts, n, edges, faces=None):
    """Number of different arc sets. Raises if a point violates an edge or an arc set repeats."""
    seen = set()
    big = [ONE] * len(edges)
    for x in pts:
        assert len(x) == n
        m = record(x, edges, big)
        if m is None:
            raise ValueError('edge violated')
        if m in seen:
            raise ValueError('arcs repeat')
        assert faces is None or m in faces
        seen.add(m)
    return len(seen)


# ---------- signed circuits ----------
def cycles(n, N):
    """Every cycle once, as a closed list of vertices."""
    out = []
    def go(path):
        for j in N[path[-1]]:
            if j == path[0] and len(path) > 2 and path[1] < path[-1]:
                out.append(tuple(path))
            elif j > path[0] and j not in path:
                go(path + [j])
    for i in range(n):
        go([i])
    return out


def rank_q(rows):
    rows, r = [[Q(a) for a in row] for row in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            if rows[i][c]:
                f = rows[i][c] / rows[r][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def rank_2(rows):
    base = []
    for row in rows:
        v = sum((a % 2) << i for i, a in enumerate(row))
        for b in base:
            v = min(v, v ^ b)
        if v:
            base.append(v)
    return len(base)


def signed(n, edges, length, verts):
    """The matrices D and D U^T / 2 for the columns e_i - e_j, ij in E, i < j, root 0."""
    index = {e: k for k, e in enumerate(edges)}
    cyc = cycles(n, neighbours(n, edges))
    D, H, alternating = {}, {}, True
    for m in verts:
        for c in cyc:
            row = [0] * len(edges)
            for i, j in zip(c, c[1:] + c[:1]):
                k, along = (index[i, j], 1) if i < j else (index[j, i], -1)
                tight = m >> 2 * k & 3
                if not tight:
                    break
                row[k] = along * (1 if tight == 1 else -1)
            else:
                assert sum(a * l for a, l in zip(row, length)) == 0
                total = [0] * n
                for a, (i, j) in zip(row, edges):
                    total[i] += a
                    total[j] -= a
                assert all(a % 2 == 0 for a in total)
                D[tuple(row)] = [a // 2 for a in total[1:]]
                # row[ij] is 1 if the arc on ij points along the cycle, and -1 if it points back
                arcs = [row[index[min(i, j), max(i, j)]] for i, j in zip(c, c[1:] + c[:1])]
                if any(p == q for p, q in zip(arcs, arcs[1:] + arcs[:1])):
                    alternating = False
    rows = [list(r) for r in D]
    joint = [list(r) + D[r] for r in D]
    r2 = rank_2(rows)
    return rank_q(rows) - r2, rank_2(joint) - r2, alternating


def weighted_inequality(n, edges, faces, e):
    """Inequality of the splitting theorem with b = d - e at several s, and the bound at s = 1."""
    d = n - 1
    rk = {m: rank(n, edges, m) for m in faces}
    level = {}
    for m, r in rk.items():
        level.setdefault(r, []).append(m)
    kind = Counter()
    for m, r in rk.items():
        facets = sum(1 for f in level.get(r - 1, ()) if f & m == f)
        assert facets >= r
        kind[r, facets] += 1
    for s in (Q(1, 5), Q(1), Q(3), Q(50), Q(10 ** 6)):
        left = sum(c * s ** r * (s / (1 + s)) ** (m - r) for (r, m), c in kind.items())
        assert left >= (1 + s) ** e * (1 + 2 * s) ** (d - e), (edges, s)
    bound = Q(2, 3) ** e * 3 ** d + sum(c * (1 - Q(1, 2) ** (m - r)) for (r, m), c in kind.items())
    assert len(faces) >= bound
    return kind, bound


# ---------- the tests ----------
def small(n):
    """One line per n; count.cpp prints the same line by a different method."""
    tally = Counter()
    total = low = 0
    for edges in connected_graphs(n):
        N = neighbours(n, edges)
        ones = [1] * len(edges)
        verts, faces = polytope(n, edges)
        assert euler(n, edges, faces) == 1
        count = len(faces)
        assert count >= 3 ** (n - 1)
        total += count
        low = min(low or count, count)
        # Theorem 1: the points s_i / 2 of all good words, whether or not the sum is at most one
        good = [s for s in words(range(n)) if all(s[i] == 0 or any(s[j] == -s[i] for j in N[i]) for i in s)]
        got = try_points(({i: ONE // 2 * a for i, a in s.items()} for s in good), n, edges, faces)
        assert got == len(good) >= 3 ** n * (1 - Q(2, 3) * sum(Q(2, 3) ** len(N[i]) for i in range(n)))
        t1 = dense(n, N)
        assert not t1 or got >= 3 ** (n - 1)
        # Theorem 2, every root
        t2 = ti = False
        for o in range(n):
            ok = one_root(n, N, o)
            assert ok or not independent_rest(n, N, o)
            ti |= independent_rest(n, N, o)
            t2 |= ok
            if ok:
                assert try_points(points_one_root(n, N, o), n, edges, faces) == 3 ** (n - 1)
                tally['roots'] += 1
        # Theorem 3, every pair
        t3 = False
        for o, v in permutations(range(n), 2):
            data = two_roots(n, N, o, v)
            if data:
                pts = list(points_two_roots(n, N, o, v, data))
                assert Counter(k for k, _ in pts) == {k: 3 ** (n - 2) for k in (-1, 0, 1)}
                assert all((x[v] > 0) - (x[v] < 0) == k for k, x in pts)
                assert try_points((x for _, x in pts), n, edges, faces) == 3 ** (n - 1)
                t3 = True
                tally['pairs'] += 1
        # signed circuits
        delta, e, alt = signed(n, edges, ones, verts)
        assert 0 <= e <= delta
        assert e == 0 or not alt
        weighted_inequality(n, edges, faces, e)
        if e == 0 or alt:
            assert (count == 3 ** (n - 1)) == (len(edges) == n - 1)
        tally['graphs'] += 1
        if not (t1 or t2 or t3 or e == 0):
            print('  not covered by any criterion:', ' '.join(f'{i}{j}' for i, j in edges), f'({count} faces, e={e})')
        for name, value in (('1', t1), ('2i', ti), ('2', t2), ('3', t3), ('c', e == 0), ('alt', alt),
                            ('any', t1 or t2 or t3), ('all', t1 or t2 or t3 or e == 0)):
            tally[name] += value
    t = tally
    print(f"n={n} graphs={t['graphs']} least={low} sum={total} thm1={t['1']} "
          f"independent={t['2i']} thm2={t['2']} thm3={t['3']} any={t['any']}")
    return (f"  n={n}: constructions run for {t['roots']} roots and {t['pairs']} ordered pairs; "
            f"e=0 for {t['c']} graphs, all tight cycles alternate for {t['alt']}, some criterion for {t['all']}")


def controls():
    """The hypotheses are needed by the constructions: without them the recipe breaks."""
    bad = kept = 0
    for n in range(3, 7):
        for edges in connected_graphs(n):
            N = neighbours(n, edges)
            for o in range(n):
                if one_root(n, N, o):
                    continue
                # pretend that every vertex outside N[o] with a neighbour in N(o) forms its own component
                Y = set(range(n)) - N[o] - {o}
                if any(not N[u] & N[o] for u in Y):
                    continue
                M = [set(s) for s in N]
                for u in Y:
                    M[u] = N[u] & N[o]
                comps = [{u} for u in Y]
                try:
                    try_points(({o: 0, **lemma(N[o], comps, M, w, w, {})} for w in words(set(range(n)) - {o})), n, edges)
                    kept += 1
                except ValueError:
                    bad += 1
    print(f"control: ignoring edges outside N[o] breaks the construction for {bad} of {bad + kept} roots")
    bad = kept = 0
    for n in range(4, 7):
        for edges in connected_graphs(n):
            N = neighbours(n, edges)
            for o, v in combinations(range(n), 2):
                A, D = N[o] - N[v] - {v}, N[v] - N[o] - {o}
                cut = [e for e in edges if not (e[0] in A and e[1] in D or e[0] in D and e[1] in A)]
                if len(cut) == len(edges):
                    continue
                M = neighbours(n, cut)
                data = two_roots(n, M, o, v) if len(components(range(n), M)) == 1 else None
                if data:
                    try:
                        try_points((x for _, x in points_two_roots(n, M, o, v, data)), n, edges)
                        kept += 1
                    except ValueError:
                        bad += 1
    print(f"control: ignoring edges between A and D breaks the construction for {bad} of {bad + kept} pairs")


def larger(rng):
    """Random graphs with seven or eight vertices that satisfy the hypotheses."""
    done = Counter()
    while done['one'] < 150 or done['two'] < 150:
        n = rng.choice((7, 7, 7, 8))
        two = rng.random() < .5
        roots = 2 if two else 1
        rest = list(range(roots, n))
        y = rng.randint(1, len(rest) - 1)
        Y, X = rest[:y], rest[y:]
        E = set()
        p = rng.random()
        kinds = {}
        if two:
            kinds = {i: rng.choice('ABD') for i in X}
            for i in X:
                if kinds[i] != 'D':
                    E.add((0, i))
                if kinds[i] != 'A':
                    E.add((1, i))
            if rng.random() < .5:
                E.add((0, 1))
        else:
            E |= {(0, i) for i in X}
        for i, j in combinations(X, 2):
            if rng.random() < p and (not two or {kinds[i], kinds[j]} != {'A', 'D'}):
                E.add((i, j))
        for i, j in combinations(Y, 2):
            if rng.random() < .5:
                E.add((i, j))
        for C in components(Y, neighbours(n, E)):
            pool = X
            if two:
                k = rng.choice(sorted(set(kinds.values())))
                pool = [i for i in X if kinds[i] == k]
            for i in rng.sample(pool, rng.randint(1, len(pool))):
                E |= {tuple(sorted((i, z))) for z in C}
        E = tuple(sorted(E))
        N = neighbours(n, E)
        if len(components(range(n), N)) > 1:
            continue
        if two:
            data = two_roots(n, N, 0, 1)
            assert data
            assert try_points((x for _, x in points_two_roots(n, N, 0, 1, data)), n, E) == 3 ** (n - 1)
            done['two'] += 1
        else:
            assert one_root(n, N, 0)
            assert try_points(points_one_root(n, N, 0), n, E) == 3 ** (n - 1)
            done['one'] += 1
    print(f"random graphs with 7 or 8 vertices: {done['one']} for Theorem 2, {done['two']} for Theorem 3")


def matched_words(columns, rows):
    """Words s such that every nonzero s_i has a row in rows[i] whose entries all agree with s."""
    for s in words(range(columns)):
        if all(s[i] == 0 or any(len({s[h] * a for h, a in r}) == 1 and s[i] for r in rows[i]) for i in s):
            yield s


def lengths(rng):
    """Edge lengths: the weighted form of Theorem 1, signed circuits, alternating cycles."""
    c = Counter()
    for n in (3, 4, 5, 6):
        for edges in connected_graphs(n):
            N = neighbours(n, edges)
            for _ in range(6 if n < 6 else 1):
                top = rng.choice((2, 3, 5)) if n < 6 else 2
                length = [rng.randint(1, top) for _ in edges]
                size = {frozenset(e): l for e, l in zip(edges, length)}
                l = lambda i, j: size[frozenset((i, j))]
                verts, faces = polytope(n, edges, length)
                assert euler(n, edges, faces) == 1 and len(faces) >= 3 ** (n - 1)
                a = [min(l(i, j) for j in N[i]) for i in range(n)]
                K = [[j for j in N[i] if 2 * l(i, j) < 2 * a[i] + a[j]] for i in range(n)]
                good = sum(all(s[i] == 0 or any(s[j] == -s[i] for j in K[i]) for i in s) for s in words(range(n)))
                assert len(faces) >= good >= 3 ** n * (1 - Q(2, 3) * sum(Q(2, 3) ** len(k) for k in K))
                c['lengths'] += 1
                # is every inequality irredundant?
                dist = [[0 if i == j else l(i, j) if j in N[i] else 10 ** 6 for j in range(n)] for i in range(n)]
                need = True
                for i, j in edges:
                    d = [r[:] for r in dist]
                    d[i][j] = d[j][i] = 10 ** 6
                    for k in range(n):
                        for p in range(n):
                            for q in range(n):
                                d[p][q] = min(d[p][q], d[p][k] + d[k][q])
                    need &= l(i, j) < d[i][j]
                if need:
                    delta, e, alt = signed(n, edges, length, verts)
                    assert 0 <= e <= delta and (e == 0 or not alt)
                    weighted_inequality(n, edges, faces, e)
                    if e == 0:
                        assert (len(faces) == 3 ** (n - 1)) == (len(edges) == n - 1)
                    c['irredundant'] += 1
                    c['e=0'] += e == 0
                    c['alternating'] += alt
                    c['e<delta'] += e < delta
    print(f"edge lengths: {c['lengths']} cases, {c['irredundant']} without redundant edges, "
          f"e=0 in {c['e=0']}, alternating {c['alternating']}, e<delta in {c['e<delta']}")


def matrices(rng):
    """Rows with three nonzero entries."""
    done, best = 0, 0
    while done < 40:
        n, m = rng.choice(((4, 4), (5, 8), (5, 10), (6, 8), (6, 9)))
        supports = sorted(rng.sample(list(combinations(range(n), 3)), m))
        A = [[rng.choice((-1, 1)) * rng.choice((1, 1, 1, 2)) if h in S else 0 for h in range(n)] for S in supports]
        d = rank_q(A)
        if d > 5 or any(not any(r[i] for r in A) for i in range(n)):
            continue
        cols = []
        for i in range(n):
            if rank_q([[r[h] for h in cols + [i]] for r in A]) > len(cols):
                cols.append(i)
        R = [[Q(r[h]) for h in cols] for r in A]
        a = [min(Q(1, 2 * abs(r[i])) for r in A if r[i]) for i in range(n)]
        sel, every = [], []
        for i in range(n):
            used, mine, fit = {i}, [], []
            for r in A:
                if r[i]:
                    b = {h: a[h] * abs(r[h]) for h in range(n) if r[h]}
                    if b[i] + Q(2, 3) * sum(b[h] for h in b if h != i) > 1:
                        fit.append([(h, 1 if r[h] > 0 else -1) for h in b])
                        if not (set(b) - {i}) & used:
                            used |= set(b)
                            mine.append(fit[-1])
            sel.append(mine)
            every.append(fit)
        verts = set()
        for S in combinations(range(m), d):
            if rank_q([R[k] for k in S]) < d:
                continue
            for sg in product((1, -1), repeat=d - 1):
                M = [R[k] + [Q(e)] for k, e in zip(S, (1,) + sg)]
                for c in range(d):
                    p = next(i for i in range(c, d) if M[i][c])
                    M[c], M[p] = M[p], M[c]
                    M[c] = [v / M[c][c] for v in M[c]]
                    for i in range(d):
                        if i != c and M[i][c]:
                            M[i] = [u - M[i][c] * v for u, v in zip(M[i], M[c])]
                y = [sum(r[c] * M[c][d] for c in range(d)) for r in R]
                if all(abs(v) <= 1 for v in y):
                    for sign in (1, -1):
                        verts.add(sum((1 if v * sign == 1 else 2 if v * sign == -1 else 0) << 2 * k for k, v in enumerate(y)))
        faces = set()
        for v in verts:
            faces |= {v & f for f in faces}
            faces.add(v)
        good, more = (sum(1 for _ in matched_words(n, w)) for w in (sel, every))
        assert len(faces) >= more >= good >= 3 ** n * (1 - Q(2, 3) * sum(Q(8, 9) ** len(k) for k in sel))
        best = max(best, more)
        done += 1
    print(f"matrices with three nonzero entries per row: {done} cases, up to {best} words with a matching row at every nonzero position")


def nine():
    """The complement of the nine-cycle: Theorem 1 applies, Theorems 2 and 3 do not."""
    n = 9
    edges = tuple((i, j) for i, j in combinations(range(n), 2) if (j - i) % n not in (1, n - 1))
    N = neighbours(n, edges)
    assert dense(n, N) and not any(one_root(n, N, o) for o in range(n))
    assert not any(two_roots(n, N, o, v) for o, v in permutations(range(n), 2))
    good = [s for s in words(range(n)) if all(s[i] == 0 or any(s[j] == -s[i] for j in N[i]) for i in s)]
    verts, faces = polytope(n, edges)
    assert euler(n, edges, faces) == 1
    assert try_points(({i: ONE // 2 * a for i, a in s.items()} for s in good), n, edges, faces) == len(good) >= 3 ** 8
    print(f"complement of the nine-cycle: {len(verts)} vertices, {len(faces)} faces, {len(good)} good words, 3^8 = {3 ** 8}")


def square():
    edges = ((0, 1), (0, 3), (1, 2), (2, 3))
    verts, faces = polytope(4, edges)
    delta, e, alt = signed(4, edges, [1] * 4, verts)
    kind, bound = weighted_inequality(4, edges, faces, e)
    print(f"four-cycle: {len(faces)} faces, delta={delta}, e={e}, bound {bound}, polar has {sum(c for (r, _), c in kind.items() if r == 3)} facets")


if __name__ == '__main__':
    notes = [small(n) for n in range(2, 7)]
    print('\n'.join(notes))
    controls()
    square()
    rng = random.Random(20261228)
    lengths(rng)
    matrices(rng)
    larger(rng)
    nine()
