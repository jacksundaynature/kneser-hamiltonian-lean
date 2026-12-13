# Model of the [MMN] proof of Theorem "connect" (Merino-Muetze-Namrata, arXiv:2212.03918, Sec. 5)
# for n >= 2k+3: cycle factor f, gliders (Sec. 3), tracking of the slowest glider (Lemma flip-vertex),
# the nine rules alpha_1..alpha_9, the auxiliary graph, Lemma join.  Usage: python3 mmn_model.py [nmax]
# Positions are 0..n-1 (the paper uses 1..n).  A vertex is a tuple of 0/1.
import itertools, sys
from collections import defaultdict

def match(x):
    """cyclic parenthesis matching: dict position -> mate (both directions)."""
    n = len(x); alive = list(range(n)); mate = {}
    changed = True
    while changed:
        changed = False
        m = len(alive)
        for a in range(m):
            i, j = alive[a], alive[(a + 1) % m]
            if m > 1 and x[i] == 1 and x[j] == 0:
                mate[i] = j; mate[j] = i
                alive = [q for q in alive if q not in (i, j)]
                changed = True; break
    return mate

def sym(x, mate=None):
    if mate is None: mate = match(x)
    return ''.join('1' if b else ('0' if i in mate else '-') for i, b in enumerate(x))

def f(x):
    mate = match(x)
    return tuple(1 - b if i in mate else b for i, b in enumerate(x))

def heights(x):
    """height of the hill of every matched pair (keyed by the 1-position)."""
    n = len(x); mate = match(x); res = {}
    for i in range(n):
        if x[i] == 1:
            j = mate[i]; L = (j - i) % n + 1; h = 0; best = 0
            for t in range(L):
                h += 1 if x[(i + t) % n] else -1; best = max(best, h)
            res[i] = best
    return res

def Wset(x):
    """W(x) as the conjugate of the height counts p_s = #pairs of height s (BLUEPRINT 6.1)."""
    hs = list(heights(x).values())
    if not hs: return ()
    H = max(hs); p = [sum(1 for h in hs if h == s) for s in range(1, H + 1)]
    lam = [sum(1 for ps in p if ps >= j) for j in range(1, max(p) + 1)]
    return tuple(sorted(lam))  # ascending: v1 <= v2 <= ...

# ---------------- gliders (Sec. 3) on the unrolled string ----------------
def unrolled(x, lo, hi):
    """symbols of xhat on [lo, hi): 'U','D','F'"""
    s = sym(x); n = len(x)
    return {i: {'1': 'U', '0': 'D', '-': 'F'}[s[i % n]] for i in range(lo, hi)}

def gamma_dyck(steps, pos):
    """Gamma of a Dyck word given as list of (+1/-1) at absolute positions pos (lists)."""
    res = []; h = 0; start = 0
    for t in range(len(steps)):
        h += steps[t]
        if h == 0:
            res += gamma_hill(steps[start:t + 1], pos[start:t + 1]); start = t + 1
    return res

def gamma_hill(steps, pos):
    L = len(steps); hts = [0]
    for s in steps: hts.append(hts[-1] + s)
    H = max(hts); pk = hts.index(H)  # leftmost highest point (after pk steps)
    A = []; B = []
    # last up-crossings into level 1..H before pk
    for lev in range(1, H + 1):
        t = max(t for t in range(pk) if steps[t] == 1 and hts[t + 1] == lev)
        A.append(t)
    for lev in range(H, 0, -1):
        t = max(t for t in range(pk, L) if steps[t] == -1 and hts[t] == lev)
        B.append(t)
    res = [(tuple(pos[t] for t in A), tuple(pos[t] for t in B))]
    # bulges: between consecutive A's; dents: between consecutive B's
    for a1, a2 in zip(A, A[1:]):
        if a2 > a1 + 1: res += gamma_dyck(steps[a1 + 1:a2], pos[a1 + 1:a2])
    if pk > A[-1] + 1: raise Exception('bad decomposition')
    for b1, b2 in zip(B, B[1:]):
        if b2 > b1 + 1:
            res += gamma_dyck([-s for s in steps[b1 + 1:b2]], pos[b1 + 1:b2])
    if B[0] > pk: res += gamma_dyck([-s for s in steps[pk:B[0]]], pos[pk:B[0]])
    return res

def gliders(x):
    """all gliders of xhat whose base hill starts in [-n, 2n)."""
    n = len(x); u = unrolled(x, -2 * n, 4 * n); res = []
    i = -n
    while i < 2 * n:
        if u[i] == 'F' or (u[i - 1] != 'F'):
            i += 1; continue
        j = i
        while u[j] != 'F': j += 1
        seg = list(range(i, j))
        res += gamma_dyck([1 if u[t] == 'U' else -1 for t in seg], seg)
        i = j
    return res

def classes(x):
    n = len(x); seen = set(); out = []
    for A, B in gliders(x):
        key = (tuple(a % n for a in A), tuple(b % n for b in B))
        if key not in seen: seen.add(key); out.append((A, B))
    return out

def speed(g): return len(g[0])

def slow_rightmost(x):
    """rightmost gliders in trains of the minimum speed, with s0 in [0, n)."""
    n = len(x); G = gliders(x); a = min(speed(g) for g in G)
    slow = [g for g in G if speed(g) == a]
    starts = {g[0][0] for g in slow}
    return [g for g in slow if 0 <= g[0][0] < n and (g[1][-1] + 1) not in starts], a

def track_step(x, g):
    """gamma^{t} -> gamma^{t+1} for a slowest clean glider (paper: same range or shifted by v)."""
    a = speed(g); y = f(x); G = gliders(y)
    s0 = g[0][0]; cands = [h for h in G if speed(h) == a and h[0][0] in (s0, s0 + a)
                           and h[1][-1] == h[0][0] + 2 * a - 1]
    if len(cands) != 1: raise Exception('tracking ambiguous %s %s %s' % (sym(x), g, cands))
    return y, cands[0]

def is_open(x, g):
    n = len(x); return sym(x)[(g[1][-1] + 1) % n] == '-'

def chi(x, g, p):
    """first vertex on C(x) (t >= 0) where the tracked glider is open with a b-bit at p."""
    n = len(x); a = speed(g); b = 0 if a % 2 == 0 else 1
    cur, h = x, g
    for t in range(4 * n * n + 10):
        if is_open(cur, h):
            bits = h[1] if b == 0 else h[0]   # open => non-inverted: A = 1s, B = 0s
            if any(q % n == p for q in bits): return cur
        cur, h = track_step(cur, h)
    raise Exception('chi not found')

# ---------------- regular expressions of (alphai) ----------------
# token kinds: ('lit', xs, ys, und); ('pow', cx, cy, var, off, und); ('fix', ch, cnt);
# ('star', chars); ('dyck', var, nonempty); ('opt',)  = (* - | eps)
def match_rule(s, toks, ell):
    """all ways to match the full string s against toks; yield (bindings, caps, underlined positions)."""
    N = len(s)
    def isdyck(w):
        h = 0
        for c in w:
            if c not in '10': return False
            h += 1 if c == '1' else -1
            if h < 0: return False
        return h == 0
    def go(ti, pos, bind, caps, und):
        if ti == len(toks):
            if pos == N: yield dict(bind), list(caps), list(und)
            return
        t = toks[ti]; k = t[0]
        if k == 'lit':
            xs = t[1]
            if s[pos:pos + len(xs)] == xs:
                yield from go(ti + 1, pos + len(xs), bind, caps + [xs],
                              und + (list(range(pos, pos + len(xs))) if t[3] else []))
        elif k == 'pow':
            cx, var, off, u = t[1], t[3], t[4], t[5]
            rng = [bind[var]] if var in bind else range(0, N + 1)
            for v in rng:
                c = v + off
                if c < 0: continue
                if s[pos:pos + c] == cx * c and pos + c <= N:
                    nb = dict(bind); nb[var] = v
                    yield from go(ti + 1, pos + c, nb, caps + [cx * c],
                                  und + (list(range(pos, pos + c)) if u else []))
        elif k == 'fix':
            c = t[2](ell)
            if c >= 0 and s[pos:pos + c] == t[1] * c:
                yield from go(ti + 1, pos + c, bind, caps + [t[1] * c], und)
        elif k == 'star':
            e = pos
            while True:
                yield from go(ti + 1, e, bind, caps + [s[pos:e]], und)
                if e < N and s[e] in t[1]: e += 1
                else: break
        elif k == 'dyck':
            for e in range(pos + (2 if t[2] else 0), N + 1, 2):
                w = s[pos:e]
                if isdyck(w):
                    nb = dict(bind); nb[t[1]] = w
                    yield from go(ti + 1, e, nb, caps + [w], und)
        elif k == 'opt':  # (* -) | eps : either nothing, or anything ending with '-'
            if pos == N: yield from go(ti + 1, pos, bind, caps + [''], und)
            elif s[N - 1] == '-': yield from go(ti + 1, N, bind, caps + [s[pos:N]], und)
    yield from go(0, 0, {}, [], [])

def image(toks, caps, bind, which=0):
    out = []
    for t, c in zip(toks, caps):
        if t[0] == 'lit':
            ys = t[2] if isinstance(t[2], str) else t[2][which]
            out.append(ys)
        elif t[0] == 'pow': out.append(t[2] * len(c))
        else: out.append(c)
    return ''.join(out)

L = lambda xs, ys=None, u=False: ('lit', xs, xs if ys is None else ys, u)
P = lambda cx, var, off=0, u=False, cy=None: ('pow', cx, cx if cy is None else cy, var, off, u)
F = lambda ch, fn: ('fix', ch, fn)
STAR = ('star', '10-'); DSTAR = ('star', '-'); OPT = ('opt',)
Dy = lambda v, ne: ('dyck', v, ne)

RULES = {
 1: [Dy('u', True), L('-', '0', True), L('1', '-'), L('0', '-'), F('-', lambda l: l - 2), L('-', '1')],
 2: [L('1', '-'), P('1', 'a', -1), P('0', 'a', -1, True), L('0', '-', True),
     L('-', ('1', '-')), L('-', ('0', '1')), L('-', ('-', '0')), STAR],
 3: [L('1', '-'), P('1', 'a', -1), P('0', 'a', -1, True), L('0', '-', True), P('-', 'c'),
     L('-', '1'), Dy('w', True), L('-', '0'), STAR],
 4: [L('1', '-', True), P('1', 'a', -1, True), P('0', 'a', -1), L('0', '-'),
     L('-', ('1', '-')), L('-', ('0', '1')), L('-', ('-', '0')), P('-', 'c'), STAR],
 5: [Dy('u', False), L('1', '-', True), P('1', 'a', -1, True), P('0', 'a', -1), L('0', '-'),
     P('-', 'c'), L('-', '1'), Dy('w', True), L('-', '0'), OPT],
 6: [L('1', '-'), P('1', 'b', -1), P('0', 'b', -1), L('0', '-'), L('1', '1', True), L('0'),
     L('-', '1'), Dy('w', True), L('-', '0'), OPT],
 7: [L('1', '-', True), L('0', '-'), P('-', 'c'), L('-'), P('1', 'b'), P('0', 'b'), DSTAR,
     L('-', '1'), Dy('w2', True), L('-', '0'), STAR],
 8: [Dy('u', True), L('1', '1', True), L('0'), L('-', '0'), P('-', 'c'), L('1', '-'), P('1', 'b', -1),
     P('0', 'b', -1), L('0', '-'), DSTAR, L('-', '1')],
 9: [Dy('u', True), L('1', '-', True), L('0', '-'), P('-', 'c'), L('-', '1'), L('-', '0'), L('-'),
     L('1'), L('0'), DSTAR, L('-')],
}

STRICT7 = False
def cond(i, V, B):
    nu = len(V); v = lambda j: V[j - 1] if j <= nu else None
    a = B.get('a'); b = B.get('b'); c = B.get('c')
    v2lt3 = nu >= 3 and v(2) < v(3)
    if i == 1: return True
    if i == 2: return nu >= 2 and a == v(1) and a % 2 == 0
    if i == 3: return a == v(1) and a % 2 == 0 and c in (0, 1)
    if i == 4: return nu >= 2 and a == v(1) and a % 2 == 1 and (a >= 3 or c == ell_g - 3)
    if i == 5:
        if not (a == v(1) and a % 2 == 1 and (a == 1 or c in (0, 1))): return False
        bb = v(2) if v2lt3 else None
        if a == 1 and c == 0 and v2lt3 and B['u'] == '1' * bb + '0' * bb: return False
        if a == 1 and v2lt3 and B['w'] == '1' * bb + '0' * bb and not (c == 0 and B['w'] == '10'):
            return False
        return True
    if i == 6: return v2lt3 and b == v(2)
    if i == 7: return v2lt3 and b == v(2) and (b >= 2 or (not STRICT7 and c >= 1))
    if i == 8: return v2lt3 and b == v(2) and (b >= 2 or c == 1)
    if i == 9: return nu >= 3 and 1 < v(3)
    raise Exception

def to_bits(s): return tuple(1 if ch == '1' else 0 for ch in s)

def rule_images(x, p, i):
    """list of images (one or two variants) if x in X_i, else None."""
    n = len(x); s = sym(x); V = Wset(x); out = set()
    for r in range(n):
        rs = s[r:] + s[:r]
        for B, caps, und in match_rule(rs, RULES[i], ell_g):
            if not any((r + q) % n == p for q in und): continue
            if not cond(i, V, B): continue
            vs = []
            for which in ((0, 1) if i in (2, 4) else (0,)):
                ys = image(RULES[i], caps, B, which)
                y = to_bits(ys[n - r:] + ys[:n - r])
                # sanity: the row of y is its true matching
                yr = sym(y); assert yr[r:] + yr[:r] == ys, (i, s, ys, yr)
                vs.append(y)
            out.add(tuple(vs))
    if not out: return None
    assert len(out) == 1, (i, s, out)
    return list(out)[0]

def disjoint(a, b): return all(not (u and v) for u, v in zip(a, b))

def run(n, k, p):
    global ell_g
    ell = n - 2 * k; ell_g = ell
    verts = [tuple(1 if i in c else 0 for i in range(n)) for c in itertools.combinations(range(n), k)]
    cyc = {}; cycles = []
    for x in verts:
        if x in cyc: continue
        c = [x]; y = f(x)
        while y != x: c.append(y); y = f(y)
        for z in c: cyc[z] = len(cycles)
        cycles.append(c)
    W = {x: Wset(x) for x in verts}
    for c in cycles: assert len({W[z] for z in c}) == 1          # W invariant
    s_ = lambda i: tuple(([1] * k + [0] * k + [0] * ell)[(j - i) % n] for j in range(n))
    D = {cyc[s_(i)] for i in range(n)}
    assert all(W[s_(i)] == (k,) for i in range(n))
    assert {ci for ci, c in enumerate(cycles) if W[c[0]] == (k,)} == D
    # rule memberships
    dom = {}
    for x in verts:
        for i in range(1, 10):
            im = rule_images(x, p, i)
            if im is not None:
                assert x not in dom, ('two rules', sym(x), dom[x][0], i)
                dom[x] = (i, im)
    # every chi-vertex pattern  1^a 0^a - with p in the right half, nu>=2, a = v1 is in X_2..X_9
    for x in verts:
        V = W[x]
        if len(V) < 2: continue
        a = V[0]; s = sym(x)
        for st in range(n):
            if all(s[(st + j) % n] == '1' for j in range(a)) and \
               all(s[(st + a + j) % n] == '0' for j in range(a)) and s[(st + 2 * a) % n] == '-':
                half = range(a, 2 * a) if a % 2 == 0 else range(0, a)
                if any((st + j) % n == p for j in half):
                    assert x in dom and dom[x][0] >= 2, ('pattern not covered', sym(x))
    # every cycle with nu >= 2 contains chi(x, gamma) for its slowest rightmost gliders
    chis = 0
    for c in cycles:
        if len(W[c[0]]) < 2: continue
        x = c[0]; gs, a = slow_rightmost(x)
        for g in gs:
            z = chi(x, g, p); assert cyc[z] == cyc[x]
            assert z in dom and dom[z][0] >= 2, ('chi not in X', sym(z)); chis += 1
    # alpha_2 / alpha_4 choice via chi(y, gamma(y, q)) in X_4
    alpha = {}
    for x, (i, im) in dom.items():
        if i in (2, 4) and not (i == 4 and W[x][0] == 1 and False):
            y = im[0]; d = [q for q in range(n) if x[q] == 1 and y[q] == 0]
            q = [q for q in range(n) if y[q] == 1 and x[q] == 0]
            q1 = [t for t in q if y[(t + 1) % n] == 0 and (t + 1) % n in q or True]
            # the new pair "10" of y: the 1-bit is the one whose right neighbour is a new 0 in y
            new1 = [t for t in range(n) if y[t] == 1 and x[t] == 0]
            assert len(new1) == 1; qq = new1[0]
            G = gliders(y); gq = [g for g in G if qq in g[0] or qq in g[1]]
            assert len(gq) == 1; g = gq[0]
            gs, a = slow_rightmost(y)
            gsm = [h for h in gs if (h[0][0] - g[0][0]) % n == 0]
            assert gsm, ('gamma(y,q) not slow-rightmost', sym(x), sym(y))
            z = chi(y, gsm[0], p)
            alpha[x] = (i, im[1] if (z in dom and dom[z][0] == 4) else im[0], im)
        else:
            alpha[x] = (i, im[0], im)
    # connector validity and disjointness (all variant combinations)
    used = {}
    for x, (i, y, ims) in alpha.items():
        for yy in ims:
            assert disjoint(x, f(yy)) and disjoint(yy, f(x)), ('not a 4-cycle', i)
    owner = defaultdict(set)
    for x, (i, y, ims) in alpha.items():
        owner[x].add(x)
        for yy in ims: owner[yy].add(x)
    for v, s in owner.items(): assert len(s) == 1, ('conflict', sym(v), [sym(t) for t in s])
    # S_r disjointness, r = p + ell + 1 (paper indices: s_i shifted right by i)
    # paper position P (1..n) is our P-1; so the paper's r = p+ell+1 is our p+ell+2
    for i in range(n):
        if s_(i) in owner: assert (i - p - 2) % n <= ell - 1, ('s_i in U outside range', i)
    r = p + ell + 2; g = __import__('math').gcd(n, k)
    Sr = [(s_(r + j), s_(r + j + k + 1)) for j in range(g - 1)]
    for a_, b_ in Sr:
        assert a_ not in owner and b_ not in owner, 'S_r conflict'
        assert disjoint(a_, b_) and disjoint(f(a_), f(b_))
    # auxiliary graph connectivity (D as one node)
    node = lambda x: 'D' if cyc[x] in D else cyc[x]
    adj = defaultdict(set)
    for x, (i, y, ims) in alpha.items():
        if node(x) != node(y): adj[node(x)].add(node(y)); adj[node(y)].add(node(x))
    nodes = {node(c[0]) for c in cycles}
    seen = {'D'}; st = ['D']
    while st:
        u = st.pop()
        for v in adj[u]:
            if v not in seen: seen.add(v); st.append(v)
    ok = seen == nodes
    # D cycles joined by S_r
    par = list(range(n))
    def fd(a):
        while par[a] != a: a = par[a]
        return a
    for j in range(g - 1):
        par[fd(cyc[s_(r + j)] if False else (r + j) % g)] = fd((r + j + k + 1) % g)
    joined = len({fd(i % g) for i in range(g)}) == 1
    cnt = defaultdict(int)
    for x, (i, y, ims) in alpha.items(): cnt[i] += 1
    return ok and joined, len(cycles), len(D), dict(sorted(cnt.items())), chis, len(nodes - seen)

if __name__ == '__main__':
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 13
    allok = True
    for n in range(5, nmax + 1):
        for k in range(1, (n - 3) // 2 + 1):
            for p in sorted({0, n // 2}):
                res = run(n, k, p)
                print(n, k, 'p=%d' % p, 'OK' if res[0] else 'FAIL', 'cycles', res[1], 'D', res[2],
                      'rules', res[3], 'chi', res[4], 'unreached', res[5], flush=True)
                allok &= res[0]
    print('ALL OK' if allok else 'SOME FAIL')
