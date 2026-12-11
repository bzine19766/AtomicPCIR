"""State counts for "Configuration Quotients and Exact Reductions for Graph Coloring".
Vertex sets are integer bitmasks. Python 3.10+, no dependencies.  python atomic_pcir.py"""
import sys, time, random, itertools
sys.setrecursionlimit(10000)

def graph(n, E):
    A = [0]*n
    for a, b in E: A[a] |= 1 << b; A[b] |= 1 << a
    return n, A
def complete(n): return graph(n, itertools.combinations(range(n), 2))
def triangles(m): return graph(3*m, [(3*i+a, 3*i+b) for i in range(m) for a, b in ((0,1),(0,2),(1,2))])
def mycielski(k):                       # k=2 is C5; k=3 is DIMACS myciel3
    n, E = 5, [(i, (i+1) % 5) for i in range(5)]
    for _ in range(k-2):
        E = E + [(a, n+b) for a, b in E] + [(b, n+a) for a, b in E] + [(n+i, 2*n) for i in range(n)]
        n = 2*n+1
    return graph(n, E)
def queen(k):
    c = [(i, j) for i in range(k) for j in range(k)]
    return graph(k*k, [(x, y) for x in range(k*k) for y in range(x) if c[x][0]==c[y][0]
             or c[x][1]==c[y][1] or abs(c[x][0]-c[y][0])==abs(c[x][1]-c[y][1])])
def bits(x):
    while x:
        b = x & -x; yield b.bit_length()-1; x ^= b
def mis(A, P):
    """All maximal independent sets of G[P] (Tomita pivoting in the complement)."""
    out = []
    def rec(I, C, X):
        if not C:
            if not X: out.append(I)
            return
        best, k = 0, 10**9
        for u in bits(C | X):
            br = C & (A[u] | 1 << u)
            if br.bit_count() < k: k, best = br.bit_count(), br
        for v in bits(best):
            nb = ~(A[v] | 1 << v)
            rec(I | 1 << v, C & nb, X & nb); C &= ~(1 << v); X |= 1 << v
    rec(0, P, 0)
    return out
def pivot(A, P): return max(bits(P), key=lambda u: ((A[u] & P).bit_count(), -u))
def sel_all(A, P): return mis(A, P)
def sel_pivot(A, P):
    v = pivot(A, P)
    return [M | 1 << v for M in mis(A, P & ~A[v] & ~(1 << v))]

def quotient(n, A, sel, cap):
    V = (1 << n)-1; ch = {}; st = [V]; seen = {V}
    while st:
        P = st.pop(); ch[P] = [P & ~M for M in sel(A, P)] if P else []
        for q in ch[P]:
            if q not in seen: seen.add(q); st.append(q)
        if len(seen) > cap: return None
    return ch
def chi_of(ch, V):
    f = {}
    for P in sorted(ch, key=int.bit_count): f[P] = 0 if not P else 1+min(f[q] for q in ch[P])
    return f[V]
def counts(n, A, ch):
    """(atomic configurations, classical configurations, complete histories) without enumerating histories."""
    ic = {0: 1}
    def ind(P):
        if P not in ic:
            v = pivot(A, P)
            ic[P] = 1 << P.bit_count() if not A[v] & P else ind(P & ~(1 << v)) + ind(P & ~(1 << v) & ~A[v])
        return ic[P]
    a, c, t = {}, {}, {}
    for P in sorted(ch, key=int.bit_count):
        a[P] = 1+sum(a[q] for q in ch[P]); c[P] = ind(P)+sum(c[q] for q in ch[P])
        t[P] = 1 if not P else sum(t[q] for q in ch[P])
    V = (1 << n)-1
    return a[V], c[V], t[V], sum(ind(P) for P in ch)
def minimal(S):
    keep = []
    for P in sorted(S, key=int.bit_count):
        if not any(q & ~P == 0 for q in keep): keep.append(P)
    return keep
def layered(n, A, sel, dom, cap):
    """Level-synchronous search; returns (chi, pools expanded)."""
    L = [(1 << n)-1]; d = 0; tot = 0; seen = set(L)
    while 0 not in L:
        tot += len(L); N = set()
        for P in L:
            for M in sel(A, P): N.add(P & ~M)
            if len(N)+tot > cap: return None
        N -= seen; seen |= N
        if 0 in N: return d+1, tot
        L = minimal(N) if dom else list(N); d += 1
    return d, tot
def refute(n, A, k, rule, cap=10**7):
    """Is G k-colorable?  Uses the selected rule; returns (answer, states)."""
    memo = {}
    def ok(P, r):
        if not P: return True
        if r == 0: return False
        if (P, r) in memo: return memo[P, r]
        ans = False
        for M in (sel_pivot(A, P) if 'v' in rule else mis(A, P)):
            if 's' in rule and M.bit_count()*r < P.bit_count(): continue
            if ok(P & ~M, r-1): ans = True; break
        memo[P, r] = ans
        return ans
    return ok((1 << n)-1, k), len(memo)

def report(name, g, full=True, dom=True, cap=600000, size=True):
    n, A = g; V = (1 << n)-1; t = time.time(); r = [name, n]
    ch = quotient(n, A, sel_all, cap) if full else None
    if ch: at, cl, te, pi = counts(n, A, ch); r += [f'classical={cl} atomic={at} complete={te} (P,I)={pi} quotient={len(ch)} trans={sum(map(len,ch.values()))} chi={chi_of(ch,V)}']
    pv = quotient(n, A, sel_pivot, cap)
    if pv:
        x = chi_of(pv, V); r += [f'pivot={len(pv)} trans={sum(map(len,pv.values()))} chi={x}']
    r += ['layer', layered(n,A,sel_pivot,False,cap), 'layer+dom', layered(n,A,sel_pivot,dom,cap)]
    if size and ch: r += ['refute chi-1 none/v/s:', [refute(n,A,chi_of(ch,V)-1,q) for q in ('','v','s')]]
    print(*r, f'{time.time()-t:.1f}s', flush=True)

def greedy_mis(A, P):
    """One greedy MIS per start vertex: NOT all maximal independent sets (see the paper)."""
    out = []; deg = lambda v: (A[v] & P).bit_count()
    for s in bits(P):
        I = 1 << s
        for v in sorted([v for v in bits(P) if v > s and not A[s] >> v & 1], key=deg, reverse=True):
            if not A[v] & I: I |= 1 << v
        ch = True
        while ch:
            ch = False
            for v in sorted(bits(P & ~I), key=deg, reverse=True):
                if not A[v] & I: I |= 1 << v; ch = True; break
        if I not in out: out.append(I)
    return out
def clique(A, P):
    """Exact clique number of G[P]."""
    best = 0
    def rec(C, k):
        nonlocal best
        best = max(best, k)
        while C and k + C.bit_count() > best:
            v = C.bit_length()-1; C &= ~(1 << v); rec(C & A[v], k+1)
    rec(P, 0); return best
def bnb(n, A, enum=mis, rule='s', use_clique=True, limit=10**7):
    """Quotient branch and bound (Algorithm 1). Returns (colors, pools expanded, coloring)."""
    beta = n+1; best = None; D = {}; cl = {}; exp = 0; st = [((1 << n)-1, ())]
    while st:
        P, R = st.pop(); d = len(R)
        if not P:
            if d < beta: beta, best = d, R
            continue
        if D.get(P, n+1) <= d: continue
        if P not in cl: cl[P] = clique(A, P) if use_clique else 1
        if d + cl[P] >= beta: continue
        D[P] = d; exp += 1; r = beta-1-d
        if exp > limit: return beta, None, best
        Ms = sel_pivot(A, P) if rule == 'v' else [M for M in enum(A, P) if M.bit_count()*r >= P.bit_count()]
        for M in sorted(Ms, key=int.bit_count): st.append((P & ~M, R+(M,)))
    return beta, exp, best

def release(n, A):
    """Release PCIR: cost-0 RELEASE(v), cost-1 COMMIT(I) with I in MIS(G), I subset of P.
    up[P]=1 iff P is reachable with at most k commits, i.e. G[V-P] is k-colorable.
    Returns (chi, pairs (I,P) examined per layer)."""
    N = 1 << n; V = N-1; Ms = mis(A, V); up = bytearray(N); up[V] = 1; k = 0; pairs = sum(1 << (n-M.bit_count()) for M in Ms)
    while not up[0]:
        new = bytearray(up)
        for M in Ms:                    # all P containing M: P = M | T, T subset of V-M
            R = V & ~M; T = R
            while True:
                if up[M | T]: new[T] = 1
                if not T: break
                T = (T-1) & R
        for b in range(n):              # close under RELEASE (supersets)
            bit = 1 << b
            for P in range(N):
                if new[P & ~bit]: new[P | bit] = 1
        up = new; k += 1
    return k, pairs
def layer_sum(n, A):
    """O*(2^n): covers(k) = sum_X (-1)^(n-|X|) i(X)^k with i(X) = number of independent sets in X."""
    N = 1 << n; i = [1]*N
    for X in range(1, N):
        v = X.bit_length()-1; Y = X & ~(1 << v); i[X] = i[Y] + i[Y & ~A[v]]
    k = 0
    while True:
        k += 1
        if sum((-1)**(n-X.bit_count()) * i[X]**k for X in range(N)) > 0: return k
def lawler_steps(n, A): return sum(len(mis(A, P)) for P in range(1, 1 << n))

def lawler(n, A):
    """Lawler's dynamic program over all subsets. Returns (chi, subsets, MISs listed)."""
    N = 1 << n; X = [0]*N; m = 0
    for S in range(1, N):
        Ms = mis(A, S); m += len(Ms); X[S] = 1+min(X[S & ~M] for M in Ms)
    return X[N-1], N, m
def bnb_stats(n, A, rule):
    """Algorithm 1 with counters: (colors, pools expanded, MISs listed, clique evaluations)."""
    beta = n+1; D = {}; cl = {}; exp = ms = 0; st = [((1 << n)-1, ())]
    while st:
        P, R = st.pop(); d = len(R)
        if not P: beta = min(beta, d); continue
        if D.get(P, n+1) <= d: continue
        if P not in cl: cl[P] = clique(A, P)
        if d + cl[P] >= beta: continue
        D[P] = d; exp += 1; r = beta-1-d
        Ms = sel_pivot(A, P) if rule == 'v' else mis(A, P); ms += len(Ms)
        if rule == 's': Ms = [M for M in Ms if M.bit_count()*r >= P.bit_count()]
        for M in sorted(Ms, key=int.bit_count): st.append((P & ~M, R+(M,)))
    return beta, exp, ms, len(cl)
def measure(f, *a, reps=5):
    """(result, median seconds over reps, peak MiB in a separate traced run)."""
    import tracemalloc, statistics
    ts = []
    for _ in range(reps): t = time.perf_counter(); r = f(*a); ts.append(time.perf_counter()-t)
    tracemalloc.start(); f(*a); pk = tracemalloc.get_traced_memory()[1]; tracemalloc.stop()
    return r, round(statistics.median(ts), 4), round(pk/2**20, 2)

BROOM = [(0,1),(1,2),(2,3),(0,4),(0,5),(3,6),(3,7)]
if __name__ == '__main__':
    print('--- Table: state counts'); P4 = [(0,1),(0,2),(1,2),(2,3)]
    for nm, g in [('paw', graph(4, P4)), ('K5', complete(5)), ('K8', complete(8)), ('4K3', triangles(4)),
                  ('myciel3', mycielski(3)), ('queen4', queen(4)), ('myciel4', mycielski(4))]: report(nm, g)
    print('--- Table: branch and bound (colors, pools expanded)')
    for nm, g in [('paw', graph(4, P4)), ('myciel3', mycielski(3)), ('myciel4', mycielski(4)), ('queen4', queen(4)),
                  ('queen5', queen(5)), ('queen6', queen(6)), ('queen7', queen(7)), ('myciel5', mycielski(5))]:
        o = []
        for rule in 'sv':
            t = time.time(); b = bnb(*g, rule=rule, limit=60000); o.append((rule, b[:2], round(time.time()-t, 2)))
        print(nm, g[0], o, flush=True)
    print('--- release rule: chi, pairs per layer, Lawler steps over all subsets, quotient steps')
    for nm, g in [('paw', graph(4, P4)), ('K8', complete(8)), ('4K3', triangles(4)), ('3K4', graph(12, [(4*i+a, 4*i+b) for i in range(3) for a in range(4) for b in range(a)])),
                  ('2K5', graph(10, [(5*i+a, 5*i+b) for i in range(2) for a in range(5) for b in range(a)])), ('myciel3', mycielski(3))]:
        print(nm, release(*g), layer_sum(*g), lawler_steps(*g), sum(map(len, quotient(*g, sel_all, 10**6).values())), flush=True)
    for nm, g in [('queen4', queen(4)), ('myciel4', mycielski(4))]:
        V = (1 << g[0])-1; print(nm, 'pairs', sum(1 << (g[0]-M.bit_count()) for M in mis(g[1], V)))
    random.seed(3); w = 0
    for _ in range(200):
        n = random.randint(4, 9); p = random.random(); _, A = graph(n, [(a, b) for a in range(n) for b in range(a) if random.random() < p])
        x = layered(n, A, sel_pivot, False, 10**6)[0]; w += release(n, A)[0] != x or layer_sum(n, A) != x
    print('release/layer-sum wrong on', w, 'of 200')
    print('--- cost: (colors, pools, MISs listed, clique evaluations), median s, peak MiB')
    for nm, g, law in [('4K3', triangles(4), 1), ('myciel3', mycielski(3), 1), ('queen4', queen(4), 1), ('myciel4', mycielski(4), 0),
                       ('queen5', queen(5), 0), ('queen6', queen(6), 0), ('queen7', queen(7), 0)]:
        print(nm, 'lawler', measure(lawler, *g, reps=3) if law else None, 'size', measure(bnb_stats, *g, 's'), 'pivot', measure(bnb_stats, *g, 'v'), flush=True)
    print('myciel5 pivot', measure(bnb_stats, *mycielski(5), 'v', reps=3))
    print('--- greedy MIS listing is not exact: two brooms')
    g = graph(16, BROOM + [(a+8, b+8) for a, b in BROOM]); V = (1 << 16)-1
    print('all MIS', chi_of(quotient(*g, sel_all, 10**6), V), 'greedy', chi_of(quotient(*g, greedy_mis, 10**6), V))
    print('--- Queen 4x4 5-coloring', [sorted(bits(M)) for M in bnb(*queen(4))[2]])
    random.seed(1); bad = dict(v=0, s=0, vs=0, layer=0, dom=0, bnb_s=0, bnb_v=0); N = G = 0
    for _ in range(1000):
        n = random.randint(4, 10); p = random.random()
        _, A = graph(n, [(a, b) for a in range(n) for b in range(a) if random.random() < p])
        x = chi_of(quotient(n, A, sel_all, 10**6), (1 << n)-1); G += 1
        bad['layer'] += layered(n, A, sel_pivot, False, 10**6)[0] != x
        bad['dom'] += layered(n, A, sel_pivot, True, 10**6)[0] != x
        bad['bnb_s'] += bnb(n, A)[0] != x; bad['bnb_v'] += bnb(n, A, rule='v')[0] != x
        for k in range(1, n):
            N += 1
            for q in ('v', 's', 'vs'): bad[q] += refute(n, A, k, q)[0] != (x <= k)
    print('--- wrong answers', bad, 'graphs', G, 'decisions', N)
