#!/usr/bin/env python3
"""Exact checks for the Erdos #75 partial result. Standard library, integers only.

  python3 witness.py              all checks (exit 0 only if all pass)
  python3 witness.py --self-test  planted errors must be rejected
  --no-lean skips Lean and exits 2, so a partial run never counts as a pass.

  A  grids H_1..H_5: sizes, edge counts, saved independent sets
  B  optimality: saved covers for L<=4, and a complete search for L<=5
  C  charging argument on independent sets of H_L, L<=8
  D  all-sizes arithmetic for 2<=n<100000
  E  box colouring with 2(K-1) colours on 8 and 16 points
  F  Lean: build, source scan, axioms of the ten main theorems
"""
import itertools, json, os, random, re, shutil, subprocess, sys, tempfile
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
ALPHA = {1: 2, 2: 7, 3: 16, 4: 37, 5: 78}
EDGES = {1: 0, 2: 1, 3: 17, 4: 143, 5: 881}
THEOREMS = ['grid_size', 'grid_upper', 'grid_max_1', 'grid_max_2', 'grid_max_3', 'grid_max_4',
            'grid_attained_5', 'upper_bound', 'lower_bound', 'uncountable_chromatic']
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}

class Bad(Exception): pass
def need(c, msg):
    if not c: raise Bad(msg)

def adj(x, y):
    return any(a[0] < a[1] < b[0] < a[2] < b[1] < b[2] for a, b in ((x, y), (y, x)))
def triple(a, i): return (a, a + 2**i, a + 2**(i+1))
def grid(L): return [triple(a, i) for a in range(2**L) for i in range(L)]
def clog(n): return (n - 1).bit_length()

def check_independent(W, L, size):
    W = [tuple(x) for x in W]; V = set(grid(L))
    need(len(set(W)) == len(W), 'repeated vertex')
    need(all(x in V for x in W), 'vertex outside the grid')
    need(not any(adj(x, y) for x, y in itertools.combinations(W, 2)), 'edge inside the set')
    need(len(W) == size, 'wrong size')

def check_cover(C, L, bound):
    """vertices, edges and 5-cycles covering H_L; they cap alpha at 1, 1, 2 each"""
    total = 0; seen = set()
    for P in C:
        P = [triple(*p) for p in P]
        need(len(P) in (1, 2, 5), 'illegal part')
        if len(P) > 1:
            need(all(adj(P[j], P[(j+1) % len(P)]) for j in range(len(P))), 'part is not an edge or cycle')
        seen.update(P); total += 2 if len(P) == 5 else 1
    need(seen >= set(grid(L)), 'cover misses a vertex')
    need(total <= bound, 'cover bound too large')

def alpha(V):
    """complete search: components, degree <= 1 reduction, branching on maximum degree"""
    nb = [sum(1 << j for j, y in enumerate(V) if adj(x, y)) for x in V]; memo = {}
    def bits(m):
        while m:
            b = m & -m; yield b.bit_length() - 1; m ^= b
    def solve(P):
        if not P: return 0
        if P in memo: return memo[P]
        top, deg = -1, -1
        for v in bits(P):
            d = (nb[v] & P).bit_count()
            if d <= 1:
                memo[P] = r = 1 + solve(P & ~(1 << v) & ~nb[v]); return r
            if d > deg: top, deg = v, d
        comp = front = 1 << top
        while front:
            new = 0
            for v in bits(front): new |= nb[v] & P
            front = new & ~comp; comp |= front
        if comp != P: r = solve(comp) + solve(P & ~comp)
        else: r = max(1 + solve(P & ~(1 << top) & ~nb[top]), solve(P & ~(1 << top)))
        memo[P] = r; return r
    return solve((1 << len(V)) - 1)

def check_charging(I, L, gap=2):
    """the map of the proof charges at most two scales to each point"""
    N = 2**L; D = {}; first = {}; last = {}
    for a, b, c in I: D.setdefault(a, []).append((b - a).bit_length() - 1)
    for a, b, c in I:
        i = (b - a).bit_length() - 1
        if any(M >= i + gap for M in D[a]): last.setdefault(c, []).append(i)
        else: first.setdefault(a, []).append(i)
    for T in (first, last):
        need(all(len(s) <= 2 and max(s) - min(s) <= 1 for s in T.values()), 'overcharged point')
    need(all(0 <= a < N for a in first) and all(0 < b < 2*N for b in last), 'charge out of range')
    need(len(I) <= 6*N, 'bound 6*2^L')

def check_sizes(top, const=36):
    for n in range(2, top):
        j = 1
        while (j+1) * 2**(j+1) < n: j += 1
        need(j * 2**j <= n <= (j+1) * 2**(j+1), 'bracket')
        need(6 * 2**(j+1) * clog(n) <= const * n, f'all-sizes bound at n={n}')

def box_colour(x):
    i = 0
    while x[0] >> (i+1) != x[2] >> (i+1): i += 1
    return i, (x[1] >> i) & 1
def check_colouring(K, colour):
    T = list(itertools.combinations(range(2**K), 3)); e = 0
    for x, y in itertools.combinations(T, 2):
        if adj(x, y): e += 1; need(colour(x) != colour(y), f'monochromatic edge {x} {y}')
    used = len({colour(x) for x in T})
    need(used <= 2*(K-1), 'too many colours')
    return e, used

def lean_sources(): return {f: open(os.path.join(ROOT, f), encoding='utf-8').read()
                            for f in ('Challenge.lean', 'Solution.lean', 'Witnesses.lean')}
def check_lean(src):
    for f, t in src.items():
        code = re.sub(r'/-.*?-/', '', t, flags=re.S); code = re.sub(r'--.*', '', code)
        for w in ('sorry', 'axiom', 'native_decide', 'admit', 'unsafe', 'implemented_by', 'extern'):
            need(not re.search(rf'(?<![\w#]){w}\b', code), f'{w} in {f}')
    lake = shutil.which('lake') or os.path.expanduser('~/.elan/bin/lake')
    need(os.path.exists(lake), 'Lean toolchain not found')
    with tempfile.TemporaryDirectory() as tmp:
        for f in ('lakefile.toml', 'lean-toolchain'): shutil.copy(os.path.join(ROOT, f), tmp)
        for f, t in src.items(): open(os.path.join(tmp, f), 'w', encoding='utf-8').write(t)
        # the axiom report comes from a file written here, not from the project
        open(os.path.join(tmp, 'Report.lean'), 'w').write(
            'import Solution\n' + ''.join(f'#print axioms Erdos75.{t}\n' for t in THEOREMS))
        r = subprocess.run([lake, 'build'], cwd=tmp, capture_output=True, text=True, timeout=900)
        need(r.returncode == 0, 'Lean build fails')
        need('declaration uses' not in r.stdout + r.stderr, 'sorry warning')
        r = subprocess.run([lake, 'env', 'lean', 'Report.lean'], cwd=tmp, capture_output=True, text=True, timeout=600)
        need(r.returncode == 0, 'axiom report fails')
    used = set()
    for t in THEOREMS:
        m = re.search(rf"'Erdos75\.{t}' (?:depends on axioms: \[([^\]]*)\]|does not depend)", r.stdout)
        need(m, f'no axiom report for {t}')
        ax = {a.strip() for a in (m.group(1) or '').split(',') if a.strip()}
        need(ax <= STANDARD, f'{t} uses {sorted(ax - STANDARD)}'); used |= ax
    return sorted(used)

def load():
    def no(tok): raise Bad(f'non-integer number {tok}')
    with open(os.path.join(HERE, 'certificates.json'), encoding='utf-8') as f:
        G = json.load(f, parse_float=no, parse_constant=no)['grids']
    need([g['L'] for g in G] == [1, 2, 3, 4, 5], 'grid list')
    return G

def main(lean):
    for g in load():
        L = g['L']; V = grid(L)
        need(g['n'] == len(set(V)) == L * 2**L and g['alpha'] == ALPHA[L], 'table')
        need(sum(adj(x, y) for x, y in itertools.combinations(V, 2)) == EDGES[L], 'edge count')
        check_independent(g['witness'], L, ALPHA[L])
        if L <= 4: check_cover(g['cover'], L, ALPHA[L])
        need(alpha(V) == ALPHA[L], 'search disagrees with table')
        print(f"A,B  L={L} n={len(V)} edges={EDGES[L]} alpha={ALPHA[L]} (search{' and cover' if L <= 4 else ''})")
    rnd = random.Random(75); count = 0
    for L in range(1, 9):
        V = grid(L); nb = {x: [y for y in V if adj(x, y)] for x in V}
        for t in range(20):
            order = V[:]; rnd.shuffle(order)
            if t < 2: order.sort(key=lambda x: (x[1]-x[0]) * (-1)**t)
            I = []; dead = set()
            for x in order:
                if x not in dead: I.append(x); dead.update(nb[x])
            check_charging(I, L); count += 1
    print(f'C    charging rule holds on {count} maximal independent sets, L<=8')
    check_sizes(100000); print('D    all-sizes arithmetic, 2<=n<100000')
    print('E    (edges, colours) on 8 and 16 points:', check_colouring(3, box_colour), check_colouring(4, box_colour))
    if lean: print('F    Lean build ok, 0 sorry, 0 native_decide, axioms', check_lean(lean_sources()))
    print('ALL CHECKS PASSED' if lean else 'INCOMPLETE: Lean skipped')

def self_test(lean):
    n = 0
    def rejects(name, reason, f):
        nonlocal n
        try: f()
        except Bad as e:
            if reason not in str(e): print('WRONG REASON', name, '--', e); sys.exit(1)
            n += 1; print('rejected', name, '--', e); return
        print('NOT REJECTED', name); sys.exit(1)
    G = load(); g = G[2]; W = g['witness']; C = g['cover']
    check_independent(W, 3, 16); check_cover(C, 3, 16); check_cover(G[3]['cover'], 4, 37)
    check_colouring(3, box_colour); check_sizes(2000)      # controls must pass first
    rejects('edge inside set', 'edge inside', lambda: check_independent([(0,2,4), (3,5,7)], 3, 2))
    rejects('extra vertex in an optimal set', 'edge inside', lambda: check_independent(
        W + [next(v for v in grid(3) if list(v) not in W)], 3, 17))
    rejects('duplicate vertex', 'repeated', lambda: check_independent(W[:-1] + W[:1], 3, 16))
    rejects('foreign vertex', 'outside', lambda: check_independent(W[:-1] + [[0,1,9]], 3, 16))
    rejects('inflated optimum', 'wrong size', lambda: check_independent(W, 3, 17))
    rejects('cover with a missing part', 'misses', lambda: check_cover(C[1:], 3, 16))
    rejects('cover using a non-edge', 'not an edge', lambda: check_cover([[[0,0],[0,1]]] + C, 3, 99))
    rejects('cover bound one too small', 'too large', lambda: check_cover(C, 3, 15))
    rejects('charging a dependent set', 'overcharged', lambda: check_charging(grid(5), 5))
    rejects('constant 36 replaced by 11', 'all-sizes', lambda: check_sizes(2000, 11))
    rejects('colouring by level only', 'monochromatic', lambda: check_colouring(3, lambda x: box_colour(x)[0]))
    if lean:
        src = lean_sources(); check_lean(src)
        def plant(f, old, new):
            if src[f].count(old) != 1: print('BROKEN PLANT', old); sys.exit(1)
            return dict(src, **{f: src[f].replace(old, new)})
        rejects('Lean: grid bound 5*2^L', 'build fails', lambda: check_lean(plant('Challenge.lean', 'S.length ≤ 6 * 2^L', 'S.length ≤ 5 * 2^L')))
        rejects('Lean: alpha(H_4)=36', 'build fails', lambda: check_lean(plant('Solution.lean', 'GridMax 4 37', 'GridMax 4 36')))
        rejects('Lean: alpha(H_3)=17', 'build fails', lambda: check_lean(plant('Solution.lean', 'GridMax 3 16', 'GridMax 3 17')))
        rejects('Lean: constant 35', 'build fails', lambda: check_lean(plant('Challenge.lean', 'S.length * k ≤ 36 * n', 'S.length * k ≤ 35 * n')))
        rejects('Lean: sorry', 'sorry in', lambda: check_lean(plant('Solution.lean', 'theorem grid_upper : GridUpper := dyadic_upper', 'theorem grid_upper : GridUpper := sorry')))
        rejects('Lean: added axiom', 'axiom in', lambda: check_lean(plant('Solution.lean', 'theorem grid_upper : GridUpper := dyadic_upper', 'axiom cheat : GridUpper\ntheorem grid_upper : GridUpper := cheat')))
    print(f'SELF-TEST PASSED, {n} planted errors rejected' if lean else 'INCOMPLETE: Lean skipped')

if __name__ == '__main__':
    lean = '--no-lean' not in sys.argv
    try: (self_test if '--self-test' in sys.argv else main)(lean)
    except Bad as e: print('FAIL', e); sys.exit(1)
    sys.exit(0 if lean else 2)
