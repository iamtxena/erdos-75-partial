"""Final audit: rebuilt from the theorem statement, importing nothing from verify.py. Integers only.
Part 1 tests the charging on sampled maximal independent sets; its sizes are lower bounds, not optima."""
if not __debug__: raise SystemExit("Run without -O to enable assertions")
import itertools, random, sys
def adj(x,y):
    for a,b in((x,y),(y,x)):
        if a[0]<a[1]<b[0]<a[2]<b[1]<b[2]: return True
    return False
def H(L): return [(a,a+(1<<i),a+(2<<i)) for a in range(1<<L) for i in range(L)]
def clog(n): return (n-1).bit_length()
# (1) charging map injective on random maximal independent sets, incl. greedy small-first / large-first orders
random.seed(75)
worst={}
for L in range(1,9):
    V=H(L); N=1<<L
    nb={v:[] for v in V}
    for x,y in itertools.combinations(V,2):
        if adj(x,y): nb[x].append(y); nb[y].append(x)
    best=0
    orders=[sorted(V,key=lambda v:(v[1]-v[0],v[0])),sorted(V,key=lambda v:(v[0]-v[1],v[0])),sorted(V,key=lambda v:len(nb[v]))]
    for _ in range(40): o=V[:]; random.shuffle(o); orders.append(o)
    for o in orders:
        I=set(); bad=set()
        for v in o:
            if v not in bad: I.add(v); bad.update(nb[v])
        D={}
        for a,b,c in I: D.setdefault(a,set()).add((b-a).bit_length()-1)
        A={};B={}
        for a,b,c in I:
            i=(b-a).bit_length()-1
            if any(M>=i+2 for M in D[a]): B.setdefault(c,[]).append(i)
            else: A.setdefault(a,[]).append(i)
        for T in(A,B):
            for s in T.values(): assert len(s)<=2 and max(s)-min(s)<=1
        assert all(0<=a<N for a in A) and all(2<=b<2*N for b in B)
        assert len(I)<=6*N; best=max(best,len(I))
    print('L',L,'n',len(V),'best greedy',best,'bound',6*N)
# (2) all-sizes arithmetic
for n in range(2,300000):
    j=1
    while (j+1)*2**(j+1)<n: j+=1
    assert j*2**j<=n<=(j+1)*2**(j+1) and clog(n)<=2*j+1<=3*j and 6*2**(j+1)*clog(n)<=36*n
    assert 2*clog(3*n)-2>0
print('arithmetic ok to 299999')
# (3) smallest n where the upper bound beats trivial n
print('first n with 36n/k<n:',next(n for n in (2**e+d for e in range(1,60) for d in(0,1)) if clog(n)>36))
# (4) box colouring as stated in the prose
for K in(3,4):
    def col(x):
        i=0
        while x[0]>>(i+1)!=x[2]>>(i+1): i+=1
        assert 1<=i<K
        return i,(x[1]>>i)&1
    T=list(itertools.combinations(range(1<<K),3)); e=0
    for x,y in itertools.combinations(T,2):
        if adj(x,y): e+=1; assert col(x)!=col(y)
    print('box',K,e,len(set(map(col,T))))
