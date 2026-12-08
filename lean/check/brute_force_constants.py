# Independent brute-force check of s(Z_n + Z_m) and eta(Z_n + Z_m) for small n | m.
import itertools, sys
def elems(n,m): return [(x,y) for x in range(n) for y in range(m)]
def has_zero_sub(ms, n, m, sizes):
    # ms: tuple of group elements (multiset). Does some sub-multiset with size in sizes sum to 0?
    L=len(ms)
    # DP over items: set of (size, sx, sy) reachable
    reach={(0,0,0)}
    maxs=max(sizes)
    for (x,y) in ms:
        new=set(reach)
        for (k,a,b) in reach:
            if k<maxs: new.add((k+1,(a+x)%n,(b+y)%m))
        reach=new
    return any((k,0,0) in reach for k in sizes)
def const(n,m,kind):
    E=elems(n,m)
    sizes=[m] if kind=='s' else list(range(1,m+1))
    L=1
    while True:
        ok=all(has_zero_sub(ms,n,m,sizes) for ms in itertools.combinations_with_replacement(E,L))
        if ok: return L
        L+=1
for (n,m) in [(1,1),(1,2),(1,3),(1,4),(2,2),(2,4),(3,3),(2,6)]:
    s=const(n,m,'s'); e=const(n,m,'eta')
    print(f"n={n} m={m}: s={s} (formula {2*n+2*m-3}), eta={e} (formula {2*n+m-2})", flush=True)
