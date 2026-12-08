# Independent brute-force check of D(Z_n + Z_m) for small n | m.
import itertools
def elems(n,m): return [(x,y) for x in range(n) for y in range(m)]
def has_zero(ms,n,m):
    reach=set()
    for (x,y) in ms:
        new=set(reach); new.add((x%n,y%m))
        for (a,b) in reach: new.add(((a+x)%n,(b+y)%m))
        reach=new
        if (0,0) in reach: return True
    return (0,0) in reach
def D(n,m):
    E=elems(n,m); L=1
    while True:
        if all(has_zero(ms,n,m) for ms in itertools.combinations_with_replacement(E,L)): return L
        L+=1
for (n,m) in [(1,1),(1,2),(1,5),(2,2),(2,4),(3,3),(2,6),(3,6),(4,4)]:
    print(f"n={n} m={m}: D={D(n,m)} (formula {n+m-1})", flush=True)
