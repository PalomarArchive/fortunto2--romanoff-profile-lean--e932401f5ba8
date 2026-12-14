"""Brute-force check of the Challenge statement on random small data (exact rationals)."""
import itertools, random
from fractions import Fraction as F
from math import gcd, prod
random.seed(1)
def phi(k, x): return min(F(1,2), k*x)
bad=0
for trial in range(400):
    T = random.choice([4,8,12,24,36,40,60])
    divs=[d for d in range(1,T+1) if T%d==0]
    n=random.randint(1,3)
    D=[random.choice(divs) for _ in range(n)]
    R=[r for r in range(T) if random.random()<0.5]
    E=[[x for x in range(d) if random.random()<0.35] for d in D]
    k=F(random.randint(1,40),T*random.randint(1,4))
    surv=lambda t: sum(1 for r in R if all((r-t[u])%D[u] not in E[u] for u in range(n)))
    ex=sum(phi(k,surv(t)) for t in itertools.product(*[range(d) for d in D]))/prod(D)
    g=[gcd(d,4) for d in D]
    P=[sum(1 for r in R if r%4==s) for s in range(4)]
    def V(u,s,c): return 1-F(g[u],D[u])*sum(1 for x in E[u] if x%g[u]==(s-c)%g[u])
    pr=sum(phi(k,sum(P[s]*prod(V(u,s,c[u]) for u in range(n)) for s in range(4))) for c in itertools.product(*[range(x) for x in g]))/prod(g)
    jb=phi(k,len(R)*prod(1-F(len(E[u]),D[u]) for u in range(n)))
    if not (ex<=pr<=jb): bad+=1; print("FAIL",T,D,R,E,k,ex,pr,jb)
print("violations",bad,"of 400")
