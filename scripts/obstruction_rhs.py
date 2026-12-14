"""RHS of erdos_obstruction, (1/M) sum_a min(1/2, kappa nu(a)), via CRT per prime (glue, numpy)."""
import numpy as np, math, itertools
def rhs(P, T):
    M = math.prod(P)
    # survive[q][a_q, r] = (a_q - 2^r) mod q != 0
    surv = [np.array([[ (a - pow(2, r, q)) % q != 0 for r in range(T)] for a in range(q)]) for q in P]
    # enumerate a mod M as tuple of residues: nu = sum_r prod_q surv
    cur = np.ones((1, T), bool)
    for s in surv:
        cur = (cur[:, None, :] & s[None, :, :]).reshape(-1, T)
    nu = cur.sum(1)
    kappa = math.prod(q/(q-1) for q in P) / (T*math.log(2))
    return np.minimum(0.5, kappa*nu).mean(), kappa
for P,T in [([3],2),([3,5],4),([3,5,7,13,17,241],24)]:
    v,k=rhs(P,T); print(P,T,"RHS=%.6f"%v,"kappa=%.4f"%k)
