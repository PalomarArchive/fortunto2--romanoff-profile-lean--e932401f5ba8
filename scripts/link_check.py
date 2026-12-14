"""Numeric check of the Link chain (glue; small case, brute force).

Pb = {3,5}, units q = 7,13,17,241 with D = ord_q(2), T = 24, phi = erdosPhi(kappa(P,T)).
LHS  = (1/M) sum_{a mod M} phi(nu(a))
MIX  = (1/Mb) sum_b sum_e w(e) exactAvg(D, R(b), E_e, phi),  E_e(u) = {0} if e_u else {},
       w(e) = prod_u (D_u/q_u if e_u else (q_u-D_u)/q_u)            (claimed: LHS == MIX)
PROF = same with profileAvg;  JEN = (1/Mb) sum_b phi(#R(b) prod_u (1-1/q_u)).  Claim LHS<=PROF<=JEN.
"""
import itertools, math
Pb = [3, 5]; Q = [7, 13, 17, 241]; T = 24
D = [next(d for d in range(1, T + 1) if pow(2, d, q) == 1) for q in Q]
P = Pb + Q; M = math.prod(P); Mb = math.prod(Pb)
kap = math.prod(p / (p - 1) for p in P) / (T * math.log(2))
phi = lambda x: min(0.5, kap * x)
# LHS via residue tuples
def unit(x, m): return math.gcd(x % m, m) == 1
lhs = 0.0
for b in range(Mb):
    for xs in itertools.product(*[range(q) for q in Q]):
        nu = sum(1 for r in range(T) if unit(b - 2 ** r, Mb) and all((x - pow(2, r, q)) % q for x, q in zip(xs, Q)))
        lhs += phi(nu)
lhs /= M
mix = prof = jen = 0.0
for b in range(Mb):
    R = [r for r in range(T) if unit(b - 2 ** r, Mb)]
    jen += phi(len(R) * math.prod(1 - 1 / q for q in Q))
    for e in itertools.product([False, True], repeat=len(Q)):
        w = math.prod(d / q if eu else (q - d) / q for eu, q, d in zip(e, Q, D))
        ex = 0.0
        for t in itertools.product(*[range(d) for d in D]):
            ex += phi(sum(1 for r in R if all(not (eu and (r - tu) % d == 0) for eu, tu, d in zip(e, t, D))))
        ex /= math.prod(D)
        g = [math.gcd(d, 4) for d in D]
        pf = 0.0
        for c in itertools.product(*[range(gg) for gg in g]):
            x = 0.0
            for s in range(4):
                prof_s = sum(1 for r in R if r % 4 == s)
                f = 1.0
                for eu, d, gg, cu in zip(e, D, g, c):
                    E = [0] if eu else []
                    f *= 1 - gg / d * sum(1 for xx in E if xx % gg == (s - cu) % gg)
                x += prof_s * f
            pf += phi(x)
        pf /= math.prod(g)
        mix += w * ex; prof += w * pf
mix /= Mb; prof /= Mb; jen /= Mb
print(f"LHS={lhs:.9f} MIX={mix:.9f} PROF={prof:.9f} JEN={jen:.9f}")
assert abs(lhs - mix) < 1e-9 and mix <= prof + 1e-12 and prof <= jen + 1e-12
