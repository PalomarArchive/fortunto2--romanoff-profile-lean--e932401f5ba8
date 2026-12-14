#!/usr/bin/env python3
"""Write the Lean kernel certificate files for the Romanoff profile (glue only: it only writes Lean text).

Outputs under RomanoffProfile/: Certificate/Base.lean, Certificate/Chunk<k>.lean, Certificate.lean.
Orders are computed here and cross-checked against units51.o2 (extracted from its source by ast,
so its heavy imports are not run). Lean re-proves everything in the kernel.
"""
import ast, re, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent
# Inputs come from a checkout of https://github.com/fortunto2/romanoff-c45 at tag v1.2.0:
#   python3 scripts/gen_certificate.py /path/to/romanoff-c45 [chunk_size]
C45 = Path(sys.argv[1]) if len(sys.argv) > 1 else LEAN.parent
CHUNK = int(sys.argv[2]) if len(sys.argv) > 2 else 100

BASE24 = [3, 7, 5, 13, 37, 109, 19, 73, 31, 11, 41, 61, 151, 17, 257, 97, 241, 29, 113, 43, 127, 8191, 53, 157]
T0 = 65520

src = (C45 / "profile/units51.py").read_text()
fn = next(n for n in ast.parse(src).body if isinstance(n, ast.FunctionDef) and n.name == "o2")
ns = {}
exec(compile(ast.Module([fn], []), "units51.o2", "exec"), ns)
o2 = ns["o2"]


def my_ord(q):
    # independent: order divides q-1; shrink by prime factors of q-1
    n = q - 1
    for p, _ in factor(q - 1):
        while n % p == 0 and pow(2, n // p, q) == 1:
            n //= p
    return n


def factor(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out.append((d, e))
        d += 1
    if n > 1:
        out.append((n, 1))
    return out


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def entry(q):
    assert is_prime(q), q
    n = o2(q)
    assert n == my_ord(q), q
    return (q, n, factor(n))


def lean_entry(e):
    q, n, fs = e
    return f"({q}, {n}, [{', '.join(f'({p}, {k})' for p, k in fs)}])"


# primes of the 400 units
VEC = next(p for p in [C45 / "certs/c45-51-profile/vec_400.txt", C45 / "profile/certs/cert400/vec_400.txt"]
           if p.exists())
lines = VEC.read_text().split("\n")
count, i, units = int(lines[0]), 1, []
while i < len(lines) and lines[i].strip():
    k, name = lines[i].split(None, 1)
    units.append([int(x) for x in re.findall(r"\d+", name)])
    i += int(k) + 1
assert len(units) == count == 400
prof = sorted({q for u in units for q in u})

import math
lcm = 1
for q in BASE24:
    lcm = lcm * o2(q) // math.gcd(lcm, o2(q))
assert lcm == T0, lcm

HDR = """module

public import RomanoffProfile.Certificate.Core

@[expose] public section

namespace RomanoffProfile.Cert
"""
cdir = LEAN / "RomanoffProfile/Certificate"


def write_list_file(name, entries, doc):
    body = ",\n  ".join(lean_entry(e) for e in entries)
    (cdir / f"{name}.lean").write_text(
        f"{HDR}\n/-- {doc} -/\ndef {name[0].lower() + name[1:]}Cert : List Entry := [\n  {body}]\n\n"
        f"theorem {name[0].lower() + name[1:]}_ok : checkAll {name[0].lower() + name[1:]}Cert = true := by\n"
        f"  decide +kernel\n\n"
        f"theorem {name[0].lower() + name[1:]}_spec : AllSpec {name[0].lower() + name[1:]}Cert :=\n"
        f"  checkAll_sound {name[0].lower() + name[1:]}_ok\n\nend RomanoffProfile.Cert\n")


base = [entry(q) for q in BASE24]
write_list_file("Base", base, "(q, ord_q 2, factorization of ord) for the 24 base primes.")
ents = [entry(q) for q in prof]
chunks = [ents[j:j + CHUNK] for j in range(0, len(ents), CHUNK)]
for k, ch in enumerate(chunks):
    write_list_file(f"Chunk{k}", ch, f"Entries {k * CHUNK}..{k * CHUNK + len(ch) - 1} of the 400-unit prime list.")

pairs = lambda es: ", ".join(f"({q}, {n})" for q, n, _ in es)
imports = "".join(f"public import RomanoffProfile.Certificate.Chunk{k}\n" for k in range(len(chunks)))
cat = "(" + " ++ (".join(f"chunk{k}Cert" for k in range(len(chunks))) + ")" * (len(chunks) - 1) + ")"
spec = "chunk0_spec"
for k in range(1, len(chunks)):
    pass
nest = f"chunk{len(chunks)-1}_spec"
for k in range(len(chunks) - 2, -1, -1):
    nest = f"(AllSpec.append chunk{k}_spec {nest})"
unit_lists = ",\n  ".join("[" + ", ".join(map(str, u)) + "]" for u in units)

(LEAN / "RomanoffProfile/Certificate.lean").write_text(f"""module

public import RomanoffProfile.Certificate.Core
public import RomanoffProfile.Certificate.Base
{imports}
@[expose] public section

/-!
# Kernel-checked order certificates

For each prime `q` in the lists below, `q` is prime and `orderOf (2 : ZMod q)` equals the stated
value.  Proof: the list of entries `(q, n, factorization of n)` is checked by kernel evaluation of
`checkAll` (trial-division primality of `q` and of every prime factor of `n`, `2^n % q = 1`,
`2^(n/p) % q ≠ 1` for every prime factor `p` of `n`, and `∏ pᵉ = n`), then `orderOf_eq_of_pow_and_pow_div_prime`.
No `native_decide`.
-/

namespace RomanoffProfile.Cert

/-- The 24 base primes with their multiplicative orders of 2. -/
def basePrimes : List (ℕ × ℕ) := [{pairs(base)}]

theorem basePrimes_eq : proj baseCert = basePrimes := by decide +kernel

theorem base_primes_spec : ∀ p ∈ basePrimes, p.1.Prime ∧ orderOf (2 : ZMod p.1) = p.2 :=
  basePrimes_eq ▸ spec_proj base_spec

theorem base_lcm : (basePrimes.map Prod.snd).foldr Nat.lcm 1 = 65520 := by decide +kernel

/-- Every prime occurring in the 400 units of the exact profile, with its order of 2. -/
def profilePrimes : List (ℕ × ℕ) := [{pairs(ents)}]

def profileCert : List Entry := {cat}

theorem profilePrimes_eq : proj profileCert = profilePrimes := by decide +kernel

theorem profile_primes_spec : ∀ p ∈ profilePrimes, p.1.Prime ∧ orderOf (2 : ZMod p.1) = p.2 :=
  profilePrimes_eq ▸ spec_proj {nest}

/-- The prime lists of the 400 units, in file order. -/
def unitPrimes : List (List ℕ) := [
  {unit_lists}]

theorem units_covered :
    unitPrimes.all (fun u => u.all fun q => profilePrimes.any fun p => p.1 == q) = true := by
  decide +kernel

theorem units_count : unitPrimes.length = 400 := by decide +kernel

end RomanoffProfile.Cert

#print axioms RomanoffProfile.Cert.base_primes_spec
#print axioms RomanoffProfile.Cert.base_lcm
#print axioms RomanoffProfile.Cert.profile_primes_spec
#print axioms RomanoffProfile.Cert.units_covered
""")
print(len(base), "base;", len(ents), "profile primes;", len(chunks), "chunks of", CHUNK, "; max q", max(prof))
