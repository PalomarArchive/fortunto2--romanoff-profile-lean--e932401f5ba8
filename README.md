# Upper density of the integers p + 2ᵏ in Lean 4: the covering-obstruction bound, its shift model, and exact base-profile averaging

**In one line:** the Erdős–Habsieger–Roblot covering-obstruction upper-density bound for the integers
p + 2ᵏ in Lean, its exact reduction to the shift model used by the C₄₅ certificates, and the exact
base-profile averaging lemma. It contains the covering-obstruction bound for
any finite set of odd primes (proved via Mathlib's prime number theorem in arithmetic progressions)
and an exact reduction of that bound to the shift model in which the certificates are evaluated. The
exact base-profile averaging step used in that model is proved too. One instance is evaluated to the
end by the Lean kernel: the upper density of the odd p + 2ᵏ is at most 0.4925. The lower-density side
(Romanov's theorem) is a separate registry entry, PALOMAR-2026-10-22-000002 (Hubbard; "Romanov" there
and "Romanoff" here are the same author). Hubbard also formalizes Erdős' complementary density result
using a narrower progression; the compared statements differ.

Romanoff (1934) proved that the integers p + 2ᵏ (p prime, k ≥ 0) have positive lower density. Erdős
(1950) showed by covering congruences that a positive proportion of the odd integers are not of this
form. Tao's [optimization-constants table](https://github.com/teorth/optimizationproblems/blob/e66ebee7a819bf0864d90ec8b5718833cee1c5a2/constants/45a.md) (45a)
defines C₄₅ as the asymptotic density, if it exists, of the odd integers of this form, measured among
all positive integers. Its upper bounds (Habsieger–Roblot 2006: 0.490941, and later computer
certificates) rest on the covering-obstruction bound, evaluated in a shift model: the primes split
into a base, whose survivor set is computed exactly, and units whose effect is averaged.

## What is proved (the compared theorems, `Challenge.lean`)

Write A(N) = #{odd n ≤ N : n = p + 2ᵏ, p prime, k ≥ 0}. Mathlib has no upper density, so density
bounds are stated in the equivalent form "for every ε > 0, eventually A(N) ≤ (bound + ε)·N".

1. **The covering-obstruction bound** (`erdos_obstruction`). Let P be a finite set of odd primes,
   M = ∏P, and T a positive integer with 2ᵀ ≡ 1 (mod q) for every q ∈ P. For a mod M let ν(a) be the
   number of r mod T with a − 2ʳ a unit mod M, and κ = (∏ q/(q−1)) / (T log 2). Then for every ε > 0,
   eventually A(N) ≤ ((1/M) Σ_{a mod M} min(1/2, κ ν(a)) + ε)·N.
   The proof uses Mathlib's prime number theorem in arithmetic progressions
   (`Nat.isEquivalent_card_prime_modEq`). Erdős (1950) gave the covering argument; the explicit
   averaged inequality with κ is the form of Habsieger–Roblot (2006), used by all later computed
   bounds. The bound is 1/2 for small P such as {3} or {3, 5} and bites when P covers.
2. **Erdős' covering progression** (`erdos_progression`, `erdos_upper_density`). With Erdős' covering
   set {3, 5, 7, 13, 17, 241} and modulus 11184810 = 2·3·5·7·13·17·241: no integer
   n ≡ 7629217 (mod 11184810) is a prime plus a power of two (every k ≥ 0, including the case
   p ∈ the covering set; the residue is checked here directly). Hence for every ε > 0, eventually
   A(N) ≤ (1/2 − 1/11184810 + ε)·N.
3. **An explicit bound** (`erdos_set_upper_density`). Step 1 for Erdős' covering set with T = 24.
   The kernel checks the exact survivor histogram (the distribution of ν over all 5,592,405 classes
   a mod M) via the Chinese remainder theorem. For s exponents surviving the first five primes,
   exactly s residues mod 241 remove one survivor each. Summing this last prime analytically
   and sharing repeated masks leaves 5,148 evaluations in 11 chunks checked by `decide +kernel`.
   The kernel also checks a rigorous upper bound for the right side using Mathlib's
   log 2 > 0.6931471803. The obstruction expression is approximately 0.4924345; the compared theorem
   proves: for every ε > 0, eventually A(N) ≤ (0.4925 + ε)·N.
4. **Exact base-profile averaging in the shift model** (`exact_le_profile_le_jensen`, and `…_erdos`
   for φ(x) = min(1/2, κx)). A base survivor set R ⊆ ℤ/T and units u of order D_u ∣ T that kill the
   classes r with r − t_u ∈ E_u for independent uniform shifts t_u ∈ ℤ/D_u. With g_u = gcd(D_u, 4),
   P_s the base survivors in class s mod 4 and V_u(s, c) = 1 − (g_u/D_u)·#{x ∈ E_u : x ≡ s − c (mod g_u)},
   for every 4 ∣ T, every finite R and family of units, and every φ concave on [0, ∞):

   ```
     𝔼_t φ(#{r ∈ R : r − t_u ∉ E_u for all u})     exact average over all shifts
   ≤ 𝔼_c φ(Σ_s P_s ∏_u V_u(s, c_u))                exact-profile bound, c_u ∈ ℤ/g_u
   ≤ φ(|R| · ∏_u (1 − |E_u|/D_u))                   plain Jensen (mean-factor) bound
   ```

   This is the inner averaging step of the numerical certificate
   [romanoff-c45 v1.2.0](https://github.com/fortunto2/romanoff-c45/releases/tag/v1.2.0) (which claims
   C₄₅ < 0.48926165, [Tao PR #785](https://github.com/teorth/optimizationproblems/pull/785); not formally verified), which applies it to 400 selected units.
5. **The link** (`link_eq`, `link_chain`, `erdos_profile_pipeline`). Split P into base primes Pb
   (Mb = ∏Pb) and unit primes q_u with D_u = ord_{q_u}(2). By the Chinese remainder theorem, a unit
   residue x mod q_u either is not a power of 2 (q_u − D_u residues; it kills nothing) or equals 2ᵗ
   for exactly one t mod D_u (it kills the class r ≡ t). So the obstruction average of step 1 is
   *exactly* a mixture of shift models: with R(b) = {r : b − 2ʳ a unit mod Mb}, units active
   independently with probability D_u/q_u and E_u = {0} if active, ∅ if not,

   ```
   (1/M) Σ_{a mod M} φ(ν(a)) = (1/Mb) Σ_{b mod Mb} Σ_e w(e) · 𝔼_t φ(survivors)     (link_eq, any φ)
                             ≤ (1/Mb) Σ_b Σ_e w(e) · [exact-profile bound]          (link_chain, φ concave)
                             ≤ (1/Mb) Σ_b φ(|R(b)| · ∏_u (1 − 1/q_u))
   ```

   and `erdos_profile_pipeline` states the density bound A(N) ≤ (mixture of exact-profile bounds + ε)·N.
   This formalizes the single-prime reduction underlying the certificates; their grouped units, cell
   aggregation and numerical evaluation require additional arguments outside this formalization.
   Hypotheses: the CRT identity `link_eq` allows any positive Mb and T, with distinct unit primes
   coprime to Mb and orders D_u = ord_{q_u}(2) dividing T; the averaging inequalities additionally need
   4 ∣ T and φ concave; `link_chain` on its own needs only prime q_u and positive D_u ≤ q_u dividing T.
   The hypotheses are satisfiable, e.g. Pb = {3, 5}, units q = 7, 13, 17, 241 (D = 3, 12, 8, 24), T = 24: both sides of `link_eq` are
   0.492434525 there, the instance of step 3 (`scripts/link_check.py`).

0.4925 is not a competitive value: Habsieger–Roblot (0.490941) and the computed certificates (about
0.4893) are stronger. Step 3 is an end-to-end, kernel-checked instance, not a new bound.

Comparator checks that `Solution.lean` proves exactly these statements with the definitions of
`Challenge.lean`, using only `propext`, `Quot.sound` and `Classical.choice`, in Lean's kernel and in
the independent kernels con-ron and nanoda.

Also kernel-checked here, not compared (`RomanoffProfile/Certificate*.lean`): primality and the
multiplicative order of 2 for the certificate's 24 base primes (lcm of the orders = 65520) and its
749 exact-profile unit primes (up to 525,313), by `decide +kernel`, about one minute.

## What is not formalized

- The numerical evaluation of any record certificate (for v1.2.0: 1,088,673 base cells, 17,792
  units, outward-rounded floating point, 0.48926165), and the cell aggregation and unit grouping
  (clusters, coupled primes) it uses beyond single-prime units. This entry proves no C₄₅ bound below
  0.4925.

## Build

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh    # Palomar's local Comparator check
```
Lean `v4.36.0`, Mathlib `v4.36.0` (pinned in `lake-manifest.json`). Built on one commodity Linux
machine (16 threads). `python3 scripts/erdos_set_data.py` checks the optimized histogram
against all 175,500 original mask combinations. Use `--write` to regenerate the chunks and table.
`scripts/brute_statement.py` checks the step-4 statement in exact rationals on 400 random small
configurations; `scripts/link_check.py` checks step 5 numerically on a small case (both sides
0.492434525).

## Credits and AI use

Statements and proofs were produced by AI agents under the direction of Rustam Salavatov, who is
responsible for them: Claude Opus 5.5 (the reduction of step 1, the explicit bound, the averaging
lemma, the statements of step 5), Claude Sonnet 5.5 (the covering progression) and OpenAI GPT-6.3
(the proofs of step 5). A Claude agent and OpenAI models reviewed the submission as editors. No human
mathematician outside the project has reviewed it. Mathematical sources: Romanoff (1934), Erdős
(1950), Habsieger–Roblot (2006); the averaging steps of D. N. Niedbala Giraudin
([Hexagon 2611.00570v1](https://hexagonmath.org/2611.00570v1)) and A. LaVerdi; the certificate
romanoff-c45 v1.2.0. Licence: Apache-2.0.
