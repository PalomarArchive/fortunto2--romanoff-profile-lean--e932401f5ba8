module

public import Mathlib

@[expose] public section

/-!
# Upper density of the integers `p + 2^k`: the covering-obstruction bound, its shift model, and exact base-profile averaging

Romanoff (1934) proved that the integers `p + 2^k` (`p` prime, `k ≥ 0`) have positive lower
density; Erdős (1950) showed by covering congruences that a positive proportion of the odd integers
are not of this form. Tao's optimization-constants table (45a) defines `C₄₅` as the asymptotic
density, if it exists, of the odd integers of this form, measured among all positive integers. Its
upper bounds (Habsieger–Roblot 2006 and later computer certificates) rest on the covering-obstruction
bound and are evaluated in a *shift model*: the primes split into a base, whose survivor set is
computed exactly, and units whose effect is averaged.

Statements (numbered as in the README):
(1) the covering-obstruction bound for any finite set of odd primes (`erdos_obstruction`);
(2) Erdős' covering progression and the density bound `1/2 - 1/11184810` (`erdos_progression`,
`erdos_upper_density`);
(3) the explicit bound `0.4925` from (1) for Erdős' covering set, kernel-evaluated
(`erdos_set_upper_density`);
(4) the exact base-profile averaging lemma in the shift model (`exact_le_profile_le_jensen`,
`exact_le_profile_le_jensen_erdos`), which comes first in the file because its definitions do;
(5) the link: the obstruction average of (1) equals a mixture of shift models (`link_eq`), hence is
bounded by the mixture of profile bounds and by the Jensen bound (`link_chain`), and the density
bound in that form (`erdos_profile_pipeline`).

Mathlib has no upper density; density bounds are stated as "for every `ε > 0`, eventually
`count(N) ≤ (bound + ε) N`", with `count(N)` the number of odd `n ≤ N` of the form `p + 2^k`.
-/

namespace RomanoffProfile

open Finset

/-- Reduction of residues modulo `T` to residues modulo a divisor `D` of `T`. -/
abbrev red {T D : ℕ} (h : D ∣ T) : ZMod T →+* ZMod D := ZMod.castHom h (ZMod D)

/-- `gcd(D, 4)` is never zero. -/
instance gcd_four_neZero (D : ℕ) : NeZero (Nat.gcd D 4) :=
  ⟨by simp [Nat.gcd_eq_zero_iff]⟩

-- AI-NOTE: survivors/survivalFactor are used with D u ≠ 0, enforced by `NeZero` in the theorems.
/-- Number of base survivors `r ∈ R` that survive every unit, for unit shifts `t`:
unit `u` kills `r` when `(r mod D u) - t u ∈ E u`. -/
def survivors {T n : ℕ} (D : Fin n → ℕ) (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T))
    (E : ∀ u, Finset (ZMod (D u))) (t : ∀ u, ZMod (D u)) : ℕ :=
  #{r ∈ R | ∀ u, red (hD u) r - t u ∉ E u}

/-- Exact average of `φ (survivors)` over all unit shifts, uniform on `∏ u, ℤ/(D u)`. -/
noncomputable def exactAvg {T n : ℕ} (D : Fin n → ℕ) [∀ u, NeZero (D u)] (hD : ∀ u, D u ∣ T)
    (R : Finset (ZMod T)) (E : ∀ u, Finset (ZMod (D u))) (φ : ℝ → ℝ) : ℝ :=
  (∑ t : (∀ u, ZMod (D u)), φ (survivors D hD R E t)) / ∏ u, (D u : ℝ)

/-- Base profile: the number of base survivors in the class `s` modulo 4. -/
def profile {T : ℕ} (h4 : 4 ∣ T) (R : Finset (ZMod T)) (s : ZMod 4) : ℕ :=
  #{r ∈ R | red h4 r = s}

/-- Survival factor of a unit of order `D` with killed set `E`, for base class `s` modulo 4,
when its shift is fixed modulo `g = gcd(D, 4)` to `c`:
`1 - (g / D) · #{x ∈ E | x ≡ s - c (mod g)}`. -/
noncomputable def survivalFactor (D : ℕ) (E : Finset (ZMod D)) (s : ZMod 4)
    (c : ZMod (Nat.gcd D 4)) : ℝ :=
  1 - ((Nat.gcd D 4 : ℝ) / D) *
    #{x ∈ E | red (Nat.gcd_dvd_left D 4) x = red (Nat.gcd_dvd_right D 4) s - c}

/-- The exact-profile bound: average over the shifts modulo `gcd(D u, 4)` of
`φ (∑ s mod 4, profile s · ∏ u, survivalFactor u s (c u))`. -/
noncomputable def profileAvg {T n : ℕ} (h4 : 4 ∣ T) (D : Fin n → ℕ) (R : Finset (ZMod T))
    (E : ∀ u, Finset (ZMod (D u))) (φ : ℝ → ℝ) : ℝ :=
  (∑ c : (∀ u, ZMod (Nat.gcd (D u) 4)),
      φ (∑ s : ZMod 4, (profile h4 R s : ℝ) * ∏ u, survivalFactor (D u) (E u) s (c u))) /
    ∏ u, (Nat.gcd (D u) 4 : ℝ)

/-- The plain Jensen bound: every unit replaced by its mean survival factor `1 - |E u| / D u`. -/
noncomputable def jensenBound {T n : ℕ} (D : Fin n → ℕ) (R : Finset (ZMod T))
    (E : ∀ u, Finset (ZMod (D u))) (φ : ℝ → ℝ) : ℝ :=
  φ (#R * ∏ u, (1 - (#(E u) : ℝ) / D u))

/-- **Main theorem.** For any concave `φ` on `[0, ∞)`, keeping each unit's shift exact modulo
`gcd(D u, 4)` against the base profile modulo 4 gives a bound between the exact average and
the plain Jensen bound.
This is a statement about arbitrary finite data; `link_chain` and `erdos_profile_pipeline` apply it
to Romanoff's covering data. -/
theorem exact_le_profile_le_jensen {T n : ℕ} (h4 : 4 ∣ T) (D : Fin n → ℕ) [∀ u, NeZero (D u)]
    (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T)) (E : ∀ u, Finset (ZMod (D u))) (φ : ℝ → ℝ)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) :
    exactAvg D hD R E φ ≤ profileAvg h4 D R E φ ∧
      profileAvg h4 D R E φ ≤ jensenBound D R E φ := by
  sorry

/-- The capped linear function in the averaged obstruction inequality, `φ(x) = min(1/2, κ x)`. -/
noncomputable def erdosPhi (κ : ℝ) (x : ℝ) : ℝ := min (1 / 2) (κ * x)

/-- The main theorem for `φ(x) = min(1/2, κ x)` (any real `κ`). -/
theorem exact_le_profile_le_jensen_erdos {T n : ℕ} (h4 : 4 ∣ T) (D : Fin n → ℕ)
    [∀ u, NeZero (D u)] (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T))
    (E : ∀ u, Finset (ZMod (D u))) (κ : ℝ) :
    exactAvg D hD R E (erdosPhi κ) ≤ profileAvg h4 D R E (erdosPhi κ) ∧
      profileAvg h4 D R E (erdosPhi κ) ≤ jensenBound D R E (erdosPhi κ) := by
  sorry

/-- `n` is a prime plus a power of two (`k ≥ 0`). -/
def IsPrimeAddPow2 (n : ℕ) : Prop := ∃ p k : ℕ, p.Prime ∧ n = p + 2 ^ k

open Classical in
/-- Number of `0 ≤ r < T` with `a - 2^r` a unit modulo `M`. For positive `T` and squarefree positive
`M`, if `2^T ≡ 1` modulo every prime divisor of `M`, this counts exponent classes modulo `T`. -/
noncomputable def nu (M T : ℕ) (a : ZMod M) : ℕ := #{r ∈ Finset.range T | IsUnit (a - 2 ^ r)}

/-- The coefficient in the Habsieger–Roblot obstruction inequality,
`κ = (∏_{q ∈ P} q/(q-1)) / (T log 2)`. -/
noncomputable def kappa (P : Finset ℕ) (T : ℕ) : ℝ :=
  (∏ q ∈ P, (q : ℝ) / (q - 1)) / (T * Real.log 2)

/-- **The covering-obstruction bound.** For a finite set `P` of odd primes and a positive period `T` with
`2^T ≡ 1 (mod q)` for all `q ∈ P`, the odd `n ≤ N` of the form `p + 2^k` number at most
`((1/M) Σ_{a mod M} min(1/2, κ ν(a)) + ε) N` for all large `N`, where `M = ∏ P`, so the upper
density of the odd integers of this form is at most `(1/M) Σ_a min(1/2, κ ν(a))`. The instance
`NeZero (∏ P)` is an artefact of `Fintype (ZMod M)`, implied by `hP`; it is not an extra
assumption. The bound is at most `1/2` by
construction and equals `1/2` for `P = ∅, {3}, {3, 5}` (computed by the author, `scripts/obstruction_rhs.py`; not part of
the compared statements); it is below `1/2` only when some class has
`κ ν(a) < 1/2`, as for Erdős' covering set `{3, 5, 7, 13, 17, 241}` with `T = 24`. -/
theorem erdos_obstruction (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (T : ℕ) (hT0 : 0 < T)
    (hT : ∀ q ∈ P, 2 ^ T ≡ 1 [MOD q]) (ε : ℝ) (hε : 0 < ε) [NeZero (∏ q ∈ P, q)] :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        ((∑ a : ZMod (∏ q ∈ P, q), erdosPhi (kappa P T) (nu (∏ q ∈ P, q) T a)) /
            (∏ q ∈ P, q : ℕ) + ε) * N := by
  sorry

/-- Erdős-type covering progression (Erdős' covering set `{3, 5, 7, 13, 17, 241}`, 1950; the
residue is checked here directly): no integer `n ≡ 7629217 (mod 11184810)` is a prime plus a power of two. -/
theorem erdos_progression (n : ℕ) (hn : n ≡ 7629217 [MOD 11184810]) : ¬ IsPrimeAddPow2 n := by
  sorry

/-- Hence the upper density of the odd integers of the form `p + 2^k` is at most
`1/2 - 1/11184810`. -/
theorem erdos_upper_density (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        (1 / 2 - 1 / 11184810 + ε) * N := by
  sorry

/-- **An explicit bound.** The covering-obstruction bound for Erdős' covering set
`{3, 5, 7, 13, 17, 241}` with `T = 24`; the proof checks the exact distribution of `ν` over all
5,592,405 classes in the kernel and bounds `log 2` from below (the right side is about `0.4924345`):
the upper density of the odd integers of the form `p + 2^k` is at most `0.4925`. -/
theorem erdos_set_upper_density (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        (4925 / 10000 + ε) * N := by
  sorry

/-! ## The link: covering data → shift model → profile bound -/

open Classical in
/-- Base survivors: exponent classes `r mod T` with `b - 2^r` a unit modulo `Mb`. -/
noncomputable def baseR (Mb T : ℕ) [NeZero T] (b : ZMod Mb) : Finset (ZMod T) :=
  Finset.univ.filter fun r : ZMod T => IsUnit (b - 2 ^ r.val)

/-- Kill sets of the units: `{0}` for an active unit, `∅` for an inactive one. -/
def unitE {n : ℕ} (D : Fin n → ℕ) (e : Fin n → Bool) (u : Fin n) : Finset (ZMod (D u)) :=
  if e u then {0} else ∅

/-- Mixture weight of the activity pattern `e`: unit `u` is active with probability `D u / q u`. -/
noncomputable def mixW {n : ℕ} (q D : Fin n → ℕ) (e : Fin n → Bool) : ℝ :=
  ∏ u, if e u then (D u : ℝ) / q u else ((q u : ℝ) - D u) / q u

/-- Step 1 → step 3, exactly: the obstruction average over `a mod M` is the mixture over the
activity patterns of the exact shift averages. -/
theorem link_eq {n : ℕ} (Mb T : ℕ) [NeZero Mb] [NeZero T] (q D : Fin n → ℕ) [∀ u, NeZero (D u)]
    (hD : ∀ u, D u ∣ T) (hq : ∀ u, (q u).Prime) (hinj : Function.Injective q)
    (hord : ∀ u, orderOf (2 : ZMod (q u)) = D u) (hcop : ∀ u, Nat.Coprime Mb (q u))
    (M : ℕ) [NeZero M] (hM : M = Mb * ∏ u, q u) (φ : ℝ → ℝ) :
    (∑ a : ZMod M, φ (nu M T a)) / M =
      (∑ b : ZMod Mb, ∑ e : Fin n → Bool,
        mixW q D e * exactAvg D hD (baseR Mb T b) (unitE D e) φ) / Mb := by
  sorry

/-- The mixture of exact shift averages is at most the mixture of exact-profile bounds, which is at
most the Jensen bound with every unit prime replaced by its mean factor `1 - 1 / q`. `φ` is any function concave on `[0, ∞)`; `link_eq` needs no concavity. -/
theorem link_chain {n : ℕ} (Mb T : ℕ) [NeZero Mb] [NeZero T] (h4 : 4 ∣ T) (q D : Fin n → ℕ)
    [∀ u, NeZero (D u)] (hD : ∀ u, D u ∣ T) (hq : ∀ u, (q u).Prime)
    (hDq : ∀ u, D u ≤ q u) (φ : ℝ → ℝ) (hφ : ConcaveOn ℝ (Set.Ici 0) φ) :
    (∑ b : ZMod Mb, ∑ e : Fin n → Bool,
        mixW q D e * exactAvg D hD (baseR Mb T b) (unitE D e) φ) / Mb ≤
      (∑ b : ZMod Mb, ∑ e : Fin n → Bool,
        mixW q D e * profileAvg h4 D (baseR Mb T b) (unitE D e) φ) / Mb ∧
    (∑ b : ZMod Mb, ∑ e : Fin n → Bool,
        mixW q D e * profileAvg h4 D (baseR Mb T b) (unitE D e) φ) / Mb ≤
      (∑ b : ZMod Mb, φ (#(baseR Mb T b) * ∏ u, (1 - 1 / (q u : ℝ)))) / Mb := by
  sorry

/-- **The pipeline.** Erdős' obstruction bound for `P = Pb ∪ {q u}`, rewritten through the
single-prime-unit shift model: the upper density of the odd `p + 2^k` is at most the mixture of exact-profile bounds. -/
theorem erdos_profile_pipeline {n : ℕ} (Pb : Finset ℕ) (hPb : ∀ p ∈ Pb, p.Prime ∧ p ≠ 2)
    (T : ℕ) [NeZero T] (h4 : 4 ∣ T) (hTb : ∀ p ∈ Pb, 2 ^ T ≡ 1 [MOD p]) (q D : Fin n → ℕ)
    [∀ u, NeZero (D u)] (hD : ∀ u, D u ∣ T) (hq : ∀ u, (q u).Prime)
    (hinj : Function.Injective q) (hord : ∀ u, orderOf (2 : ZMod (q u)) = D u)
    (hqb : ∀ u, q u ∉ Pb) [NeZero (∏ p ∈ Pb, p)] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        ((∑ b : ZMod (∏ p ∈ Pb, p), ∑ e : Fin n → Bool, mixW q D e *
            profileAvg h4 D (baseR (∏ p ∈ Pb, p) T b) (unitE D e)
              (erdosPhi (kappa (Pb ∪ Finset.univ.image q) T))) / (∏ p ∈ Pb, p : ℕ) + ε) * N := by
  sorry

end RomanoffProfile
