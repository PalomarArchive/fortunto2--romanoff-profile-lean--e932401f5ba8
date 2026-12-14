module

public import Mathlib

@[expose] public section

/-!
# Definitions (identical to `Challenge.lean`; Comparator checks they agree)

Upper bounds for the upper density of the odd integers of the form `p + 2^k` (Romanoff's
constant, `C₄₅` in Tao's optimization-constants repository) are computed from Erdős' covering
argument as an average `𝔼 φ(ν)` of a concave function `φ(x) = min(1/2, κ x)` of the number `ν` of
exponent classes `r mod T` that survive a finite set of primes. The primes split into a *base*,
whose survivor set `R ⊆ ℤ/T` is computed exactly, and further *units* `u`, each of order `D u ∣ T`,
killing the exponent classes `r` with `r - t u ∈ E u` for a shift `t u` that is uniform on
`ℤ/(D u)` and independent of everything else (Giraudin; LaVerdi).

The plain Jensen bound replaces every unit by its mean factor `1 - |E u| / D u` (Jensen's
inequality over all shifts; this is the averaging step of Giraudin's and LaVerdi's certificates).
This file states the finer bound used in the certificate romanoff-c45 v1.2.0 (Salavatov), README
section c45-51-profile: the
shift of each unit is kept exact modulo `g u = gcd(D u, 4)`, and the base survivors are counted
by class modulo 4 (`profile`). Then, for every concave `φ` on `[0, ∞)`,

  exact average over all shifts  ≤  exact-profile bound  ≤  Jensen (Giraudin) bound.

The statement is for arbitrary finite data (any period `T` with `4 ∣ T`, any survivor set `R`,
any finite family of units); in the application `R`, `E` are themselves random and the bound is
applied pointwise and averaged.

Degenerate cases: `T = 0` (`ZMod 0 = ℤ`) and `n = 0` are allowed and harmless; every unit has
`D u ≥ 1` through the `NeZero` instance argument of the theorems (the definitions are meant only
for such data); `φ` is evaluated only at nonnegative reals, so concavity on `[0, ∞)` suffices.
-/

namespace RomanoffProfile

open Finset

/-- Reduction of residues modulo `T` to residues modulo a divisor `D` of `T`. -/
abbrev red {T D : ℕ} (h : D ∣ T) : ZMod T →+* ZMod D := ZMod.castHom h (ZMod D)

/-- `gcd(D, 4)` is never zero. -/
instance gcd_four_neZero (D : ℕ) : NeZero (Nat.gcd D 4) :=
  ⟨by simp [Nat.gcd_eq_zero_iff]⟩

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


/-- The capped linear function in the averaged obstruction inequality, `φ(x) = min(1/2, κ x)`. -/
noncomputable def erdosPhi (κ : ℝ) (x : ℝ) : ℝ := min (1 / 2) (κ * x)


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

end RomanoffProfile
