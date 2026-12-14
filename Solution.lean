module

public import RomanoffProfile.Main
public import RomanoffProfile.Covering
public import RomanoffProfile.Reduction
public import RomanoffProfile.ErdosSet
public import RomanoffProfile.Link

@[expose] public section

/-!
# Proved solution

Comparator checks that each declaration below has exactly the statement of its counterpart in
`Challenge.lean`, that the definitions agree, and that only the standard axioms are used.
-/

namespace RomanoffProfile

open Finset

theorem exact_le_profile_le_jensen {T n : ℕ} (h4 : 4 ∣ T) (D : Fin n → ℕ) [∀ u, NeZero (D u)]
    (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T)) (E : ∀ u, Finset (ZMod (D u))) (φ : ℝ → ℝ)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) :
    exactAvg D hD R E φ ≤ profileAvg h4 D R E φ ∧
      profileAvg h4 D R E φ ≤ jensenBound D R E φ :=
  exact_le_profile_le_jensen' h4 D hD R E φ hφ

theorem exact_le_profile_le_jensen_erdos {T n : ℕ} (h4 : 4 ∣ T) (D : Fin n → ℕ)
    [∀ u, NeZero (D u)] (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T))
    (E : ∀ u, Finset (ZMod (D u))) (κ : ℝ) :
    exactAvg D hD R E (erdosPhi κ) ≤ profileAvg h4 D R E (erdosPhi κ) ∧
      profileAvg h4 D R E (erdosPhi κ) ≤ jensenBound D R E (erdosPhi κ) :=
  exact_le_profile_le_jensen_erdos' h4 D hD R E κ

theorem erdos_obstruction (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (T : ℕ) (hT0 : 0 < T)
    (hT : ∀ q ∈ P, 2 ^ T ≡ 1 [MOD q]) (ε : ℝ) (hε : 0 < ε) [NeZero (∏ q ∈ P, q)] :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        ((∑ a : ZMod (∏ q ∈ P, q), erdosPhi (kappa P T) (nu (∏ q ∈ P, q) T a)) /
            (∏ q ∈ P, q : ℕ) + ε) * N :=
  erdos_obstruction' P hP T hT0 hT ε hε

theorem erdos_progression (n : ℕ) (hn : n ≡ 7629217 [MOD 11184810]) : ¬ IsPrimeAddPow2 n :=
  erdos_progression' n hn

theorem erdos_upper_density (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        (1 / 2 - 1 / 11184810 + ε) * N :=
  erdos_upper_density' ε hε

theorem erdos_set_upper_density (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        (4925 / 10000 + ε) * N :=
  erdos_set_upper_density' ε hε

theorem link_eq {n : ℕ} (Mb T : ℕ) [NeZero Mb] [NeZero T] (q D : Fin n → ℕ) [∀ u, NeZero (D u)]
    (hD : ∀ u, D u ∣ T) (hq : ∀ u, (q u).Prime) (hinj : Function.Injective q)
    (hord : ∀ u, orderOf (2 : ZMod (q u)) = D u) (hcop : ∀ u, Nat.Coprime Mb (q u))
    (M : ℕ) [NeZero M] (hM : M = Mb * ∏ u, q u) (φ : ℝ → ℝ) :
    (∑ a : ZMod M, φ (nu M T a)) / M =
      (∑ b : ZMod Mb, ∑ e : Fin n → Bool,
        mixW q D e * exactAvg D hD (baseR Mb T b) (unitE D e) φ) / Mb :=
  by apply link_eq' <;> assumption

theorem link_chain {n : ℕ} (Mb T : ℕ) [NeZero Mb] [NeZero T] (h4 : 4 ∣ T) (q D : Fin n → ℕ)
    [∀ u, NeZero (D u)] (hD : ∀ u, D u ∣ T) (hq : ∀ u, (q u).Prime)
    (hDq : ∀ u, D u ≤ q u) (φ : ℝ → ℝ) (hφ : ConcaveOn ℝ (Set.Ici 0) φ) :
    (∑ b : ZMod Mb, ∑ e : Fin n → Bool,
        mixW q D e * exactAvg D hD (baseR Mb T b) (unitE D e) φ) / Mb ≤
      (∑ b : ZMod Mb, ∑ e : Fin n → Bool,
        mixW q D e * profileAvg h4 D (baseR Mb T b) (unitE D e) φ) / Mb ∧
    (∑ b : ZMod Mb, ∑ e : Fin n → Bool,
        mixW q D e * profileAvg h4 D (baseR Mb T b) (unitE D e) φ) / Mb ≤
      (∑ b : ZMod Mb, φ (#(baseR Mb T b) * ∏ u, (1 - 1 / (q u : ℝ)))) / Mb :=
  by apply link_chain' <;> assumption

theorem erdos_profile_pipeline {n : ℕ} (Pb : Finset ℕ) (hPb : ∀ p ∈ Pb, p.Prime ∧ p ≠ 2)
    (T : ℕ) [NeZero T] (h4 : 4 ∣ T) (hTb : ∀ p ∈ Pb, 2 ^ T ≡ 1 [MOD p]) (q D : Fin n → ℕ)
    [∀ u, NeZero (D u)] (hD : ∀ u, D u ∣ T) (hq : ∀ u, (q u).Prime)
    (hinj : Function.Injective q) (hord : ∀ u, orderOf (2 : ZMod (q u)) = D u)
    (hqb : ∀ u, q u ∉ Pb) [NeZero (∏ p ∈ Pb, p)] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        ((∑ b : ZMod (∏ p ∈ Pb, p), ∑ e : Fin n → Bool, mixW q D e *
            profileAvg h4 D (baseR (∏ p ∈ Pb, p) T b) (unitE D e)
              (erdosPhi (kappa (Pb ∪ Finset.univ.image q) T))) / (∏ p ∈ Pb, p : ℕ) + ε) * N :=
  by apply erdos_profile_pipeline' <;> assumption

end RomanoffProfile
