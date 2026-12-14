module

public import RomanoffProfile.Defs
import all RomanoffProfile.Defs

public section

/-! # Profile bound is at most the Jensen bound

`profileAvg ≤ jensenBound` for every concave `φ` on `[0, ∞)`: Jensen over the shifts modulo
`gcd (D u) 4`, then the mean of each survival factor is `1 - |E u| / D u`. -/

namespace RomanoffProfile

open Finset

/-- Every class modulo `gcd D 4` has exactly `D / gcd D 4` representatives in `ZMod D`. -/
lemma fiber_card (D : ℕ) [NeZero D] (a : ZMod (Nat.gcd D 4)) :
    Nat.gcd D 4 * #{x : ZMod D | red (Nat.gcd_dvd_left D 4) x = a} = D := by
  classical
  have hsurj : Function.Surjective (red (Nat.gcd_dvd_left D 4)) :=
    ZMod.ringHom_surjective _
  have hsum : ∑ b : ZMod (Nat.gcd D 4), #{x : ZMod D | red (Nat.gcd_dvd_left D 4) x = b} = D := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := red (Nat.gcd_dvd_left D 4)) (s := univ)
      (t := univ) (by simp)]
    simp [ZMod.card]
  have hconst : ∀ b : ZMod (Nat.gcd D 4),
      #{x : ZMod D | red (Nat.gcd_dvd_left D 4) x = b} =
        #{x : ZMod D | red (Nat.gcd_dvd_left D 4) x = a} := fun b =>
    AddMonoidHom.card_fiber_eq_of_mem_range (red (Nat.gcd_dvd_left D 4)).toAddMonoidHom
      (hsurj b) (hsurj a)
  have h : ∑ b : ZMod (Nat.gcd D 4), #{x : ZMod D | red (Nat.gcd_dvd_left D 4) x = b} =
      Nat.gcd D 4 * #{x : ZMod D | red (Nat.gcd_dvd_left D 4) x = a} := by
    rw [Finset.sum_congr rfl (fun b _ => hconst b)]
    simp [ZMod.card]
  exact h.symm.trans hsum

lemma survivalFactor_nonneg (D : ℕ) [NeZero D] (E : Finset (ZMod D)) (s : ZMod 4)
    (c : ZMod (Nat.gcd D 4)) : 0 ≤ survivalFactor D E s c := by
  classical
  unfold survivalFactor
  set a := red (Nat.gcd_dvd_right D 4) s - c
  have h1 : #{x ∈ E | red (Nat.gcd_dvd_left D 4) x = a} ≤
      #{x : ZMod D | red (Nat.gcd_dvd_left D 4) x = a} :=
    Finset.card_le_card (fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2)
  have h2 := fiber_card D a
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have h3 : (Nat.gcd D 4 : ℝ) * #{x ∈ E | red (Nat.gcd_dvd_left D 4) x = a} ≤ D := by
    have : Nat.gcd D 4 * #{x ∈ E | red (Nat.gcd_dvd_left D 4) x = a} ≤ D :=
      (Nat.mul_le_mul_left _ h1).trans_eq h2
    exact_mod_cast this
  rw [sub_nonneg, div_mul_eq_mul_div, div_le_one hD]
  exact h3

lemma sum_survivalFactor (D : ℕ) [NeZero D] (E : Finset (ZMod D)) (s : ZMod 4) :
    ∑ c : ZMod (Nat.gcd D 4), survivalFactor D E s c =
      (Nat.gcd D 4 : ℝ) * (1 - (#E : ℝ) / D) := by
  classical
  unfold survivalFactor
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have key : ∑ c : ZMod (Nat.gcd D 4),
      (#{x ∈ E | red (Nat.gcd_dvd_left D 4) x = red (Nat.gcd_dvd_right D 4) s - c} : ℝ) = #E := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x => red (Nat.gcd_dvd_right D 4) s - red (Nat.gcd_dvd_left D 4) x)
      (s := E) (t := univ) (by simp)]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    congr 1
    refine Finset.filter_congr (fun x _ => ?_)
    constructor
    · intro h; rw [h]; ring
    · intro h; rw [← h]; ring
  rw [key]
  simp [ZMod.card]
  ring

lemma sum_profile {T : ℕ} (h4 : 4 ∣ T) (R : Finset (ZMod T)) :
    ∑ s : ZMod 4, (profile h4 R s : ℝ) = #R := by
  classical
  rw [← Nat.cast_sum]
  congr 1
  unfold profile
  rw [← Finset.card_eq_sum_card_fiberwise (f := red h4) (s := R) (t := univ) (by simp)]

theorem erdosPhi_concave (κ : ℝ) : ConcaveOn ℝ (Set.Ici 0) (erdosPhi κ) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [erdosPhi, smul_eq_mul]
  have h1 := min_le_left (1 / 2 : ℝ) (κ * x)
  have h2 := min_le_left (1 / 2 : ℝ) (κ * y)
  have h3 := min_le_right (1 / 2 : ℝ) (κ * x)
  have h4 := min_le_right (1 / 2 : ℝ) (κ * y)
  apply le_min
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left h4 hb]

theorem profileAvg_le_jensenBound {T n : ℕ} (h4 : 4 ∣ T) (D : Fin n → ℕ) [∀ u, NeZero (D u)]
    (R : Finset (ZMod T)) (E : ∀ u, Finset (ZMod (D u))) (φ : ℝ → ℝ)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) :
    profileAvg h4 D R E φ ≤ jensenBound D R E φ := by
  classical
  set N : ℝ := ∏ u, (Nat.gcd (D u) 4 : ℝ) with hN
  have hNpos : 0 < N := Finset.prod_pos (fun u _ => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Nat.gcd (D u) 4)))
  set X : (∀ u, ZMod (Nat.gcd (D u) 4)) → ℝ := fun c =>
    ∑ s : ZMod 4, (profile h4 R s : ℝ) * ∏ u, survivalFactor (D u) (E u) s (c u) with hX
  have hX0 : ∀ c, 0 ≤ X c := fun c =>
    Finset.sum_nonneg (fun s _ => mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg (fun u _ => survivalFactor_nonneg _ _ _ _)))
  have hcard : (Fintype.card (∀ u, ZMod (Nat.gcd (D u) 4)) : ℝ) = N := by
    simp [Fintype.card_pi, ZMod.card, hN]
  have hw : ∑ _c : (∀ u, ZMod (Nat.gcd (D u) 4)), (1 / N) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp
  have hJ := hφ.le_map_sum (t := (univ : Finset (∀ u, ZMod (Nat.gcd (D u) 4))))
    (w := fun _ => 1 / N) (p := X) (fun _ _ => by positivity) hw
    (fun c _ => hX0 c)
  have hL : profileAvg h4 D R E φ = ∑ c, (1 / N) • φ (X c) := by
    unfold profileAvg
    simp only [smul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  -- the mean of X
  have hmean : ∑ c, (1 / N) • X c = #R * ∏ u, (1 - (#(E u) : ℝ) / D u) := by
    simp only [smul_eq_mul]
    rw [← Finset.mul_sum]
    simp only [hX]
    rw [Finset.sum_comm]
    have hprod : ∀ s : ZMod 4, ∑ c : (∀ u, ZMod (Nat.gcd (D u) 4)),
        ∏ u, survivalFactor (D u) (E u) s (c u) =
          N * ∏ u, (1 - (#(E u) : ℝ) / D u) := by
      intro s
      have := Finset.prod_univ_sum (fun u => (Finset.univ : Finset (ZMod (Nat.gcd (D u) 4))))
        (fun u c => survivalFactor (D u) (E u) s c)
      rw [Fintype.piFinset_univ] at this
      rw [← this]
      simp only [sum_survivalFactor]
      rw [Finset.prod_mul_distrib]
    simp only [← Finset.mul_sum, hprod]
    rw [← Finset.sum_mul, sum_profile]
    field_simp
  unfold jensenBound
  rw [hL, ← hmean]
  exact hJ

end RomanoffProfile
