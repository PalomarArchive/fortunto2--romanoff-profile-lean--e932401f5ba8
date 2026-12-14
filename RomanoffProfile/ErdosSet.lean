module

public import RomanoffProfile.Reduction
public import RomanoffProfile.ErdosSet.Sum

@[expose] public section

/-!
# An explicit density bound from Erdős' covering set

Erdős' obstruction bound (`erdos_obstruction_aux`) with `P = {3, 5, 7, 13, 17, 241}`, `T = 24`:
the upper density of the odd `p + 2^k` is at most `(1/M) Σ_{a mod M} min(1/2, κ ν(a))`,
`M = 5592405`. The histogram of `ν` is kernel-checked (`ErdosSet.card_nu_eq`); with
`log 2 > 0.6931471803` the average is `≤ 0.49244 < 0.4925`.
-/

namespace RomanoffProfile

namespace ErdosSet

open Finset

lemma prod_Pset : ∏ q ∈ Pset, q = 5592405 := by decide

lemma Pset_prime : ∀ q ∈ Pset, q.Prime ∧ q ≠ 2 := by
  simp only [Pset, Finset.mem_insert, Finset.mem_singleton]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

lemma coprime_iff (n : ℕ) : n.Coprime 5592405 ↔ ∀ q ∈ Pset, ¬ q ∣ n := by
  rw [← prod_Pset, Nat.coprime_prod_right_iff]
  refine forall₂_congr fun q hq => ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (Pset_prime q hq).1]

lemma dvd_val_iff {q : ℕ} (hq : q ∣ 5592405) (a : ZMod 5592405) (r : ℕ) :
    q ∣ (a - 2 ^ r).val ↔ a.val % q = 2 ^ r % q := by
  have h1 : ((a - 2 ^ r).val : ZMod q) = (a.val : ZMod q) - ((2 ^ r : ℕ) : ZMod q) := by
    have h := map_sub (ZMod.castHom hq (ZMod q)) a (2 ^ r)
    rw [map_pow, map_ofNat, ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val,
      ZMod.cast_eq_val] at h
    rw [h]; push_cast; rfl
  rw [← ZMod.natCast_eq_zero_iff, h1, sub_eq_zero, ZMod.natCast_eq_natCast_iff']

lemma isUnit_iff (a : ZMod 5592405) (r : ℕ) :
    IsUnit (a - 2 ^ r) ↔ ∀ q ∈ Pset, a.val % q ≠ 2 ^ r % q := by
  rw [← ZMod.natCast_zmod_val (a - 2 ^ r), ZMod.isUnit_iff_coprime, coprime_iff]
  refine forall₂_congr fun q hq => ?_
  have hd : q ∣ 5592405 := by rw [← prod_Pset]; exact Finset.dvd_prod_of_mem _ hq
  rw [dvd_val_iff hd]

/-- `filter_congr` with the decidability instances as explicit arguments, so that they are
unified with the goal's instead of synthesized (synthesis would pick a `Fintype`-based instance
for `IsUnit` in `ZMod 5592405`, whose defeq check against the classical one does not finish). -/
lemma card_filter_congr {s : Finset ℕ} {p q : ℕ → Prop} (hp : DecidablePred p)
    (hq : DecidablePred q) (h : ∀ x ∈ s, p x ↔ q x) :
    #(@Finset.filter _ p hp s) = #(@Finset.filter _ q hq s) := by
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun hx => ⟨hx.1, (h x hx.1).1 hx.2⟩, fun hx => ⟨hx.1, (h x hx.1).2 hx.2⟩⟩

lemma nu_eq (a : ZMod 5592405) : nu 5592405 24 a = nuN a.val := by
  unfold nu nuN
  exact card_filter_congr _ _ fun r _ => isUnit_iff a r

lemma sum_zmod (f : ℕ → ℝ) :
    ∑ a : ZMod 5592405, f (nu 5592405 24 a) = ∑ x ∈ range 5592405, f (nuN x) := by
  simp only [nu_eq]
  exact Fin.sum_univ_eq_sum_range (fun x => f (nuN x)) 5592405

/-- Rational upper bound for `κ`, from `log 2 > 0.6931471803`. -/
noncomputable def kappaUp : ℝ := 372827 / 147456 / (24 * (6931471803 / 10 ^ 10))

lemma kappa_le : kappa Pset 24 ≤ kappaUp := by
  have hlog := Real.log_two_gt_d9
  have hprod : ∏ q ∈ Pset, ((q : ℝ) / (q - 1)) = 372827 / 147456 := by
    simp [Pset, Finset.prod_insert]; norm_num
  rw [kappa, hprod, kappaUp]
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  push_cast
  norm_num at hlog ⊢
  linarith

/-- Upper bound for `min (1/2) (κ k)`: `κ_up k` for `k ≤ 3`, else `1/2`. -/
noncomputable def gUp (k : ℕ) : ℝ := if k ≤ 3 then kappaUp * k else 1 / 2

lemma S_le : (∑ a : ZMod 5592405, erdosPhi (kappa Pset 24) (nu 5592405 24 a)) /
    (5592405 : ℕ) ≤ 4925 / 10000 := by
  rw [sum_zmod (fun k => erdosPhi (kappa Pset 24) k),
    sum_fiber_nu (fun k : ℕ => erdosPhi (kappa Pset 24) k)]
  have hc : ∀ k ∈ range 25, #{x ∈ range 5592405 | nuN x = k} • erdosPhi (kappa Pset 24) k ≤
      (hist k : ℝ) * gUp k := by
    intro k hk
    rw [card_nu_eq k (Finset.mem_range.1 hk), nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold erdosPhi gUp
    split_ifs
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right kappa_le (Nat.cast_nonneg _))
    · exact min_le_left _ _
  calc (∑ k ∈ range 25, #{x ∈ range 5592405 | nuN x = k} • erdosPhi (kappa Pset 24) k) /
        ((5592405 : ℕ) : ℝ) ≤ (∑ k ∈ range 25, (hist k : ℝ) * gUp k) / ((5592405 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hc) (Nat.cast_nonneg _)
    _ ≤ 4925 / 10000 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hist, gUp, kappaUp]
      norm_num

end ErdosSet

/-- **Erdős' covering set `{3, 5, 7, 13, 17, 241}`**: the odd integers of the form `p + 2^k`
have upper density at most `0.4925`. -/
theorem erdos_set_upper_density' (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        (4925 / 10000 + ε) * N := by
  have hT : ∀ q ∈ ErdosSet.Pset, 2 ^ 24 ≡ 1 [MOD q] := by decide
  have h := erdos_obstruction_aux ErdosSet.Pset ErdosSet.Pset_prime 24 (by norm_num) hT (ε / 2)
    (by positivity) 5592405 ErdosSet.prod_Pset.symm
  filter_upwards [h] with N hN
  refine hN.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N))
  have := ErdosSet.S_le
  linarith

end RomanoffProfile
