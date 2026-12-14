module

public import Mathlib
public import RomanoffProfile.Defs

@[expose] public section

/-!
# Erdős (1950): a covering progression with no `p + 2^k`
-/

namespace RomanoffProfile


lemma pow_mod_period (d k : ℕ) (hd1 : 1 < d) (hd : 2 ^ 24 % d = 1) :
    2 ^ k % d = 2 ^ (k % 24) % d := by
  have h : 2 ^ k = (2 ^ 24) ^ (k / 24) * 2 ^ (k % 24) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h, Nat.mul_mod, Nat.pow_mod (2 ^ 24) (k / 24) d, hd, one_pow, Nat.mod_eq_of_lt hd1,
    one_mul, Nat.mod_mod]

lemma cover_table : ∀ r < 24, ∃ q ∈ [3, 5, 7, 13, 17, 241], 7629217 % q = 2 ^ r % q := by
  decide +kernel

lemma exc_table : ∀ s < 24, ∀ q ∈ [3, 5, 7, 13, 17, 241],
    (q + 2 * (2 ^ s % 5592405)) % 11184810 ≠ 7629217 := by
  decide +kernel

/-- the exceptional case `p = q` never lands in the progression. -/
lemma exc (q : ℕ) (hq : q ∈ [3, 5, 7, 13, 17, 241]) (k : ℕ)
    (hn : (q + 2 ^ k) % 11184810 = 7629217) : False := by
  have hq' : q ≤ 241 := by simp at hq; omega
  cases k with
  | zero => rw [pow_zero] at hn; omega
  | succ m =>
    have h1 : 2 ^ m % 5592405 = 2 ^ (m % 24) % 5592405 :=
      pow_mod_period _ _ (by norm_num) (by norm_num)
    have h2 := exc_table (m % 24) (Nat.mod_lt _ (by norm_num)) q hq
    have h3 : 2 ^ m = 5592405 * (2 ^ m / 5592405) + 2 ^ m % 5592405 :=
      (Nat.div_add_mod _ _).symm
    rw [pow_succ] at hn
    generalize 2 ^ m = x at *
    generalize 2 ^ (m % 24) % 5592405 = e at *
    omega

lemma dvd_step (q p k : ℕ) (hqM : q ∣ 11184810) (hq1 : 1 < q) (hq24 : 2 ^ 24 % q = 1)
    (hqa : 7629217 % q = 2 ^ (k % 24) % q) (hn : p + 2 ^ k ≡ 7629217 [MOD 11184810]) :
    q ∣ p := by
  have h1 : p + 2 ^ k ≡ 7629217 [MOD q] := Nat.ModEq.of_dvd hqM hn
  have h2 : 7629217 ≡ 2 ^ k [MOD q] := by
    unfold Nat.ModEq
    rw [hqa, pow_mod_period q k hq1 hq24]
  have h3 : p + 2 ^ k ≡ 0 + 2 ^ k [MOD q] := by rw [zero_add]; exact h1.trans h2
  exact (Nat.modEq_zero_iff_dvd).1 (Nat.ModEq.add_right_cancel' _ h3)

/-- Erdős (1950): no integer `n ≡ 7629217 (mod 11184810)` is a prime plus a power of two. -/
theorem erdos_progression' (n : ℕ) (hn : n ≡ 7629217 [MOD 11184810]) : ¬ IsPrimeAddPow2 n := by
  rintro ⟨p, k, hp, rfl⟩
  obtain ⟨q, hq, hqa⟩ := cover_table (k % 24) (Nat.mod_lt _ (by norm_num))
  have hdvd : q ∣ p ∧ 1 < q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨dvd_step _ p k (by norm_num) (by norm_num) (by norm_num) hqa hn, by norm_num⟩
  obtain ⟨hd, hq1⟩ := hdvd
  have hpq : q = p := ((Nat.dvd_prime hp).1 hd).resolve_left (by omega)
  subst hpq
  exact exc q hq k hn

lemma two_dvd_M : 2 ∣ 11184810 := by norm_num

/-- Upper density of the odd integers of the form `p + 2^k` is at most `1/2 - 1/11184810`. -/
theorem erdos_upper_density' (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        (1 / 2 - 1 / 11184810 + ε) * N := by
  filter_upwards [Filter.eventually_ge_atTop ⌈3 / ε⌉₊] with N hN
  set A : Finset ℕ := (Finset.range (N + 1)).filter (fun n => n ≡ 1 [MOD 2]) with hA
  set B : Finset ℕ := (Finset.range (N + 1)).filter (fun n => n ≡ 7629217 [MOD 11184810])
    with hB
  have hBA : B ⊆ A := by
    intro n hn
    simp only [hA, hB, Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have := Nat.ModEq.of_dvd two_dvd_M hn.2
    exact this.trans (by decide)
  have hsub : ({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ) ⊆ ↑(A \ B) := by
    rintro n ⟨⟨h1, h2⟩, hodd, hpr⟩
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, hA, hB, Finset.mem_filter,
      Finset.mem_range]
    refine ⟨⟨by omega, ?_⟩, fun h => erdos_progression' n h.2 hpr⟩
    have := Nat.odd_iff.1 hodd
    unfold Nat.ModEq
    omega
  have hc : ({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard ≤ (A \ B).card :=
    (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
  have hsd : (A \ B).card + B.card = A.card := by
    rw [Finset.card_sdiff_of_subset hBA]
    have := Finset.card_le_card hBA
    omega
  have hAc : A.card = (N + 1) / 2 + if 1 % 2 < (N + 1) % 2 then 1 else 0 := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_modEq_card (r := 2) (b := N + 1) (by norm_num) 1
  have hBc : B.card = (N + 1) / 11184810 + if 7629217 % 11184810 < (N + 1) % 11184810
      then 1 else 0 := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.count_modEq_card (r := 11184810) (b := N + 1) (by norm_num) 7629217
  have hN' : 3 / ε ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hεN : 3 ≤ ε * N := by rw [div_le_iff₀ hε] at hN'; linarith
  have e1 := Nat.div_add_mod (N + 1) 2
  have e2 := Nat.div_add_mod (N + 1) 11184810
  have e3 := Nat.mod_lt (N + 1) (show 11184810 > 0 by norm_num)
  have e4 : B.card ≥ (N + 1) / 11184810 := by omega
  set h := (N + 1) / 2
  set d := (N + 1) / 11184810
  set r := (N + 1) % 11184810
  set s := (N + 1) % 2
  have hc' : ((A \ B).card : ℝ) + d ≤ h + 1 := by
    have : (A \ B).card + d ≤ h + 1 := by split_ifs at hAc <;> omega
    exact_mod_cast this
  have f1 : (2 : ℝ) * h + s = N + 1 := by exact_mod_cast e1
  have f2 : (11184810 : ℝ) * d + r = N + 1 := by exact_mod_cast e2
  have f3 : (r : ℝ) < 11184810 := by exact_mod_cast e3
  have f4 : (0 : ℝ) ≤ s := by positivity
  have f5 : (0 : ℝ) ≤ r := by positivity
  have hcR : (((({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℕ)) : ℝ)
      ≤ (A \ B).card := by exact_mod_cast hc
  linarith

end RomanoffProfile
