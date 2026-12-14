module

public import Mathlib
public import RomanoffProfile.Defs

@[expose] public section

/-!
# Erdős' obstruction bound (the reduction to residue classes)

Let `P` be a finite set of odd primes, `M = ∏ P`, and `T > 0` with `2^T ≡ 1 (mod q)` for every
`q ∈ P`. Split the odd `n ≤ N` by `a = n mod M`. A representation `n = p + 2^k` has
`k ≤ log₂ N`; if `p ∉ P` then `p` is a unit mod `M`, so `a - 2^k` is a unit. Hence the class
`a` holds at most `min(N/(2M) + 1, Σ_k π(N; M, a - 2^k)) + |P| (log₂ N + 1)` such `n`, and the
prime number theorem in arithmetic progressions turns the sum into `κ ν(a) N / M + o(N)`.
Summing over `a` gives the density bound `(1/M) Σ_a min(1/2, κ ν(a))`.
-/

namespace RomanoffProfile

open Finset Filter Asymptotics

namespace Reduction

open Classical

variable {P : Finset ℕ}

lemma coprime_prod_of_not_mem (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) {p : ℕ} (hp : p.Prime)
    (hpP : p ∉ P) : p.Coprime (∏ q ∈ P, q) :=
  Nat.Coprime.prod_right fun q hq =>
    (Nat.coprime_primes hp (hP q hq).1).2 fun h => hpP (h ▸ hq)

lemma two_coprime_prod (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) : (2 : ℕ).Coprime (∏ q ∈ P, q) :=
  Nat.Coprime.prod_right fun q hq =>
    (Nat.coprime_primes Nat.prime_two (hP q hq).1).2 fun h => (hP q hq).2 h.symm

/-- `∏ P ≠ 0`, as an instance-ready fact. -/
lemma prod_neZero (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) : NeZero (∏ q ∈ P, q) :=
  ⟨Finset.prod_ne_zero_iff.2 fun q hq => (hP q hq).1.ne_zero⟩

lemma two_pow_T (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) {T M : ℕ} (hT : ∀ q ∈ P, 2 ^ T ≡ 1 [MOD q])
    (hM : M = ∏ q ∈ P, q) : (2 : ZMod M) ^ T = 1 := by
  subst hM
  have h1 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
  have hd : (∏ q ∈ P, q) ∣ 2 ^ T - 1 :=
    Finset.prod_primes_dvd _ (fun q hq => (hP q hq).1.prime)
      fun q hq => (Nat.modEq_iff_dvd' h1).1 (hT q hq).symm
  have : ((2 ^ T : ℕ) : ZMod (∏ q ∈ P, q)) = ((1 : ℕ) : ZMod _) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 ((Nat.modEq_iff_dvd' h1).2 hd).symm
  simpa using this

lemma totient_prod (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) :
    ((∏ q ∈ P, q).totient : ℝ) = ∏ q ∈ P, ((q : ℝ) - 1) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hP' : ∀ r ∈ s, r.Prime ∧ r ≠ 2 := fun r hr => hP r (mem_insert_of_mem hr)
    have hqp := (hP q (mem_insert_self q s)).1
    rw [prod_insert hq, prod_insert hq, Nat.totient_mul (coprime_prod_of_not_mem hP' hqp hq),
      Nat.totient_prime hqp, Nat.cast_mul, ih hP', Nat.cast_sub hqp.one_le, Nat.cast_one]

lemma kappa_eq (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (T : ℕ) {M : ℕ} (hM : M = ∏ q ∈ P, q) :
    kappa P T = M / (M.totient * (T * Real.log 2)) := by
  subst hM
  rw [kappa, prod_div_distrib, ← totient_prod hP, ← Nat.cast_prod, div_div]

/-- The odd members of one class mod `M` (with `M` odd): at most `N / (2M) + 1`. -/
lemma class_le_odd {M : ℕ} (hM : Nat.Coprime 2 M) (a : ZMod M) (N : ℕ) :
    #{n ∈ Icc 1 N | (Odd n ∧ IsPrimeAddPow2 n) ∧ (n : ZMod M) = a} ≤ N / (2 * M) + 1 := by
  rw [← card_range (N / (2 * M) + 1)]
  refine card_le_card_of_injOn (fun n => n / (2 * M)) ?_ ?_
  · intro n hn
    rw [mem_coe, mem_filter, mem_Icc] at hn
    rw [mem_coe, mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
  · intro n hn n' hn' h
    rw [mem_coe, mem_filter] at hn hn'
    have hmod : n ≡ n' [MOD 2 * M] := (Nat.modEq_and_modEq_iff_modEq_mul hM).1
      ⟨by rw [Nat.ModEq, Nat.odd_iff.1 hn.2.1.1, Nat.odd_iff.1 hn'.2.1.1],
       (ZMod.natCast_eq_natCast_iff _ _ _).1 (hn.2.2.trans hn'.2.2.symm)⟩
    simp only at h
    rw [← Nat.div_add_mod n (2 * M), ← Nat.div_add_mod n' (2 * M), h,
      show n % (2 * M) = n' % (2 * M) from hmod]

/-- Members of class `a` come from `p ∈ P` or from a prime in a unit class `a - 2^k`. -/
lemma class_le_good (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) {M : ℕ} [NeZero M] (hM : M = ∏ q ∈ P, q)
    (a : ZMod M) (N : ℕ) :
    #{n ∈ Icc 1 N | (Odd n ∧ IsPrimeAddPow2 n) ∧ (n : ZMod M) = a} ≤
      #P * (Nat.log 2 N + 1) + ∑ k ∈ {k ∈ range (Nat.log 2 N + 1) | IsUnit (a - 2 ^ k)},
        #{p ∈ Ioc 0 N | p.Prime ∧ p ≡ (a - 2 ^ k).val [MOD M]} := by
  calc _ ≤ #((P ×ˢ range (Nat.log 2 N + 1)).image (fun x => x.1 + 2 ^ x.2) ∪
          ({k ∈ range (Nat.log 2 N + 1) | IsUnit (a - 2 ^ k)}).biUnion (fun k =>
            ({p ∈ Ioc 0 N | p.Prime ∧ p ≡ (a - 2 ^ k).val [MOD M]}).image (· + 2 ^ k))) := by
        apply card_le_card
        intro n hn
        rw [mem_filter, mem_Icc] at hn
        obtain ⟨⟨_, hN⟩, ⟨-, p, k, hp, rfl⟩, ha⟩ := hn
        have hk : k ≤ Nat.log 2 N :=
          Nat.le_log_of_pow_le (by norm_num) ((Nat.le_add_left _ _).trans hN)
        by_cases hpP : p ∈ P
        · exact mem_union_left _ (mem_image.2 ⟨(p, k), mem_product.2
            ⟨hpP, mem_range.2 (Nat.lt_succ_of_le hk)⟩, rfl⟩)
        · have hb : (p : ZMod M) = a - 2 ^ k := by rw [← ha]; push_cast; ring
          have hu : IsUnit (a - 2 ^ k) := by
            rw [← hb, ZMod.isUnit_iff_coprime, hM]
            exact coprime_prod_of_not_mem hP hp hpP
          refine mem_union_right _ (mem_biUnion.2 ⟨k, mem_filter.2
            ⟨mem_range.2 (Nat.lt_succ_of_le hk), hu⟩, mem_image.2 ⟨p, mem_filter.2
              ⟨mem_Ioc.2 ⟨hp.pos, (Nat.le_add_right _ _).trans hN⟩, hp, ?_⟩, rfl⟩⟩)
          exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by rw [ZMod.natCast_zmod_val, hb])
    _ ≤ _ := by
        refine (card_union_le _ _).trans (add_le_add ?_ ?_)
        · exact card_image_le.trans (by rw [card_product, card_range])
        · exact card_biUnion_le.trans (sum_le_sum fun k _ => card_image_le)

/-- `nu` with the decidability instance available once `NeZero M` is known. -/
lemma nu_eq {M T : ℕ} [NeZero M] (a : ZMod M) :
    nu M T a = #{r ∈ Finset.range T | IsUnit (a - 2 ^ r)} := by
  unfold nu; convert rfl

lemma nu_le {M T : ℕ} [NeZero M] (a : ZMod M) : nu M T a ≤ T := by
  rw [nu_eq]; exact (card_filter_le _ _).trans (card_range T).le

/-- Surviving exponents `k ≤ L` number at most `ν(a) (L / T + 1)`. -/
lemma card_K_le {M T : ℕ} [NeZero M] (hT0 : 0 < T) (a : ZMod M) (h2 : (2 : ZMod M) ^ T = 1) (L : ℕ) :
    #{k ∈ range (L + 1) | IsUnit (a - 2 ^ k)} ≤ nu M T a * (L / T + 1) := by
  rw [nu_eq, ← card_range (L / T + 1), ← card_product]
  refine card_le_card_of_injOn (fun k => (k % T, k / T)) ?_ ?_
  · intro k hk
    rw [mem_coe, mem_filter, mem_range] at hk
    rw [mem_coe, mem_product, mem_filter, mem_range, mem_range]
    exact ⟨⟨Nat.mod_lt _ hT0, by rw [← pow_eq_pow_mod k h2]; exact hk.2⟩,
      Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt_succ hk.1))⟩
  · intro k _ k' _ h
    simp only [Prod.mk.injEq] at h
    rw [← Nat.div_add_mod k T, ← Nat.div_add_mod k' T, h.1, h.2]

/-- Upper half of the prime number theorem in progressions, along the integers. -/
lemma pnt_upper {M : ℕ} [NeZero M] (b : ZMod M) (hb : IsUnit b) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (#{p ∈ Ioc 0 N | p.Prime ∧ p ≡ b.val [MOD M]} : ℝ) ≤
      (1 + δ) * (N / (M.totient * Real.log N)) := by
  have hc : b.val.Coprime M := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hb
  have h := (Nat.isEquivalent_card_prime_modEq hc).isLittleO.bound hδ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  simp only [Nat.floor_natCast, Real.norm_eq_abs, Pi.sub_apply] at hN
  have hv : 0 ≤ (N : ℝ) / (M.totient * Real.log N) :=
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg N))
  rw [abs_of_nonneg hv] at hN
  have := le_abs_self
    ((#{p ∈ Ioc 0 N | p.Prime ∧ p ≡ b.val [MOD M]} : ℝ) - N / (M.totient * Real.log N))
  linarith

/-- `C + C N / log N + C log N = o(N)`. -/
lemma small_terms (C : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, C + C * (N / Real.log N) + C * Real.log N ≤ c * N := by
  obtain ⟨A, hA0, hAc⟩ : ∃ A : ℝ, 0 < A ∧ c * A = 3 * (|C| + 1) :=
    ⟨3 * (|C| + 1) / c, by positivity, by field_simp⟩
  have h1 := Real.isLittleO_log_id_atTop.bound (show 0 < 1 / A by positivity)
  have h2 := Real.tendsto_log_atTop.eventually_ge_atTop A
  have h : ∀ᶠ x : ℝ in atTop, C + C * (x / Real.log x) + C * Real.log x ≤ c * x := by
    filter_upwards [h1, h2, eventually_ge_atTop A] with x h1 h2 h3
    simp only [Real.norm_eq_abs, id] at h1
    have hx : 0 < x := by linarith
    have hl : 0 < Real.log x := by linarith
    rw [abs_of_pos hl, abs_of_pos hx] at h1
    have hy : 0 ≤ x / Real.log x := by positivity
    have hy2 : A * (x / Real.log x) ≤ x := by
      calc A * (x / Real.log x) ≤ Real.log x * (x / Real.log x) :=
            mul_le_mul_of_nonneg_right h2 hy
        _ = x := by field_simp
    have hC1 : C ≤ |C| + 1 := by linarith [le_abs_self C]
    have e2 : C * (x / Real.log x) ≤ (|C| + 1) * (x / Real.log x) :=
      mul_le_mul_of_nonneg_right hC1 hy
    have e3 : C * Real.log x ≤ (|C| + 1) * Real.log x := mul_le_mul_of_nonneg_right hC1 hl.le
    have f1 : c * A ≤ c * x := mul_le_mul_of_nonneg_left h3 hc.le
    have f2 : c * (A * (x / Real.log x)) ≤ c * x := mul_le_mul_of_nonneg_left hy2 hc.le
    have f3 : (c * A) * Real.log x ≤ (c * A) * (1 / A * x) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have f4 : (c * A) * (1 / A * x) = c * x := by field_simp
    rw [hAc] at f1 f3 f4
    nlinarith
  exact tendsto_natCast_atTop_atTop.eventually h

lemma le_min_add {S x y e1 e2 : ℝ} (h1 : S ≤ x + e1) (h2 : S ≤ y + e2) (he1 : 0 ≤ e1)
    (he2 : 0 ≤ e2) : S ≤ min x y + (e1 + e2) := by
  rcases min_cases x y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end Reduction

open Reduction Classical in
theorem erdos_obstruction_aux (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (T : ℕ)
    (hT0 : 0 < T) (hT : ∀ q ∈ P, 2 ^ T ≡ 1 [MOD q]) (ε : ℝ) (hε : 0 < ε) (M : ℕ) [NeZero M]
    (hM : M = ∏ q ∈ P, q) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        ((∑ a : ZMod M, erdosPhi (kappa P T) (nu M T a)) / (M : ℕ) + ε) * N := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hφ0 : (0 : ℝ) < M.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ : kappa P T = M / (M.totient * (T * Real.log 2)) := kappa_eq hP T hM
  have hT0' : (0 : ℝ) < T := by exact_mod_cast hT0
  have hκ0 : 0 ≤ kappa P T := by rw [hκ]; positivity
  have h2 : (2 : ZMod M) ^ T = 1 := two_pow_T hP hT hM
  have hcop2 : Nat.Coprime 2 M := by rw [hM]; exact two_coprime_prod hP
  obtain ⟨δ, hδ0, hδκ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (kappa P T * T) ≤ ε / 2 := by
    have hpos : 0 < kappa P T * T + 1 := by have := mul_nonneg hκ0 hT0'.le; linarith
    refine ⟨ε / (2 * (kappa P T * T + 1)), by positivity, ?_⟩
    calc ε / (2 * (kappa P T * T + 1)) * (kappa P T * T)
        ≤ ε / (2 * (kappa P T * T + 1)) * (kappa P T * T + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp
  have hpnt : ∀ᶠ N : ℕ in atTop, ∀ b : ZMod M, IsUnit b →
      (#{p ∈ Ioc 0 N | p.Prime ∧ p ≡ b.val [MOD M]} : ℝ) ≤
        (1 + δ) * (N / (M.totient * Real.log N)) := by
    rw [eventually_all]
    intro b
    by_cases hb : IsUnit b
    · filter_upwards [pnt_upper b hb hδ0] with N hN _ using hN
    · exact Eventually.of_forall fun N h => absurd h hb
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = 1 + 2 * #P + (1 + δ) * T / M.totient + 2 * #P / Real.log 2 := ⟨_, rfl⟩
  filter_upwards [hpnt, small_terms C (show 0 < ε / (2 * M) by positivity),
    eventually_ge_atTop 2] with N hN hsmall hN2
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hℓ0 : 0 < Real.log N := Real.log_pos hN1
  have hL : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have hL' : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hlog2]; exact hL
  have hy : 0 ≤ (N : ℝ) / Real.log N := div_nonneg (Nat.cast_nonneg _) hℓ0.le
  have hbad0 : 0 ≤ (#P : ℝ) * (Real.log N / Real.log 2 + 1) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (div_nonneg hℓ0.le hlog2.le) zero_le_one)
  have hclass : ∀ a : ZMod M,
      (#{n ∈ Icc 1 N | (Odd n ∧ IsPrimeAddPow2 n) ∧ (n : ZMod M) = a} : ℝ) ≤
        N / M * erdosPhi (kappa P T) (nu M T a) + ε / M * N := by
    intro a
    have hνT : (nu M T a : ℝ) ≤ T := by
      exact_mod_cast nu_le (T := T) a
    have hν0 : (0 : ℝ) ≤ nu M T a := Nat.cast_nonneg _
    have hodd := class_le_odd hcop2 a N
    have hgood := class_le_good hP hM a N
    have hK := card_K_le hT0 a h2 (Nat.log 2 N)
    have hB : 0 ≤ (1 + δ) * (N / (M.totient * Real.log N)) :=
      mul_nonneg (by linarith) (div_nonneg (Nat.cast_nonneg _) (mul_nonneg hφ0.le hℓ0.le))
    have hSum : (∑ k ∈ {k ∈ range (Nat.log 2 N + 1) | IsUnit (a - 2 ^ k)},
        (#{p ∈ Ioc 0 N | p.Prime ∧ p ≡ (a - 2 ^ k).val [MOD M]} : ℝ)) ≤
          (#{k ∈ range (Nat.log 2 N + 1) | IsUnit (a - 2 ^ k)} : ℝ) *
            ((1 + δ) * (N / (M.totient * Real.log N))) := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun k hk => hN _ (mem_filter.1 hk).2
    have hKr : (#{k ∈ range (Nat.log 2 N + 1) | IsUnit (a - 2 ^ k)} : ℝ) ≤
        nu M T a * (Real.log N / Real.log 2 / T + 1) := by
      have h1 : (#{k ∈ range (Nat.log 2 N + 1) | IsUnit (a - 2 ^ k)} : ℝ) ≤
          nu M T a * (((Nat.log 2 N / T : ℕ) : ℝ) + 1) := by exact_mod_cast hK
      have h3 : ((Nat.log 2 N / T : ℕ) : ℝ) ≤ Real.log N / Real.log 2 / T := by
        refine Nat.cast_div_le.trans ?_
        gcongr
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hν0)
    have hg : (#{n ∈ Icc 1 N | (Odd n ∧ IsPrimeAddPow2 n) ∧ (n : ZMod M) = a} : ℝ) ≤
        #P * ((Nat.log 2 N : ℝ) + 1) + ∑ k ∈ {k ∈ range (Nat.log 2 N + 1) | IsUnit (a - 2 ^ k)},
          (#{p ∈ Ioc 0 N | p.Prime ∧ p ≡ (a - 2 ^ k).val [MOD M]} : ℝ) := by
      exact_mod_cast hgood
    have e1 := mul_le_mul_of_nonneg_right hKr hB
    have e2 : (nu M T a : ℝ) * (Real.log N / Real.log 2 / T + 1) *
        ((1 + δ) * (N / (M.totient * Real.log N))) =
          (1 + δ) * (kappa P T * nu M T a * N / M) +
            (1 + δ) * nu M T a / M.totient * (N / Real.log N) := by
      rw [hκ]
      have := hM0.ne'; have := hφ0.ne'; have := hℓ0.ne'; have := hlog2.ne'; have := hT0'.ne'
      field_simp
    have e3 : δ * (kappa P T * nu M T a * N / M) ≤ ε / (2 * M) * N := by
      have h4 : δ * (kappa P T * nu M T a) ≤ ε / 2 :=
        le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hνT hκ0) hδ0.le) hδκ
      calc δ * (kappa P T * nu M T a * N / M) = δ * (kappa P T * nu M T a) * (N / M) := by ring
        _ ≤ ε / 2 * (N / M) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = ε / (2 * M) * N := by field_simp
    have e4 : (1 + δ) * nu M T a / M.totient * (N / Real.log N) ≤
        (1 + δ) * T / M.totient * (N / Real.log N) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hνT (by linarith)) hφ0.le) hy
    have e5 : (#P : ℝ) * ((Nat.log 2 N : ℝ) + 1) ≤ #P * (Real.log N / Real.log 2 + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hY : (#{n ∈ Icc 1 N | (Odd n ∧ IsPrimeAddPow2 n) ∧ (n : ZMod M) = a} : ℝ) ≤
        kappa P T * nu M T a * N / M + (ε / (2 * M) * N +
          ((1 + δ) * T / M.totient * (N / Real.log N) + #P * (Real.log N / Real.log 2 + 1))) := by
      linarith
    have hX : (#{n ∈ Icc 1 N | (Odd n ∧ IsPrimeAddPow2 n) ∧ (n : ZMod M) = a} : ℝ) ≤
        N / M * (1 / 2) + (1 + #P * (Real.log N / Real.log 2 + 1)) := by
      have h1 : (#{n ∈ Icc 1 N | (Odd n ∧ IsPrimeAddPow2 n) ∧ (n : ZMod M) = a} : ℝ) ≤
          ((N / (2 * M) : ℕ) : ℝ) + 1 := by exact_mod_cast hodd
      have h2 : ((N / (2 * M) : ℕ) : ℝ) ≤ (N : ℝ) / (2 * M) := by
        have h := Nat.cast_div_le (α := ℝ) (m := N) (n := 2 * M)
        rwa [Nat.cast_mul, Nat.cast_ofNat] at h
      have h3 : (N : ℝ) / (2 * M) = N / M * (1 / 2) := by field_simp
      linarith
    have hT1 : 0 ≤ (1 + δ) * T / M.totient * (N / Real.log N) :=
      mul_nonneg (div_nonneg (mul_nonneg (by linarith) hT0'.le) hφ0.le) hy
    have hmin := le_min_add hX hY (by linarith) (by positivity)
    have hphi : (N : ℝ) / M * erdosPhi (kappa P T) (nu M T a) =
        min ((N : ℝ) / M * (1 / 2)) (kappa P T * nu M T a * N / M) := by
      rw [erdosPhi, mul_min_of_nonneg _ _ (by positivity)]
      congr 1
      ring
    rw [hphi]
    have n1 : 0 ≤ (1 + δ) * T / M.totient := div_nonneg (mul_nonneg (by linarith) hT0'.le) hφ0.le
    have n2 : 0 ≤ 2 * (#P : ℝ) / Real.log 2 := by positivity
    have t1 : (1 + δ) * T / M.totient * (N / Real.log N) ≤ C * (N / Real.log N) :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hy
    have t2 : 2 * (#P : ℝ) / Real.log 2 * Real.log N ≤ C * Real.log N :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hℓ0.le
    have t3 : 2 * (#P : ℝ) / Real.log 2 * Real.log N = 2 * (#P * (Real.log N / Real.log 2)) := by
      ring
    have t4 : ε / M * N = 2 * (ε / (2 * M) * N) := by field_simp
    have t5 : (1 : ℝ) + 2 * #P ≤ C := by rw [hC]; linarith
    linarith
  have hset : ({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ) =
      ↑({n ∈ Icc 1 N | Odd n ∧ IsPrimeAddPow2 n} : Finset ℕ) := by
    ext n; simp
  have hsplit : #{n ∈ Icc 1 N | Odd n ∧ IsPrimeAddPow2 n} ≤
      ∑ a : ZMod M, #{n ∈ Icc 1 N | (Odd n ∧ IsPrimeAddPow2 n) ∧ (n : ZMod M) = a} := by
    refine (card_le_card ?_).trans card_biUnion_le
    intro n hn
    rw [mem_filter] at hn
    exact mem_biUnion.2 ⟨(n : ZMod M), mem_univ _, mem_filter.2 ⟨hn.1, hn.2, rfl⟩⟩
  rw [hset, Set.ncard_coe_finset]
  calc (#{n ∈ Icc 1 N | Odd n ∧ IsPrimeAddPow2 n} : ℝ)
      ≤ ∑ a : ZMod M, (#{n ∈ Icc 1 N | (Odd n ∧ IsPrimeAddPow2 n) ∧ (n : ZMod M) = a} : ℝ) := by
        exact_mod_cast hsplit
    _ ≤ ∑ a : ZMod M, (N / M * erdosPhi (kappa P T) (nu M T a) + ε / M * N) :=
        sum_le_sum fun a _ => hclass a
    _ = ((∑ a : ZMod M, erdosPhi (kappa P T) (nu M T a)) / (M : ℕ) + ε) * N := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
        field_simp

/-- **Erdős' obstruction bound.** For a finite set `P` of odd primes and a period `T` with
`2^T ≡ 1 (mod q)` for all `q ∈ P`, the odd `n ≤ N` of the form `p + 2^k` number at most
`((1/M) Σ_{a mod M} min(1/2, κ ν(a)) + ε) N` for all large `N`, where `M = ∏ P`. The instance
`NeZero (∏ P)` (needed for `Fintype (ZMod M)`) follows from `hP` via `Reduction.prod_neZero`. -/
theorem erdos_obstruction' (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (T : ℕ) (hT0 : 0 < T)
    (hT : ∀ q ∈ P, 2 ^ T ≡ 1 [MOD q]) (ε : ℝ) (hε : 0 < ε) [NeZero (∏ q ∈ P, q)] :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        ((∑ a : ZMod (∏ q ∈ P, q), erdosPhi (kappa P T) (nu (∏ q ∈ P, q) T a)) /
            (∏ q ∈ P, q : ℕ) + ε) * N :=
  erdos_obstruction_aux P hP T hT0 hT ε hε _ rfl

end RomanoffProfile
