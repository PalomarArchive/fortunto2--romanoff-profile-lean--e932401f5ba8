module

public import RomanoffProfile.ErdosSet.Masks
public import RomanoffProfile.ErdosSet.Table
public import RomanoffProfile.ErdosSet.Chunk00
public import RomanoffProfile.ErdosSet.Chunk01
public import RomanoffProfile.ErdosSet.Chunk02
public import RomanoffProfile.ErdosSet.Chunk03
public import RomanoffProfile.ErdosSet.Chunk04
public import RomanoffProfile.ErdosSet.Chunk05
public import RomanoffProfile.ErdosSet.Chunk06
public import RomanoffProfile.ErdosSet.Chunk07
public import RomanoffProfile.ErdosSet.Chunk08
public import RomanoffProfile.ErdosSet.Chunk09
public import RomanoffProfile.ErdosSet.Chunk10

@[expose] public section

/-!
# The histogram of `ν` over the residues modulo `M = 5592405`

`#{x < M | ν(x) = k} = hist k`. Route: `ν(x)` is the number of zero bits of the OR of the kill
masks of the residues `x mod q` (`nuN_eq`); CRT turns the sum over `x < M` into a sum over residue
tuples (`sum_crt`); each prime's sum collapses to its weighted mask list (`coll`); the generating
number `Σ_x B^ν(x)` is then the kernel-checked `N0` (chunks), and base-`B` digits give the counts.
-/

namespace RomanoffProfile.ErdosSet

open Finset

lemma fiber_sum {s : Finset ℕ} {g : ℕ → ℕ} {L : List (ℕ × ℕ)} (h1 : (L.map Prod.fst).Nodup)
    (h2 : ∀ y ∈ s, g y ∈ L.map Prod.fst) (h3 : ∀ p ∈ L, #{y ∈ s | g y = p.1} = p.2)
    (K : ℕ → ℕ) : ∑ y ∈ s, K (g y) = (L.map fun p => p.2 * K p.1).sum := by
  rw [← Finset.sum_fiberwise_of_maps_to' (t := (L.map Prod.fst).toFinset)
    (fun y hy => List.mem_toFinset.2 (h2 y hy)) K]
  simp only [Finset.sum_const, smul_eq_mul]
  rw [List.sum_toFinset _ h1, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_apply, h3 p hp]

lemma coll {q : ℕ} (hq : Good q) (H : ℕ → ℕ) (acc : ℕ) :
    ∑ y ∈ range q, H (acc ||| mask q y) = wsum q H acc :=
  fiber_sum hq.1 hq.2.1 hq.2.2.1 (fun b => H (acc ||| b))

lemma popc_add (n m : ℕ) :
    (∑ r ∈ range n, if m.testBit r = false then 1 else 0) + popc n m = n := by
  induction n generalizing m with
  | zero => simp [popc]
  | succ n ih =>
    rw [Finset.sum_range_succ', popc]
    simp only [Nat.testBit_add_one, Nat.testBit_zero]
    have := ih (m / 2)
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h] at this ⊢ <;> omega

lemma cnt_eq (m : ℕ) : cnt m = #{r ∈ range 24 | m.testBit r = false} := by
  have := popc_add 24 m
  rw [Finset.card_filter]; unfold cnt; omega

lemma nuN_eq (x : ℕ) : nuN x = cnt (mask 3 (x % 3) ||| mask 5 (x % 5) ||| mask 7 (x % 7) |||
    mask 13 (x % 13) ||| mask 17 (x % 17) ||| mask 241 (x % 241)) := by
  rw [cnt_eq, nuN]
  congr 1
  apply Finset.filter_congr
  intro r hr
  have hr' := Finset.mem_range.1 hr
  simp only [Nat.testBit_or, Bool.or_eq_false_iff,
    good3.2.2.2 _ (Nat.mod_lt x (by norm_num)) r hr', good5.2.2.2 _ (Nat.mod_lt x (by norm_num)) r hr',
    good7.2.2.2 _ (Nat.mod_lt x (by norm_num)) r hr', good13.2.2.2 _ (Nat.mod_lt x (by norm_num)) r hr',
    good17.2.2.2 _ (Nat.mod_lt x (by norm_num)) r hr',
    good241.2.2.2 _ (Nat.mod_lt x (by norm_num)) r hr', decide_eq_false_iff_not, Pset,
    Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, ne_eq, and_assoc]

lemma tup_injOn : Set.InjOn tup (range 5592405 : Set ℕ) := by
  intro x hx y hy h
  simp only [tup, Prod.mk.injEq] at h
  obtain ⟨h3, h5, h7, h13, h17, h241⟩ := h
  have e1 : x ≡ y [MOD 3 * 5] := (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).1 ⟨h3, h5⟩
  have e2 : x ≡ y [MOD 3 * 5 * 7] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).1 ⟨e1, h7⟩
  have e3 : x ≡ y [MOD 3 * 5 * 7 * 13] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).1 ⟨e2, h13⟩
  have e4 : x ≡ y [MOD 3 * 5 * 7 * 13 * 17] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).1 ⟨e3, h17⟩
  have e5 : x ≡ y [MOD 3 * 5 * 7 * 13 * 17 * 241] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num)).1 ⟨e4, h241⟩
  have e6 : x % 5592405 = y % 5592405 := e5
  rw [Finset.coe_range, Set.mem_Iio] at hx hy
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e6

lemma sum_crt {R : Type*} [AddCommMonoid R] (G : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → R) :
    ∑ x ∈ range 5592405, G (tup x) =
      ∑ t ∈ range 3 ×ˢ range 5 ×ˢ range 7 ×ˢ range 13 ×ˢ range 17 ×ˢ range 241, G t := by
  have himg : (range 5592405).image tup =
      range 3 ×ˢ range 5 ×ˢ range 7 ×ˢ range 13 ×ˢ range 17 ×ˢ range 241 := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ht
      simp only [tup, Finset.mem_product, Finset.mem_range]
      omega
    · rw [Finset.card_image_of_injOn tup_injOn]
      simp
  rw [← himg, Finset.sum_image tup_injOn]

lemma sum_masks (H : ℕ → ℕ) :
    ∑ t ∈ range 3 ×ˢ range 5 ×ˢ range 7 ×ˢ range 13 ×ˢ range 17 ×ˢ range 241,
      H (mask 3 t.1 ||| mask 5 t.2.1 ||| mask 7 t.2.2.1 ||| mask 13 t.2.2.2.1 |||
        mask 17 t.2.2.2.2.1 ||| mask 241 t.2.2.2.2.2) =
    wsum 3 (wsum 5 (wsum 7 (wsum 13 (wsum 17 (wsum 241 H))))) 0 := by
  simp only [Finset.sum_product]
  calc _ = ∑ a ∈ range 3, ∑ b ∈ range 5, ∑ c ∈ range 7, ∑ d ∈ range 13, ∑ e ∈ range 17,
        wsum 241 H (mask 3 a ||| mask 5 b ||| mask 7 c ||| mask 13 d ||| mask 17 e) :=
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
        sum_congr rfl fun d _ => sum_congr rfl fun e _ => coll good241 H _
    _ = ∑ a ∈ range 3, ∑ b ∈ range 5, ∑ c ∈ range 7, ∑ d ∈ range 13,
        wsum 17 (wsum 241 H) (mask 3 a ||| mask 5 b ||| mask 7 c ||| mask 13 d) :=
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
        sum_congr rfl fun d _ => coll good17 _ _
    _ = ∑ a ∈ range 3, ∑ b ∈ range 5, ∑ c ∈ range 7,
        wsum 13 (wsum 17 (wsum 241 H)) (mask 3 a ||| mask 5 b ||| mask 7 c) :=
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => coll good13 _ _
    _ = ∑ a ∈ range 3, ∑ b ∈ range 5,
        wsum 7 (wsum 13 (wsum 17 (wsum 241 H))) (mask 3 a ||| mask 5 b) :=
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => coll good7 _ _
    _ = ∑ a ∈ range 3, wsum 5 (wsum 7 (wsum 13 (wsum 17 (wsum 241 H)))) (mask 3 a) :=
      sum_congr rfl fun a _ => coll good5 _ _
    _ = _ := by
      rw [← coll good3]
      simp only [Nat.zero_or]

lemma wsum_congr {q : ℕ} {H H' : ℕ → ℕ} {acc : ℕ}
    (h : ∀ p ∈ L q, H (acc ||| p.1) = H' (acc ||| p.1)) : wsum q H acc = wsum q H' acc := by
  unfold wsum; congr 1; exact List.map_congr_left fun p hp => by rw [h p hp]

lemma tail_eq_tab : ∀ a ∈ accs, tail a = tab a := by
  intro a ha
  simp only [accs, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk00.trans (by decide +kernel)
  · exact chunk01.trans (by decide +kernel)
  · exact chunk02.trans (by decide +kernel)
  · exact chunk03.trans (by decide +kernel)
  · exact chunk04.trans (by decide +kernel)
  · exact chunk05.trans (by decide +kernel)
  · exact chunk06.trans (by decide +kernel)
  · exact chunk07.trans (by decide +kernel)
  · exact chunk08.trans (by decide +kernel)
  · exact chunk09.trans (by decide +kernel)
  · exact chunk10.trans (by decide +kernel)

lemma accs_mem : ∀ p ∈ L 3, ∀ p' ∈ L 5, (0 ||| p.1 ||| p'.1) ∈ accs := by decide +kernel

lemma tab_total : wsum 3 (wsum 5 tab) 0 = N0 := by decide +kernel

lemma tail_total : wsum 3 (wsum 5 tail) 0 = N0 :=
  (wsum_congr fun p hp => wsum_congr fun p' hp' => tail_eq_tab _ (accs_mem p hp p' hp')).trans
    tab_total

/-- The masked form of `ν` along the residue tuple. -/
def nuT (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  cnt (mask 3 t.1 ||| mask 5 t.2.1 ||| mask 7 t.2.2.1 ||| mask 13 t.2.2.2.1 |||
    mask 17 t.2.2.2.2.1 ||| mask 241 t.2.2.2.2.2)

lemma nuN_eq_nuT (x : ℕ) : nuN x = nuT (tup x) := nuN_eq x

/-- The generating number of `ν`: `Σ_{x < M} B^ν(x) = N0`. -/
theorem gen_number : ∑ x ∈ range 5592405, B ^ nuN x = N0 := by
  simp only [nuN_eq_nuT]
  rw [sum_crt (fun t => B ^ nuT t)]
  exact (sum_masks (fun m => B ^ cnt m)).trans tail_total

lemma sum_fiber_nu {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∑ x ∈ range 5592405, f (nuN x) = ∑ k ∈ range 25, #{x ∈ range 5592405 | nuN x = k} • f k := by
  rw [← Finset.sum_fiberwise_of_maps_to' (t := range 25) (fun x _ => ?_) f]
  · simp only [Finset.sum_const]
  · exact Finset.mem_range.2
      (Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (Finset.card_range 24).le))

lemma digits_eq (b : ℕ) (hb : 0 < b) : ∀ (n : ℕ) (c h : ℕ → ℕ), (∀ k < n, c k < b) →
    (∀ k < n, h k < b) → ∑ k ∈ range n, c k * b ^ k = ∑ k ∈ range n, h k * b ^ k →
      ∀ k < n, c k = h k := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ k hk; omega
  | succ n ih =>
    intro c h hc hh he
    have split : ∀ f : ℕ → ℕ, ∑ k ∈ range (n + 1), f k * b ^ k =
        b * ∑ k ∈ range n, f (k + 1) * b ^ k + f 0 := by
      intro f
      rw [Finset.sum_range_succ', Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · simp
    rw [split c, split h] at he
    have hc0 := hc 0 (by omega)
    have hh0 := hh 0 (by omega)
    have h0 : c 0 = h 0 := by
      have := congrArg (· % b) he
      simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hc0, Nat.mod_eq_of_lt hh0] at this
      exact this
    have hrest : ∑ k ∈ range n, c (k + 1) * b ^ k = ∑ k ∈ range n, h (k + 1) * b ^ k := by
      have := congrArg (· / b) he
      simp only [Nat.mul_add_div hb, Nat.div_eq_of_lt hc0, Nat.div_eq_of_lt hh0,
        add_zero] at this
      exact this
    have := ih (fun k => c (k + 1)) (fun k => h (k + 1)) (fun k hk => hc _ (by omega))
      (fun k hk => hh _ (by omega)) hrest
    intro k hk
    rcases k with _ | k
    · exact h0
    · exact this k (by omega)

/-- The histogram: `#{x < M | ν(x) = k} = hist k`. -/
theorem card_nu_eq (k : ℕ) (hk : k < 25) : #{x ∈ range 5592405 | nuN x = k} = hist k := by
  have h1 := sum_fiber_nu (fun k => B ^ k)
  simp only [smul_eq_mul] at h1
  rw [gen_number] at h1
  have h2 : N0 = ∑ k ∈ range 25, hist k * B ^ k := by decide +kernel
  refine digits_eq B (by decide) 25 _ hist (fun k _ => ?_) (fun k hk => ?_) (h1.symm.trans h2) k hk
  · exact lt_of_le_of_lt ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
      (by decide)
  · interval_cases k <;> decide

end RomanoffProfile.ErdosSet
