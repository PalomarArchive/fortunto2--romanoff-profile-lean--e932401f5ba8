module

public import RomanoffProfile.Main
public import RomanoffProfile.Reduction

@[expose] public section

/-!
# Link: covering data → shift model → profile bound

Split the modulus `M = Mb · ∏ u, q u` into a *base* `Mb` and *unit primes* `q u` with
`ord_{q u}(2) = D u ∣ T`. By CRT, a residue `a mod M` is a base residue `b mod Mb` and unit
residues `x u mod q u`. A unit residue either is not a power of `2` (it kills no exponent class:
`q u - D u` residues) or equals `2^t` for exactly one `t mod D u` (it kills the class
`r ≡ t mod D u`). Hence the obstruction average is an exact *mixture* of shift models: the active
units `e : Fin n → Bool` are drawn independently with `P(e u) = D u / q u`, active units kill
`E = {0}` shifted by a uniform `t u`, inactive units kill `E = ∅` (`link_eq'`). Applying
`exactAvg ≤ profileAvg ≤ jensenBound` inside the mixture and Jensen once more over `e` gives
`link_chain'`; with Erdős' obstruction bound this is `erdos_profile_pipeline'`.

Plan of the proof of `link_eq'`:
1. `nu M T a = #{r ∈ baseR b | ∀ u, x u ≠ 2^r}` under CRT `ZMod M ≃+* ZMod Mb × Π u, ZMod (q u)`
   (`range T ≃ ZMod T` by `val`; unit in a product = unit in each factor; unit mod a prime `q` =
   nonzero).
2. Per unit, a kernel `K u x (e, t) = [e ∧ x = 2^t] + [¬e ∧ x ∉ ⟨2⟩] / D u`: rows sum to `1`, columns
   sum to `1` (active) or `(q - D) / D` (inactive), and `K > 0` forces equal kill sets.
3. `Σ_x F(x) = Σ_x Σ_y ∏_u K u (x u) (y u) F(x) = Σ_y (∏_u colsum) F'(y)` (`Fintype.prod_sum`),
   then `Π_u (Bool × ZMod (D u)) ≃ (Π Bool) × (Π ZMod (D u))` splits `y = (e, t)`.
Chain: `exactAvg ≤ profileAvg ≤ jensenBound` pointwise in `(b, e)` (weights `≥ 0`), then
`ConcaveOn.le_map_sum` over `e` with `Σ_e w(e) ∏_u (1 - #E/D) = ∏_u (1 - 1/q u)`.
-/

namespace RomanoffProfile

open Finset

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

namespace Link

variable {n Mb M T : ℕ} {q D : Fin n → ℕ}

/-- Separate the base residue and the independent prime residues. -/
noncomputable def crt (hM : M = Mb * ∏ u, q u) (hq : ∀ u, (q u).Prime)
    (hinj : Function.Injective q) (hcop : ∀ u, Nat.Coprime Mb (q u)) :
    ZMod M ≃+* ZMod Mb × (∀ u, ZMod (q u)) :=
  (ZMod.ringEquivCongr hM).trans <|
    (ZMod.chineseRemainder (Nat.Coprime.prod_right fun u _ => hcop u)).trans <|
      RingEquiv.prodCongr (RingEquiv.refl _) (ZMod.prodEquivPi q fun i j hij =>
        (Nat.coprime_primes (hq i) (hq j)).2 (hinj.ne hij))

lemma nu_crt [NeZero T] (hq : ∀ u, (q u).Prime)
    (c : ZMod M ≃+* ZMod Mb × (∀ u, ZMod (q u))) (a : ZMod M) :
    nu M T a = #{r ∈ baseR Mb T (c a).1 | ∀ u, (c a).2 u ≠ 2 ^ r.val} := by
  classical
  have split (k : ℕ) : IsUnit (a - 2 ^ k) ↔
      IsUnit ((c a).1 - 2 ^ k) ∧ ∀ u, (c a).2 u ≠ 2 ^ k := by
    rw [← isUnit_map_iff c, map_sub, map_pow, map_ofNat, Prod.isUnit_iff, Pi.isUnit_iff]
    refine and_congr Iff.rfl (forall_congr' fun u => ?_)
    let _ : Fact (q u).Prime := ⟨hq u⟩
    change IsUnit ((c a).2 u - (2 : ZMod (q u)) ^ k) ↔ _
    rw [isUnit_iff_ne_zero, sub_ne_zero]
  symm
  unfold nu baseR
  refine card_bij (fun r _ => r.val) ?_ (fun _ _ _ _ h => ZMod.val_injective T h) ?_
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    exact mem_filter.mpr ⟨mem_range.mpr r.val_lt, (split _).mpr hr⟩
  · intro k hk
    obtain ⟨hk, ha⟩ := mem_filter.mp hk
    have hv : (k : ZMod T).val = k := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hk)]
    refine ⟨k, ?_, hv⟩
    simp only [mem_filter, mem_univ, true_and, hv]
    exact (split k).mp ha

section Prime

variable {p d : ℕ} [NeZero d]

/-- The power map from one full period. -/
def power (p : ℕ) (t : ZMod d) : ZMod p := 2 ^ t.val

lemma power_injective (ho : orderOf (2 : ZMod p) = d) :
    Function.Injective (power (d := d) p) := by
  intro s t h
  apply ZMod.val_injective d
  apply pow_injOn_Iio_orderOf (x := (2 : ZMod p)) _ _ h
  · rw [Set.mem_Iio, ho]
    exact s.val_lt
  · rw [Set.mem_Iio, ho]
    exact t.val_lt

omit [NeZero d] in
lemma power_red [NeZero T] (hd : d ∣ T) (ho : orderOf (2 : ZMod p) = d) (r : ZMod T) :
    power p (red hd r) = 2 ^ r.val := by
  rw [power, red, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, ← ho,
    pow_mod_orderOf]

lemma inactive_card [NeZero p] (ho : orderOf (2 : ZMod p) = d) :
    #((univ.image (power (d := d) p))ᶜ : Finset (ZMod p)) = p - d := by
  rw [card_compl, card_image_of_injective _ (power_injective ho), card_univ,
    ZMod.card, ZMod.card]

/-- At an inactive residue spread the mass uniformly over all dummy shifts. -/
noncomputable def kernel (x : ZMod p) (y : Bool × ZMod d) : ℝ :=
  if y.1 then (if x = power p y.2 then 1 else 0)
  else (if x ∉ univ.image (power (d := d) p) then 1 else 0) / d

lemma kernel_row (ho : orderOf (2 : ZMod p) = d) (x : ZMod p) :
    ∑ y : Bool × ZMod d, kernel x y = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases hx : x ∈ univ.image (power (d := d) p)
  · obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    simp [kernel, hx, (power_injective ho).eq_iff]
  · have hn (t : ZMod d) : x ≠ power p t :=
      fun h => hx (mem_image.mpr ⟨t, mem_univ _, h.symm⟩)
    simp [kernel, hn, hx, ZMod.card, NeZero.ne d]

omit [NeZero d] in
lemma order_le [NeZero p] (ho : orderOf (2 : ZMod p) = d) : d ≤ p := by
  simpa only [ho, Nat.card_eq_fintype_card, ZMod.card] using
    (orderOf_le_card (x := (2 : ZMod p)))

lemma kernel_col [NeZero p] (ho : orderOf (2 : ZMod p) = d) (y : Bool × ZMod d) :
    ∑ x : ZMod p, kernel x y = (if y.1 then (d : ℝ) else (p : ℝ) - d) / d := by
  rcases y with ⟨_ | _, t⟩
  · simp only [kernel, Bool.false_eq_true, ↓reduceIte, ← sum_div, sum_boole]
    have he : univ.filter (fun x : ZMod p => x ∉ univ.image (power (d := d) p)) =
        ((univ.image (power (d := d) p))ᶜ : Finset (ZMod p)) := by ext; simp
    rw [he, inactive_card ho, Nat.cast_sub (order_le ho)]
  · simp [kernel, NeZero.ne d]

/-- On the support of the kernel, the two tests kill the same exponents. -/
lemma kernel_support [NeZero T] (hd : d ∣ T) (ho : orderOf (2 : ZMod p) = d)
    (x : ZMod p) (y : Bool × ZMod d) (hy : kernel x y ≠ 0) (r : ZMod T) :
    x ≠ 2 ^ r.val ↔ red hd r - y.2 ∉ (if y.1 then {0} else ∅ : Finset (ZMod d)) := by
  rw [← power_red hd ho]
  rcases y with ⟨_ | _, t⟩
  · have hx : x ≠ power p (red hd r) := by
      intro he
      have hx' : x ∈ univ.image (power (d := d) p) :=
        mem_image.mpr ⟨_, mem_univ _, he.symm⟩
      exact hy (by simp [kernel, hx'])
    exact iff_of_true hx (by simp)
  · have hx : x = power p t := by
      by_contra hn
      exact hy (by simp [kernel, hn])
    simp only [hx, ne_eq, (power_injective ho).eq_iff, ↓reduceIte, mem_singleton, sub_eq_zero]
    exact not_congr eq_comm

end Prime

/-- Sum a function over independent inputs by transporting it along each kernel.
Only the values on the support of the kernel matter. -/
lemma transport {X Y : Fin n → Type} [∀ u, Fintype (X u)] [∀ u, Fintype (Y u)]
    (K : ∀ u, X u → Y u → ℝ) (row : ∀ u x, ∑ y, K u x y = 1)
    (F : (∀ u, X u) → ℝ) (G : (∀ u, Y u) → ℝ)
    (agree : ∀ x y, (∀ u, K u (x u) (y u) ≠ 0) → F x = G y) :
    ∑ x, F x = ∑ y, (∏ u, ∑ x, K u x (y u)) * G y := by
  calc
    ∑ x, F x = ∑ x, ∑ y : ∀ u, Y u, (∏ u, K u (x u) (y u)) * F x := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_mul, ← Fintype.prod_sum (fun u y => K u (x u) y)]
      simp [row]
    _ = ∑ y, ∑ x : ∀ u, X u, (∏ u, K u (x u) (y u)) * G y := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      by_cases h : (∏ u, K u (x u) (y u)) = 0
      · simp [h]
      rw [agree x y fun u => prod_ne_zero_iff.mp h u (mem_univ u)]
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_mul, Fintype.prod_sum (fun u x => K u x (y u))]

/-- Average over the prime coordinates while keeping the base survivors fixed. -/
lemma prime_average [NeZero T] [∀ u, NeZero (q u)] [∀ u, NeZero (D u)]
    (hD : ∀ u, D u ∣ T) (hord : ∀ u, orderOf (2 : ZMod (q u)) = D u)
    (R : Finset (ZMod T)) (φ : ℝ → ℝ) :
    (∑ x : ∀ u, ZMod (q u), φ (#{r ∈ R | ∀ u, x u ≠ 2 ^ r.val} : ℝ)) / (∏ u, (q u : ℝ)) =
      ∑ e, mixW q D e * exactAvg D hD R (unitE D e) φ := by
  let K := fun u (x : ZMod (q u)) (y : Bool × ZMod (D u)) => kernel x y
  let F := fun x : ∀ u, ZMod (q u) => φ (#{r ∈ R | ∀ u, x u ≠ 2 ^ r.val} : ℝ)
  let G := fun y : ∀ u, Bool × ZMod (D u) =>
    φ (survivors D hD R (unitE D (fun u => (y u).1)) (fun u => (y u).2))
  have agree : ∀ x y, (∀ u, K u (x u) (y u) ≠ 0) → F x = G y := by
    intro x y h
    unfold F G survivors
    congr 2
    exact congrArg Finset.card (filter_congr fun r _ =>
      forall_congr' fun u => kernel_support (hD u) (hord u) (x u) (y u) (h u) r)
  have col (u) (y : Bool × ZMod (D u)) :
      ∑ x, K u x y = (if y.1 then (D u : ℝ) else (q u : ℝ) - D u) / D u :=
    kernel_col (hord u) y
  let split := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun u => ZMod (D u))
  change (∑ x, F x) / _ = _
  rw [transport K (fun u => kernel_row (hord u)) F G agree, ← split.symm.sum_comp,
    Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun e _ => ?_
  rw [exactAvg, sum_div, sum_div, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [col]
  change ((∏ u, (if e u then (D u : ℝ) else (q u : ℝ) - D u) / D u) *
      φ (survivors D hD R (unitE D e) t)) / _ = _
  have hw : mixW q D e =
      (∏ u, if e u then (D u : ℝ) else (q u : ℝ) - D u) / ∏ u, (q u : ℝ) := by
    rw [mixW, ← prod_div_distrib]
    exact prod_congr rfl fun u _ => by cases e u <;> simp
  rw [hw, prod_div_distrib]
  ring

/-- The probability of one activity choice. -/
noncomputable def weight (p d : ℕ) (b : Bool) : ℝ :=
  if b then (d : ℝ) / p else ((p : ℝ) - d) / p

lemma mixW_nonneg (hDq : ∀ u, D u ≤ q u) (e : Fin n → Bool) : 0 ≤ mixW q D e := by
  refine prod_nonneg fun u _ => ?_
  split
  · positivity
  · exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hDq u))) (Nat.cast_nonneg _)

lemma mixW_sum (D : Fin n → ℕ) (hq : ∀ u, (q u).Prime) : ∑ e, mixW q D e = 1 := by
  have h (u) : ∑ b, weight (q u) (D u) b = 1 := by
    have hp : (q u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq u).ne_zero
    simp only [Fintype.sum_bool, weight, Bool.false_eq_true, ↓reduceIte]
    field_simp
    ring
  change ∑ e : Fin n → Bool, ∏ u, weight (q u) (D u) (e u) = 1
  rw [← Fintype.prod_sum (fun u => weight (q u) (D u))]
  exact prod_eq_one fun u _ => h u

/-- Taking the expectation over activity converts each mean factor to 1 − 1/q. -/
lemma mixW_mean (D : Fin n → ℕ) [∀ u, NeZero (D u)] (hq : ∀ u, (q u).Prime) :
    ∑ e, mixW q D e * ∏ u, (1 - (#(unitE D e u) : ℝ) / D u) =
      ∏ u, (1 - 1 / (q u : ℝ)) := by
  let f := fun u (b : Bool) => weight (q u) (D u) b *
    (1 - (#(if b then {0} else ∅ : Finset (ZMod (D u))) : ℝ) / D u)
  simp only [mixW, ← prod_mul_distrib]
  change (∑ e : Fin n → Bool, ∏ u, f u (e u)) = _
  rw [← Fintype.prod_sum f]
  refine prod_congr rfl fun u _ => ?_
  have hp : (q u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq u).ne_zero
  have hd : (D u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp [f, weight]
  field_simp
  ring

lemma mix_jensen (D : Fin n → ℕ) [∀ u, NeZero (D u)] (hq : ∀ u, (q u).Prime)
    (hDq : ∀ u, D u ≤ q u) (R : Finset (ZMod T)) (φ : ℝ → ℝ)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) :
    ∑ e, mixW q D e * jensenBound D R (unitE D e) φ ≤
      φ (#R * ∏ u, (1 - 1 / (q u : ℝ))) := by
  let X := fun e => (#R : ℝ) * ∏ u, (1 - (#(unitE D e u) : ℝ) / D u)
  have hX (e) : 0 ≤ X e := by
    refine mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun u _ => sub_nonneg.mpr ?_)
    have hd : (0 : ℝ) < D u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (D u))
    rw [div_le_one hd, Nat.cast_le]
    simpa only [ZMod.card] using card_le_univ (unitE D e u)
  have hmean : ∑ e, mixW q D e • X e = #R * ∏ u, (1 - 1 / (q u : ℝ)) := by
    simp only [smul_eq_mul, X]
    rw [← mixW_mean D hq, mul_sum]
    exact sum_congr rfl fun e _ => mul_left_comm _ _ _
  have h := hφ.le_map_sum (w := mixW q D) (p := X)
    (fun e _ => mixW_nonneg hDq e) (mixW_sum D hq) (fun e _ => hX e)
  rw [hmean] at h
  exact h

end Link

/-- Step 1 → step 3, exactly: the obstruction average over `a mod M` is the mixture over the
activity patterns of the exact shift averages. -/
theorem link_eq' {n : ℕ} (Mb T : ℕ) [NeZero Mb] [NeZero T] (q D : Fin n → ℕ) [∀ u, NeZero (D u)]
    (hD : ∀ u, D u ∣ T) (hq : ∀ u, (q u).Prime) (hinj : Function.Injective q)
    (hord : ∀ u, orderOf (2 : ZMod (q u)) = D u) (hcop : ∀ u, Nat.Coprime Mb (q u))
    (M : ℕ) [NeZero M] (hM : M = Mb * ∏ u, q u) (φ : ℝ → ℝ) :
    (∑ a : ZMod M, φ (nu M T a)) / M =
      (∑ b : ZMod Mb, ∑ e : Fin n → Bool,
        mixW q D e * exactAvg D hD (baseR Mb T b) (unitE D e) φ) / Mb := by
  let _ : ∀ u, NeZero (q u) := fun u => ⟨(hq u).ne_zero⟩
  let c := Link.crt hM hq hinj hcop
  let F := fun z : ZMod Mb × (∀ u, ZMod (q u)) =>
    φ (#{r ∈ baseR Mb T z.1 | ∀ u, z.2 u ≠ 2 ^ r.val} : ℝ)
  have hsum : ∑ a : ZMod M, φ (nu M T a) = ∑ z, F z := by
    rw [← c.toEquiv.sum_comp F]
    exact sum_congr rfl fun a _ => by rw [Link.nu_crt hq c]; rfl
  have hden : (M : ℝ) = (∏ u, (q u : ℝ)) * Mb := by
    rw [hM, Nat.cast_mul, Nat.cast_prod, mul_comm]
  rw [hsum, Fintype.sum_prod_type, hden, ← div_div, sum_div]
  exact congrArg (· / (Mb : ℝ)) (sum_congr rfl fun b _ =>
    Link.prime_average hD hord (baseR Mb T b) φ)

/-- The mixture of exact shift averages is at most the mixture of exact-profile bounds, which is at
most the Jensen bound with every unit prime replaced by its mean factor `1 - 1 / q`. -/
theorem link_chain' {n : ℕ} (Mb T : ℕ) [NeZero Mb] [NeZero T] (h4 : 4 ∣ T) (q D : Fin n → ℕ)
    [∀ u, NeZero (D u)] (hD : ∀ u, D u ∣ T) (hq : ∀ u, (q u).Prime)
    (hDq : ∀ u, D u ≤ q u) (φ : ℝ → ℝ) (hφ : ConcaveOn ℝ (Set.Ici 0) φ) :
    (∑ b : ZMod Mb, ∑ e : Fin n → Bool,
        mixW q D e * exactAvg D hD (baseR Mb T b) (unitE D e) φ) / Mb ≤
      (∑ b : ZMod Mb, ∑ e : Fin n → Bool,
        mixW q D e * profileAvg h4 D (baseR Mb T b) (unitE D e) φ) / Mb ∧
    (∑ b : ZMod Mb, ∑ e : Fin n → Bool,
        mixW q D e * profileAvg h4 D (baseR Mb T b) (unitE D e) φ) / Mb ≤
      (∑ b : ZMod Mb, φ (#(baseR Mb T b) * ∏ u, (1 - 1 / (q u : ℝ)))) / Mb := by
  constructor
  · refine div_le_div_of_nonneg_right (sum_le_sum fun b _ => sum_le_sum fun e _ => ?_)
      (Nat.cast_nonneg Mb)
    exact mul_le_mul_of_nonneg_left
      (exact_le_profile_le_jensen' h4 D hD _ _ φ hφ).1 (Link.mixW_nonneg hDq e)
  · refine div_le_div_of_nonneg_right (sum_le_sum fun b _ => ?_) (Nat.cast_nonneg Mb)
    refine le_trans (sum_le_sum fun e _ => ?_) (Link.mix_jensen D hq hDq (baseR Mb T b) φ hφ)
    exact mul_le_mul_of_nonneg_left
      (exact_le_profile_le_jensen' h4 D hD _ _ φ hφ).2 (Link.mixW_nonneg hDq e)

/-- **The pipeline.** Erdős' obstruction bound for `P = Pb ∪ {q u}`, rewritten through the shift
model: the upper density of the odd `p + 2^k` is at most the mixture of exact-profile bounds. -/
theorem erdos_profile_pipeline' {n : ℕ} (Pb : Finset ℕ) (hPb : ∀ p ∈ Pb, p.Prime ∧ p ≠ 2)
    (T : ℕ) [NeZero T] (h4 : 4 ∣ T) (hTb : ∀ p ∈ Pb, 2 ^ T ≡ 1 [MOD p]) (q D : Fin n → ℕ)
    [∀ u, NeZero (D u)] (hD : ∀ u, D u ∣ T) (hq : ∀ u, (q u).Prime)
    (hinj : Function.Injective q) (hord : ∀ u, orderOf (2 : ZMod (q u)) = D u)
    (hqb : ∀ u, q u ∉ Pb) [NeZero (∏ p ∈ Pb, p)] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (({n | n ∈ Set.Icc 1 N ∧ Odd n ∧ IsPrimeAddPow2 n} : Set ℕ).ncard : ℝ) ≤
        ((∑ b : ZMod (∏ p ∈ Pb, p), ∑ e : Fin n → Bool, mixW q D e *
            profileAvg h4 D (baseR (∏ p ∈ Pb, p) T b) (unitE D e)
              (erdosPhi (kappa (Pb ∪ Finset.univ.image q) T))) / (∏ p ∈ Pb, p : ℕ) + ε) * N := by
  let P := Pb ∪ univ.image q
  have hpow (u) : (2 : ZMod (q u)) ^ T = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((hord u).symm ▸ hD u)
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases mem_union.mp hp with hb | hu
    · exact hPb p hb
    obtain ⟨u, _, rfl⟩ := mem_image.mp hu
    refine ⟨hq u, fun he => ?_⟩
    have h := hpow u
    rw [he, show (2 : ZMod 2) = 0 by decide, zero_pow (NeZero.ne T)] at h
    exact zero_ne_one h
  have hT : ∀ p ∈ P, 2 ^ T ≡ 1 [MOD p] := by
    intro p hp
    rcases mem_union.mp hp with hb | hu
    · exact hTb p hb
    obtain ⟨u, _, rfl⟩ := mem_image.mp hu
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using hpow u
  have hdis : Disjoint Pb (univ.image q) := by
    refine disjoint_left.mpr fun p hb hu => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp hu
    exact hqb u hb
  have hM : (∏ p ∈ P, p) = (∏ p ∈ Pb, p) * ∏ u, q u := by
    rw [prod_union hdis, prod_image hinj.injOn]
  have hcop (u) : Nat.Coprime (∏ p ∈ Pb, p) (q u) :=
    (Reduction.coprime_prod_of_not_mem hPb (hq u) (hqb u)).symm
  let _ := Reduction.prod_neZero hP
  let _ : ∀ u, NeZero (q u) := fun u => ⟨(hq u).ne_zero⟩
  have hDq (u) : D u ≤ q u := Link.order_le (hord u)
  have h := erdos_obstruction' P hP T (Nat.pos_of_ne_zero (NeZero.ne T)) hT ε hε
  rw [link_eq' _ T q D hD hq hinj hord hcop _ hM] at h
  have hle := (link_chain' (∏ p ∈ Pb, p) T h4 q D hD hq hDq _
    (erdosPhi_concave (kappa P T))).1
  exact h.mono fun N hN =>
    hN.trans (mul_le_mul_of_nonneg_right (add_le_add_left hle ε) (Nat.cast_nonneg N))

end RomanoffProfile
