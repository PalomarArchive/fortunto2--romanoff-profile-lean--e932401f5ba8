module

public import RomanoffProfile.Defs
import all RomanoffProfile.Defs

public section

/-!
# `exactAvg ≤ profileAvg`

Partition the unit shifts `t` by their class `cls D t` modulo `gcd (D u) 4`. Every class has the
same number `N = ∏ (D u / gcd (D u) 4)` of shifts. Jensen on each class, then the average of the
survivor count over a class is exactly the profile expression of `profileAvg`.
-/

namespace RomanoffProfile

open Finset

/-- Jensen over the fibres of a map with all fibres of the same size `N`. -/
theorem jensen_fibers {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (π : α → β) (N : ℕ) (hN : 0 < N) (hfib : ∀ c, #{a | π a = c} = N)
    (F : α → ℝ) (hF : ∀ a, 0 ≤ F a) (φ : ℝ → ℝ) (hφ : ConcaveOn ℝ (Set.Ici 0) φ) :
    ∑ a, φ (F a) ≤ N * ∑ c, φ ((∑ a ∈ {a | π a = c}, F a) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← Finset.sum_fiberwise univ π (fun a => φ (F a)), Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h := hφ.le_map_sum (t := ({a | π a = c} : Finset α)) (w := fun _ => (1 : ℝ) / N)
    (p := F) (fun _ _ => by positivity)
    (by simp only [Finset.sum_const, hfib c, nsmul_eq_mul]; field_simp) (fun a _ => hF a)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  have e : ∑ a ∈ {a | π a = c}, φ (F a) = N * ((1 / N) * ∑ a ∈ {a | π a = c}, φ (F a)) := by
    field_simp
  rw [e, show (∑ a ∈ {a | π a = c}, F a) / N = (1 / N) * ∑ a ∈ {a | π a = c}, F a by ring]
  exact mul_le_mul_of_nonneg_left h hNr.le

/-- All fibres of the reduction `ZMod D → ZMod g` have the same size. -/
theorem card_fiber_eq {D g : ℕ} [NeZero D] (h : g ∣ D) (c c' : ZMod g) :
    #{x : ZMod D | red h x = c} = #{x : ZMod D | red h x = c'} := by
  obtain ⟨a, ha⟩ := ZMod.ringHom_surjective (red h) (c' - c)
  refine Finset.card_bij (fun x _ => x + a) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_add, ha, hx]; ring
  · intro x _ y _ hxy
    exact add_right_cancel hxy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y - a, ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_sub, ha, hy]; ring

/-- Every fibre of the reduction `ZMod D → ZMod g` has `D / g` elements. -/
theorem card_fiber_red {D g : ℕ} [NeZero D] [NeZero g] (h : g ∣ D) (c : ZMod g) :
    #{x : ZMod D | red h x = c} = D / g := by
  have h1 : #(univ : Finset (ZMod D)) = ∑ b : ZMod g, #{x : ZMod D | red h x = b} :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have h2 : ∑ b : ZMod g, #{x : ZMod D | red h x = b} = g * #{x : ZMod D | red h x = c} := by
    calc ∑ b : ZMod g, #{x : ZMod D | red h x = b}
        = ∑ _b : ZMod g, #{x : ZMod D | red h x = c} :=
          Finset.sum_congr rfl fun b _ => card_fiber_eq h b c
      _ = g * #{x : ZMod D | red h x = c} := by simp [ZMod.card]
  rw [Finset.card_univ, ZMod.card] at h1
  have h3 : D = g * #{x : ZMod D | red h x = c} := h1.trans h2
  calc #{x : ZMod D | red h x = c}
      = g * #{x : ZMod D | red h x = c} / g :=
        (Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne g))).symm
    _ = D / g := by rw [← h3]

/-- The shifts of a unit of order `D` that are `c` modulo `gcd D 4`. -/
abbrev fib (D : ℕ) [NeZero D] (c : ZMod (Nat.gcd D 4)) : Finset (ZMod D) :=
  {x | red (Nat.gcd_dvd_left D 4) x = c}

/-- Class of a shift tuple modulo `gcd (D u) 4`. -/
def cls {n : ℕ} (D : Fin n → ℕ) (t : ∀ u, ZMod (D u)) : ∀ u, ZMod (Nat.gcd (D u) 4) :=
  fun u => red (Nat.gcd_dvd_left (D u) 4) (t u)

theorem red_comp {T D : ℕ} (h4 : 4 ∣ T) (hD : D ∣ T) (r : ZMod T) :
    red (Nat.gcd_dvd_left D 4) (red hD r) = red (Nat.gcd_dvd_right D 4) (red h4 r) := by
  have : (red (Nat.gcd_dvd_left D 4)).comp (red hD) =
      (red (Nat.gcd_dvd_right D 4)).comp (red h4) := RingHom.ext_zmod _ _
  exact DFunLike.congr_fun this r

/-- One unit: the survivors among the shifts of a class, as a multiple of its survival factor. -/
theorem unit_factor {D : ℕ} [NeZero D] (E : Finset (ZMod D)) (r' : ZMod D) (s : ZMod 4)
    (hr : red (Nat.gcd_dvd_left D 4) r' = red (Nat.gcd_dvd_right D 4) s)
    (c : ZMod (Nat.gcd D 4)) :
    ∑ x ∈ fib D c, (if r' - x ∉ E then (1 : ℝ) else 0) =
      ((D / Nat.gcd D 4 : ℕ) : ℝ) * survivalFactor D E s c := by
  have hcard : #(fib D c) = D / Nat.gcd D 4 := card_fiber_red (Nat.gcd_dvd_left D 4) c
  have hdiv : D = Nat.gcd D 4 * (D / Nat.gcd D 4) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left D 4)).symm
  have hN : (0 : ℝ) < ((D / Nat.gcd D 4 : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne D)) (Nat.gcd_dvd_left D 4))
      (Nat.pos_of_ne_zero (NeZero.ne _))
  have hg : (Nat.gcd D 4 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hD' : (D : ℝ) = (Nat.gcd D 4 : ℝ) * ((D / Nat.gcd D 4 : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  have hsplit : ∀ x : ZMod D,
      (if r' - x ∉ E then (1 : ℝ) else 0) = 1 - if r' - x ∈ E then 1 else 0 := by
    intro x; by_cases h : r' - x ∈ E <;> simp [h]
  have hbij : #{x ∈ fib D c | r' - x ∈ E} =
      #{x ∈ E | red (Nat.gcd_dvd_left D 4) x = red (Nat.gcd_dvd_right D 4) s - c} := by
    refine Finset.card_bij (fun x _ => r' - x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨hx.2, ?_⟩
      rw [map_sub, hr, hx.1]
    · intro x _ y _ hxy
      exact sub_right_inj.mp hxy
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨r' - y, ?_, by ring⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by simpa using hy.1⟩
      rw [map_sub, hr, hy.2]; ring
  simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_boole, nsmul_eq_mul,
    mul_one]
  rw [hcard, hbij]
  unfold survivalFactor
  rw [hD']
  have e : (Nat.gcd D 4 : ℝ) / ((Nat.gcd D 4 : ℝ) * ((D / Nat.gcd D 4 : ℕ) : ℝ)) =
      1 / ((D / Nat.gcd D 4 : ℕ) : ℝ) := by
    field_simp
  rw [e, mul_sub, mul_one, ← mul_assoc, mul_one_div_cancel hN.ne', one_mul]

theorem survivors_eq_sum {T n : ℕ} (D : Fin n → ℕ) (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T))
    (E : ∀ u, Finset (ZMod (D u))) (t : ∀ u, ZMod (D u)) :
    (survivors D hD R E t : ℝ) =
      ∑ r ∈ R, ∏ u, (if red (hD u) r - t u ∉ E u then (1 : ℝ) else 0) := by
  unfold survivors
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · exact (Finset.prod_eq_one fun u _ => ite_eq_left (h u)).symm
  · obtain ⟨u, hu⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)).symm

theorem sum_by_class {T : ℕ} (h4 : 4 ∣ T) (R : Finset (ZMod T)) (G : ZMod 4 → ℝ) :
    ∑ r ∈ R, G (red h4 r) = ∑ s : ZMod 4, (profile h4 R s : ℝ) * G s := by
  rw [← Finset.sum_fiberwise R (red h4) (fun r => G (red h4 r))]
  refine Finset.sum_congr rfl fun s _ => ?_
  have : ∀ r ∈ ({r ∈ R | red h4 r = s} : Finset (ZMod T)), G (red h4 r) = G s :=
    fun r hr => by rw [(Finset.mem_filter.mp hr).2]
  rw [Finset.sum_congr rfl this]
  simp [profile]

theorem cls_fiber {n : ℕ} (D : Fin n → ℕ) [∀ u, NeZero (D u)] (c : ∀ u, ZMod (Nat.gcd (D u) 4)) :
    ({t | cls D t = c} : Finset (∀ u, ZMod (D u))) = Fintype.piFinset (fun u => fib (D u) (c u)) := by
  ext t
  simp [cls, Fintype.mem_piFinset, funext_iff]

theorem fiber_sum {T n : ℕ} (h4 : 4 ∣ T) (D : Fin n → ℕ) [∀ u, NeZero (D u)]
    (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T)) (E : ∀ u, Finset (ZMod (D u)))
    (c : ∀ u, ZMod (Nat.gcd (D u) 4)) :
    ∑ t ∈ ({t | cls D t = c} : Finset (∀ u, ZMod (D u))), (survivors D hD R E t : ℝ) =
      (∏ u, ((D u / Nat.gcd (D u) 4 : ℕ) : ℝ)) *
        ∑ s : ZMod 4, (profile h4 R s : ℝ) * ∏ u, survivalFactor (D u) (E u) s (c u) := by
  have h1 : ∀ r ∈ R,
      ∑ t ∈ Fintype.piFinset (fun u => fib (D u) (c u)),
          ∏ u, (if red (hD u) r - t u ∉ E u then (1 : ℝ) else 0) =
        (∏ u, ((D u / Nat.gcd (D u) 4 : ℕ) : ℝ)) *
          ∏ u, survivalFactor (D u) (E u) (red h4 r) (c u) := by
    intro r _
    calc ∑ t ∈ Fintype.piFinset (fun u => fib (D u) (c u)),
          ∏ u, (if red (hD u) r - t u ∉ E u then (1 : ℝ) else 0)
        = ∏ u, ∑ x ∈ fib (D u) (c u), (if red (hD u) r - x ∉ E u then (1 : ℝ) else 0) :=
          (Finset.prod_univ_sum (fun u => fib (D u) (c u))
            (fun u x => if red (hD u) r - x ∉ E u then (1 : ℝ) else 0)).symm
      _ = ∏ u, (((D u / Nat.gcd (D u) 4 : ℕ) : ℝ) *
            survivalFactor (D u) (E u) (red h4 r) (c u)) :=
          Finset.prod_congr rfl fun u _ =>
            unit_factor (E u) (red (hD u) r) (red h4 r) (red_comp h4 (hD u) r) (c u)
      _ = _ := Finset.prod_mul_distrib
  rw [cls_fiber]
  simp_rw [survivors_eq_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl h1, ← Finset.mul_sum]
  congr 1
  exact sum_by_class h4 R (fun s => ∏ u, survivalFactor (D u) (E u) s (c u))

theorem exactAvg_le_profileAvg {T n : ℕ} (h4 : 4 ∣ T) (D : Fin n → ℕ) [∀ u, NeZero (D u)]
    (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T)) (E : ∀ u, Finset (ZMod (D u))) (φ : ℝ → ℝ)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) :
    exactAvg D hD R E φ ≤ profileAvg h4 D R E φ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∏ u, D u / Nat.gcd (D u) 4 := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hN]
    exact Finset.prod_pos fun u _ => Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_right _ (by norm_num))
  have hNr : (N : ℝ) = ∏ u, ((D u / Nat.gcd (D u) 4 : ℕ) : ℝ) := by rw [hN, Nat.cast_prod]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hfibN : ∀ c, #{t | cls D t = c} = N := by
    intro c
    rw [cls_fiber, Fintype.card_piFinset, hN]
    exact Finset.prod_congr rfl fun u _ => card_fiber_red _ _
  have hJ := jensen_fibers (cls D) N hNpos hfibN (fun t => (survivors D hD R E t : ℝ))
    (fun t => Nat.cast_nonneg _) φ hφ
  have hprod : ∏ u, (D u : ℝ) = N * ∏ u, (Nat.gcd (D u) 4 : ℝ) := by
    rw [hNr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    have := (Nat.div_mul_cancel (Nat.gcd_dvd_left (D u) 4)).symm
    exact_mod_cast this
  have hsum : ∑ c : (∀ u, ZMod (Nat.gcd (D u) 4)),
        φ ((∑ t ∈ ({t | cls D t = c} : Finset (∀ u, ZMod (D u))), (survivors D hD R E t : ℝ)) / N) =
      ∑ c : (∀ u, ZMod (Nat.gcd (D u) 4)),
        φ (∑ s : ZMod 4, (profile h4 R s : ℝ) * ∏ u, survivalFactor (D u) (E u) s (c u)) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    rw [fiber_sum h4 D hD R E c, ← hNr]
    exact mul_div_cancel_left₀ _ hNne
  unfold exactAvg profileAvg
  rw [hprod]
  calc (∑ t, φ (survivors D hD R E t : ℝ)) / (N * ∏ u, (Nat.gcd (D u) 4 : ℝ))
      ≤ (N * ∑ c : (∀ u, ZMod (Nat.gcd (D u) 4)),
          φ ((∑ t ∈ ({t | cls D t = c} : Finset (∀ u, ZMod (D u))),
            (survivors D hD R E t : ℝ)) / N)) / (N * ∏ u, (Nat.gcd (D u) 4 : ℝ)) := by
        gcongr
    _ = (∑ c : (∀ u, ZMod (Nat.gcd (D u) 4)),
          φ ((∑ t ∈ ({t | cls D t = c} : Finset (∀ u, ZMod (D u))),
            (survivors D hD R E t : ℝ)) / N)) / ∏ u, (Nat.gcd (D u) 4 : ℝ) :=
        mul_div_mul_left _ _ hNne
    _ = _ := by rw [hsum]

end RomanoffProfile

