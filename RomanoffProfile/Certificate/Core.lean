module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

/-! Kernel-checkable certificate machinery: primality by trial division and
`orderOf (2 : ZMod q) = n` from a factorization of `n`.  Pure kernel evaluation,
no `native_decide`. -/

namespace RomanoffProfile.Cert

/-- No `m` in `[d, d+f)` with `m*m ≤ q` divides `q`.  Stops once `d*d > q`. -/
def noDivTo (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if q < d * d then true else (q % d != 0) && noDivTo q f (d + 1)

theorem noDivTo_sound (q : ℕ) : ∀ (f d : ℕ), noDivTo q f d = true →
    ∀ m, d ≤ m → m < d + f → m * m ≤ q → ¬ m ∣ q := by
  intro f
  induction f with
  | zero => intro d _ m h1 h2 _; omega
  | succ f ih =>
    intro d h m hdm hm hmq hdvd
    simp only [noDivTo] at h
    split_ifs at h with hlt
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h.2 m hlt' (by omega) hmq hdvd

/-- Primality by trial division up to `√q` (fuel `q`). -/
def isPrimeB (q : ℕ) : Bool := decide (2 ≤ q) && noDivTo q q 2

theorem isPrimeB_sound {q : ℕ} (h : isPrimeB q = true) : q.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hm := Nat.minFac_prime (show q ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < q by omega) hnp
  have hd := Nat.minFac_dvd q
  have h2m := hm.two_le
  have hmm : q.minFac * q.minFac ≤ q := by simpa [sq] using hsq
  have hle : q.minFac ≤ q.minFac * q.minFac := Nat.le_mul_self _
  exact noDivTo_sound q q 2 h _ h2m (by omega) hmm hd

/-- Product of prime powers. -/
def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: t => p ^ e * prodF t

theorem exists_factor {r : ℕ} (hr : r.Prime) :
    ∀ (l : List (ℕ × ℕ)), (l.all fun x => isPrimeB x.1) = true → r ∣ prodF l →
      ∃ x ∈ l, x.1 = r := by
  intro l
  induction l with
  | nil =>
    intro _ h
    simp [prodF] at h
    exact absurd h hr.one_lt.ne'
  | cons x t ih =>
    obtain ⟨p, e⟩ := x
    intro hall hdvd
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hp := isPrimeB_sound hall.1
    simp only [prodF] at hdvd
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h | h
    · exact ⟨(p, e), List.mem_cons_self, ((Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow h)).symm⟩
    · obtain ⟨y, hy, hyr⟩ := ih hall.2 h
      exact ⟨y, List.mem_cons_of_mem _ hy, hyr⟩

/-- Certificate entry `(q, n, factorization of n)`. -/
abbrev Entry := ℕ × ℕ × List (ℕ × ℕ)

def ordB (q n : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  isPrimeB q && decide (0 < n) && (prodF fs == n) && (fs.all fun x => isPrimeB x.1) &&
    (2 ^ n % q == 1) && (fs.all fun x => 2 ^ (n / x.1) % q != 1)

theorem ordB_sound {q n : ℕ} {fs : List (ℕ × ℕ)} (h : ordB q n fs = true) :
    q.Prime ∧ orderOf (2 : ZMod q) = n := by
  simp only [ordB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hq, _hn⟩, hprod⟩, hfp⟩, hpow⟩, hnot⟩ := h
  have hqp := isPrimeB_sound hq
  have hq1 : 1 < q := hqp.one_lt
  refine ⟨hqp, orderOf_eq_of_pow_and_pow_div_prime ?_ ?_⟩
  · have : ((2 ^ n : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 (by rw [hpow, Nat.mod_eq_of_lt hq1])
    simpa using this
  · intro r hr hrn hone
    obtain ⟨x, hx, rfl⟩ := exists_factor hr fs hfp (hprod ▸ hrn)
    have h1 : ((2 ^ (n / x.1) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using hone
    have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
    rw [Nat.mod_eq_of_lt hq1] at h2
    have := List.all_eq_true.1 hnot x hx
    simp only [bne_iff_ne, ne_eq] at this
    exact this h2

def checkAll (l : List Entry) : Bool := l.all fun x => ordB x.1 x.2.1 x.2.2

/-- Every entry satisfies the spec. -/
def AllSpec (l : List Entry) : Prop :=
  ∀ x ∈ l, x.1.Prime ∧ orderOf (2 : ZMod x.1) = x.2.1

theorem checkAll_sound {l : List Entry} (h : checkAll l = true) : AllSpec l := by
  intro x hx
  exact ordB_sound (List.all_eq_true.1 h x hx)

theorem AllSpec.append {a b : List Entry} (ha : AllSpec a) (hb : AllSpec b) : AllSpec (a ++ b) := by
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h

/-- The `(q, ord)` projection of an entry list. -/
def proj (l : List Entry) : List (ℕ × ℕ) := l.map fun x => (x.1, x.2.1)

theorem spec_proj {l : List Entry} (h : AllSpec l) :
    ∀ p ∈ proj l, p.1.Prime ∧ orderOf (2 : ZMod p.1) = p.2 := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
  exact h x hx

end RomanoffProfile.Cert
