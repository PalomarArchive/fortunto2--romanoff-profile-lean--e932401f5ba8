module

public import RomanoffProfile.ExactProfile
public import RomanoffProfile.ProfileJensen

@[expose] public section

/-! # Main theorem: exact average ≤ exact-profile bound ≤ Jensen bound -/

namespace RomanoffProfile

theorem exact_le_profile_le_jensen' {T n : ℕ} (h4 : 4 ∣ T) (D : Fin n → ℕ) [∀ u, NeZero (D u)]
    (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T)) (E : ∀ u, Finset (ZMod (D u))) (φ : ℝ → ℝ)
    (hφ : ConcaveOn ℝ (Set.Ici 0) φ) :
    exactAvg D hD R E φ ≤ profileAvg h4 D R E φ ∧
      profileAvg h4 D R E φ ≤ jensenBound D R E φ :=
  ⟨exactAvg_le_profileAvg h4 D hD R E φ hφ, profileAvg_le_jensenBound h4 D R E φ hφ⟩

theorem exact_le_profile_le_jensen_erdos' {T n : ℕ} (h4 : 4 ∣ T) (D : Fin n → ℕ)
    [∀ u, NeZero (D u)] (hD : ∀ u, D u ∣ T) (R : Finset (ZMod T))
    (E : ∀ u, Finset (ZMod (D u))) (κ : ℝ) :
    exactAvg D hD R E (erdosPhi κ) ≤ profileAvg h4 D R E (erdosPhi κ) ∧
      profileAvg h4 D R E (erdosPhi κ) ≤ jensenBound D R E (erdosPhi κ) :=
  exact_le_profile_le_jensen' h4 D hD R E _ (erdosPhi_concave κ)

end RomanoffProfile
