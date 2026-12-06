import RenormalisationCLT.Pesin.Maldonado.Basic

/-! Holonomy comparisons with local bounds on horizontal derivatives. -/

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace RenormalisationCLT.Pesin.Maldonado

/-- A holonomy comparison between smooth horizontal graphs whose slopes
are controlled on the horizontal base of the box. -/
def HolonomyJacBoundOn {du ds : ℕ} (𝓛 : Set (Set (Coord du ds))) (A η : ℝ)
    (c : Coord du ds) (ξ r : ℝ) : Prop :=
  ∀ g₁ g₂ : Eu du → Eu ds, ContDiff ℝ 1 g₁ → ContDiff ℝ 1 g₂ →
    (∀ a ∈ chartCube c.1 ξ, ‖fderiv ℝ g₁ a‖ ≤ A) →
    (∀ a ∈ chartCube c.1 ξ, ‖fderiv ℝ g₂ a‖ ≤ A) →
    (∀ a ∈ chartCube c.1 ξ, g₁ a ∈ chartCube c.2 r ∧ g₂ a ∈ chartCube c.2 r) →
    HolonomyJacClose 𝓛 η c ξ g₁ g₂

/-- The local derivative contract implies the global Hölder test version. -/
theorem HolonomyJacBoundOn.toHolonomyJacBound {du ds : ℕ} {𝓛 : Set (Set (Coord du ds))}
    {γ A η : ℝ} {c : Coord du ds} {ξ r : ℝ} (h : HolonomyJacBoundOn 𝓛 A η c ξ r) :
    HolonomyJacBound 𝓛 γ A η c ξ r := by
  intro g₁ g₂ hg₁ hg₂ hD₁ hD₂ hIn
  exact h g₁ g₂ hg₁.1 hg₂.1 (fun a _ => hD₁ a) (fun a _ => hD₂ a) hIn

end RenormalisationCLT.Pesin.Maldonado
