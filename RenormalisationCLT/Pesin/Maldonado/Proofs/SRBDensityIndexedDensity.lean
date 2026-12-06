import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityKernel

/-! Interpret normalized reference identities as pairwise densities on the quotient. -/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]

/-- A conull set that is saturated along each plaque contains almost every
whole plaque of a disintegration. -/
theorem ae_plaque_subset_of_saturated_conull
    (ν : Measure A) (κ : Kernel A X) [IsMarkovKernel κ]
    {μ : Measure X} (hμ : μ = κ ∘ₘ ν)
    (W : A → Set X) (hSupp : ∀ a, ∀ᵐ x ∂κ a, x ∈ W a)
    (Z : Set X) (hZ : μ Zᶜ = 0)
    (hSat : ∀ a, ∀ x ∈ W a, x ∈ Z → W a ⊆ Z) : ∀ᵐ a ∂ν, W a ⊆ Z := by
  have hAE : ∀ᵐ x ∂(κ ∘ₘ ν), x ∈ Z := hμ ▸ ae_iff.mpr hZ
  filter_upwards [Measure.ae_ae_of_ae_bind κ.aemeasurable hAE] with a ha
  obtain ⟨x, hx, hxZ⟩ := ((hSupp a).and ha).exists
  exact hSat a x hx hxZ

/-- The normalized formula almost everywhere in the total measure gives
the pairwise density formula almost everywhere in the plaque marginal. -/
theorem ae_plaque_withDensity_of_normalizeReference
    (ν : Measure A) (κ : Kernel A X) [IsMarkovKernel κ]
    {μ vol : Measure X} (hμ : μ = κ ∘ₘ ν)
    (S : A → Set X) (idx : X → A)
    (hS : ∀ a, ∀ᵐ y ∂κ a, y ∈ S a ∧ idx y = a)
    {g : X → X} (hg : Measurable g) {φ : X → ℝ} (hφ : Measurable φ)
    (hRef : ∀ᵐ x ∂μ, κ (idx x) = normalizeReference
      ((vol.restrict (S (idx x))).withDensity (backwardJacWeight g φ x)))
    (hSum : ∀ᵐ a ∂ν, ∀ y ∈ S a, ∀ z ∈ S a, Summable (backwardLogJacTerm g φ y z)) :
    ∀ᵐ a ∂ν, ∃ ρ : X → ℝ≥0∞, κ a = (vol.restrict (S a)).withDensity ρ ∧
      ∀ y ∈ S a, ∀ z ∈ S a, ρ y = backwardJacWeight g φ z y * ρ z := by
  have hTot := Measure.ae_ae_of_ae_bind κ.aemeasurable (hμ ▸ hRef)
  filter_upwards [hTot, hSum] with a hA hT
  obtain ⟨x, hx, hxS, hIdx⟩ := (hA.and (hS a)).exists
  rw [hIdx] at hx
  rw [hx]
  exact normalizeReference_backwardJacWeight_hasDensity hg hφ (vol.restrict (S a)) (S a) x hT hxS

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
