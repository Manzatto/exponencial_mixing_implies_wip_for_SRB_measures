import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityCocycle
import Mathlib.MeasureTheory.Measure.Continuity

/-! Recover a normalized plaque measure from an increasing exhaustion. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X : Type*} [MeasurableSpace X]

/-- A finite measure of positive mass can be normalized by taking the
pointwise limit of the normalized restrictions along any increasing
exhaustion covering almost every point. -/
theorem tendsto_normalizeReference_restrict_apply {ν : Measure X} [IsFiniteMeasure ν]
    (hν : ν univ ≠ 0) {S : ℕ → Set X} (hS : Monotone S)
    (hCover : ∀ᵐ x ∂ν, x ∈ ⋃ n, S n) {B : Set X} (hB : MeasurableSet B) :
    Tendsto (fun n => normalizeReference (ν.restrict (S n)) B) atTop
      (𝓝 (normalizeReference ν B)) := by
  have hFull : ν.restrict (⋃ n, S n) = ν := Measure.restrict_eq_self_of_ae_mem hCover
  have hUniv : ν (⋃ n, S n) = ν univ := by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun m : Measure X => m univ) hFull
  have hInter : ν (⋃ n, B ∩ S n) = ν B := by
    rw [← inter_iUnion, ← Measure.restrict_apply hB, hFull]
  have hMass : Tendsto (fun n => ν (S n)) atTop (𝓝 (ν univ)) := by
    change Tendsto (⇑ν ∘ S) atTop (𝓝 (ν univ))
    simpa only [Function.comp_apply, hUniv] using tendsto_measure_iUnion_atTop (μ := ν) hS
  have hApply : Tendsto (fun n => ν (B ∩ S n)) atTop (𝓝 (ν B)) := by
    change Tendsto (⇑ν ∘ (fun n => B ∩ S n)) atTop (𝓝 (ν B))
    simpa only [Function.comp_apply, hInter] using
      tendsto_measure_iUnion_atTop (μ := ν) (s := fun n => B ∩ S n)
        (fun _ _ h => inter_subset_inter_right _ (hS h))
  have hInv : Tendsto (fun n => (ν (S n))⁻¹) atTop (𝓝 ((ν univ)⁻¹)) :=
    tendsto_inv_iff.mpr hMass
  simpa only [normalizeReference, _root_.smul_apply, smul_eq_mul,
    Measure.restrict_apply hB, Measure.restrict_apply_univ] using
      ENNReal.Tendsto.mul hInv (Or.inr (measure_ne_top _ _)) hApply
        (Or.inr (ENNReal.inv_ne_top.mpr hν))

/-- Equality of normalized measures on the cuts of an increasing
exhaustion implies equality of the normalized measures on the whole plaque. -/
theorem normalizeReference_eq_of_exhaustion {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ univ ≠ 0) (hν : ν univ ≠ 0) {S : ℕ → Set X} (hS : Monotone S)
    (hμCover : ∀ᵐ x ∂μ, x ∈ ⋃ n, S n) (hνCover : ∀ᵐ x ∂ν, x ∈ ⋃ n, S n)
    (hEq : ∀ᶠ n in atTop, normalizeReference (μ.restrict (S n)) =
      normalizeReference (ν.restrict (S n))) :
    normalizeReference μ = normalizeReference ν := by
  ext B hB
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_normalizeReference_restrict_apply hμ hS hμCover hB)
    (tendsto_normalizeReference_restrict_apply hν hS hνCover hB)
    (hEq.mono fun _ h => congrArg (fun m : Measure X => m B) h)

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
