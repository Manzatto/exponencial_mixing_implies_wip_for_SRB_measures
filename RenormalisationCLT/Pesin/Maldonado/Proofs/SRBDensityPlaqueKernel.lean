import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! A jointly measurable area density gives a measurable kernel of plaque volumes. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]

/-- Parametrize a family of measures by a joint domain, a density on that
domain, and a map from the parameters to the ambient space. -/
theorem exists_kernel_map_restrict_withDensity
    (m : Measure X) [SFinite m] {D : Set (A × X)} (hD : MeasurableSet D)
    {J : A × X → ℝ≥0∞} (hJ : Measurable J) (hJfin : ∀ z, J z ≠ ∞)
    {φ : A × X → Y} (hφ : Measurable φ) :
    ∃ K : Kernel A Y, IsSFiniteKernel K ∧ ∀ a,
      K a = ((m.restrict {x | (a, x) ∈ D}).withDensity (fun x => J (a, x))).map
        (fun x => φ (a, x)) := by
  let w (a : A) (x : X) := D.indicator J (a, x)
  have hw : Measurable (Function.uncurry w) := hJ.indicator hD
  have hwfin (a : A) (x : X) : w a x ≠ ∞ := by
    dsimp only [w]
    by_cases h : (a, x) ∈ D
    · rw [indicator_of_mem h]
      exact hJfin _
    · rw [indicator_of_notMem h]
      exact ENNReal.zero_ne_top
  let L := (Kernel.const A m).withDensity w
  have : IsSFiniteKernel L := Kernel.IsSFiniteKernel.withDensity _ hwfin
  let K := (Kernel.id ×ₖ L).map φ
  refine ⟨K, inferInstance, fun a => ?_⟩
  change ((Kernel.id ×ₖ L).map φ) a = _
  rw [Kernel.map_apply _ hφ, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map hφ measurable_prodMk_left]
  change (L a).map (fun x => φ (a, x)) = _
  have hL : L a = (m.restrict {x | (a, x) ∈ D}).withDensity (fun x => J (a, x)) := by
    change Kernel.withDensity (Kernel.const A m) w a = _
    rw [Kernel.withDensity_apply _ hw, Kernel.const_apply]
    exact withDensity_indicator (measurable_prodMk_left hD) _
  rw [hL]

/-- An area formula on parameter sets is also an equality of measures on
the ambient space. -/
theorem map_weighted_parameter_eq_hausdorff_plaque [MetricSpace Y] [BorelSpace Y]
    (m : Measure X) (d : ℝ) {U : Set X} (hU : MeasurableSet U) {φ : X → Y} (hφ : Measurable φ)
    {J : X → ℝ≥0∞}
    (hArea : ∀ s, s ⊆ U → MeasurableSet s →
      μH[d] (φ '' s) = ∫⁻ x in s, J x ∂m) :
    ((m.restrict U).withDensity J).map φ = (μH[d] : Measure Y).restrict (φ '' U) := by
  ext s hs
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs),
    Measure.restrict_restrict (hφ hs), Measure.restrict_apply hs,
    ← hArea _ inter_subset_right ((hφ hs).inter hU)]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxd⟩, rfl⟩
    exact ⟨hx, ⟨x, hxd, rfl⟩⟩
  · rintro ⟨hy, ⟨x, hx, rfl⟩⟩
    exact ⟨x, ⟨hy, hx⟩, rfl⟩

/-- The area formula identifies the kernel of parameter densities with the
Hausdorff volumes of the corresponding plaques. -/
theorem exists_hausdorff_plaqueKernel [MetricSpace Y] [BorelSpace Y]
    (m : Measure X) [SFinite m] (d : ℝ) {D : Set (A × X)} (hD : MeasurableSet D)
    {J : A × X → ℝ≥0∞} (hJ : Measurable J) (hJfin : ∀ z, J z ≠ ∞)
    {φ : A × X → Y} (hφ : Measurable φ)
    (hArea : ∀ a s, s ⊆ {x | (a, x) ∈ D} → MeasurableSet s →
      μH[d] ((fun x => φ (a, x)) '' s) = ∫⁻ x in s, J (a, x) ∂m) :
    ∃ K : Kernel A Y, IsSFiniteKernel K ∧ ∀ a,
      K a = (μH[d] : Measure Y).restrict ((fun x => φ (a, x)) '' {x | (a, x) ∈ D}) := by
  obtain ⟨K, hKf, hK⟩ := exists_kernel_map_restrict_withDensity m hD hJ hJfin hφ
  refine ⟨K, hKf, ?_⟩
  intro a
  rw [hK a]
  exact map_weighted_parameter_eq_hausdorff_plaque m d (measurable_prodMk_left hD)
    (hφ.comp measurable_prodMk_left) (hArea a)

private theorem withDensity_map_eq_map_withDensity_comp {m : Measure X} {f : X → Y}
    (hf : Measurable f) {J : Y → ℝ≥0∞} (hJ : Measurable J) :
    (m.map f).withDensity J = (m.withDensity (J ∘ f)).map f := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.restrict_map hf hs, lintegral_map hJ hf,
    Measure.map_apply hf hs, withDensity_apply _ (hf hs)]
  rfl

/-- Transport the original plaque volume weighted by a tangential Jacobian.
The two area densities are computed in the same parameters. The incoming
area density times the tangential Jacobian must equal the outgoing density. -/
theorem map_withDensity_hausdorff_plaque
    [MetricSpace Y] [BorelSpace Y] {Z : Type*} [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    (m : Measure X) (d : ℝ) {U : Set X} (hU : MeasurableSet U)
    {f : X → Y} (hf : Measurable f) {T : Y → Z} (hT : Measurable T)
    {J₀ J₁ : X → ℝ≥0∞} (hJ₀ : Measurable J₀)
    {J : Y → ℝ≥0∞} (hJ : Measurable J)
    (hArea₀ : ∀ s, s ⊆ U → MeasurableSet s →
      μH[d] (f '' s) = ∫⁻ x in s, J₀ x ∂m)
    (hArea₁ : ∀ s, s ⊆ U → MeasurableSet s →
      μH[d] ((T ∘ f) '' s) = ∫⁻ x in s, J₁ x ∂m)
    (hJac : ∀ x ∈ U, J₀ x * J (f x) = J₁ x) :
    (((μH[d] : Measure Y).restrict (f '' U)).withDensity J).map T =
      (μH[d] : Measure Z).restrict ((T ∘ f) '' U) := by
  rw [← map_weighted_parameter_eq_hausdorff_plaque m d hU hf hArea₀,
    withDensity_map_eq_map_withDensity_comp hf hJ, Measure.map_map hT hf,
    ← map_weighted_parameter_eq_hausdorff_plaque m d hU (hT.comp hf) hArea₁,
    ← withDensity_mul _ hJ₀ (hJ.comp hf)]
  congr 1
  exact withDensity_congr_ae ((ae_restrict_iff' hU).mpr (ae_of_all _ hJac))

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
