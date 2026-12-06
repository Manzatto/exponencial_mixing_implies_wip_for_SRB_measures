import RenormalisationCLT.Section7PositiveExponent
import RenormalisationCLT.Manifold.RiemannianVolume

/-!
# Consequences of exponential mixing for absolutely continuous invariant measures

An absolutely continuous invariant measure has a positive exponent and a smooth centred
observable of positive Green–Kubo variance.
-/

open MeasureTheory Manifold Bundle
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- The two conclusions in the proof of Corollary B that follow from non-atomicity and
exponential mixing, prior to establishing the SRB property. -/
theorem positive_exponent_and_variance_of_expMixing_ac (T : M ≃ₘ^1⟮I, I⟯ M)
    (μ : Measure M) [IsProbabilityMeasure μ] (hinv : MeasurePreserving T μ μ)
    (hac : μ ≪ Manifold.riemannianVolume I)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hEM : ExpMixing α T μ) :
    Pesin.HasPositiveExponent I T μ ∧
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ ∫ x, f x ∂μ = 0 ∧ 0 < greenKubo T μ f := by
  let Mdl := Manifold.riemannianManifoldModel I M
  have hatoms (x : M) : μ {x} = 0 := hac (measure_singleton x)
  refine ⟨hasPositiveExponent_of_expMixing Mdl T μ hinv hatoms hα hα1 hEM, ?_⟩
  obtain ⟨C₀, c, hc, hmix⟩ := hEM
  obtain ⟨L, hL⟩ := Manifold.exists_lipschitzWith_of_contMDiff (I := I) (J := I) T T.contMDiff
  exact Proposition_7_3 (mkEMSystem T.toHomeomorph L hL μ hinv α C₀ c hα hα1 hc hmix) Mdl hatoms

end RenormalisationCLT
