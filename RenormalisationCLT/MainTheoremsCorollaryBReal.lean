import RenormalisationCLT.MainTheoremsCorollaryB
import RenormalisationCLT.Manifold.HigherOrderMixing
import RenormalisationCLT.Pesin.Defs.RealDiffeomorph

/-! The Riemannian corollary with a real-order mixing norm. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Manifold Bundle
open scoped ENNReal ContDiff Manifold

namespace RenormalisationCLT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Corollary B** when mixing is given in any positive real-order
regularity norm, including every integer differentiability norm. -/
theorem Corollary_B_Riemannian_of_real_mixing {β : ℝ}
    (T : Pesin.C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hinv : MeasurePreserving T μ μ)
    (hac : μ ≪ μH[(Module.finrank ℝ E : ℝ)]) (C : Manifold.CompactChartCover I M)
    {α : ℝ} (hα : 0 < α) (hMix : C.ExpMixingReal α T μ) :
    letI : Nonempty M := nonempty_of_isProbabilityMeasure μ
    letI : PathConnectedSpace M := Manifold.pathConnectedSpace_of_riemannian_metric (I := I)
    Pesin.IsSRB I β T.toHomeomorph μ ∧
    (∀ b ∈ Ioc (0 : ℝ) 1, ∀ f : M → ℝ, IsHolder b f → ∫ x, f x ∂μ = 0 →
      Tendsto (fun n : ℕ => law μ (fun x => birkhoffSum T f n x / Real.sqrt n)) atTop
        (𝓝 (gaussian (greenKubo T μ f))) ∧
      ∃ Q : ProbabilityMeasure PathSpace,
        IsBrownianLaw (Real.sqrt (greenKubo T μ f)) (Q : Measure PathSpace) ∧
        Tendsto (fun n : ℕ => law μ (polygonal T f n)) atTop (𝓝 Q)) ∧
    ∃ f₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f₀ ∧ ∫ x, f₀ x ∂μ = 0 ∧ 0 < greenKubo T μ f₀ := by
  obtain ⟨g, hg, hMetric⟩ := (inferInstance :
    IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
  let : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := ⟨g, hg.continuous, hMetric⟩
  have hEM := C.expMixing_holder_of_real hα (b := 1) zero_lt_one le_rfl hinv.measurable hMix
  exact Corollary_B_Riemannian I T μ hinv hac zero_lt_one le_rfl hEM

/-- **Corollary B** with the dynamics and the mixing norm specified in
the manuscript's real regularity convention. -/
theorem Corollary_B_Riemannian_of_real_orders {s : ℝ}
    (T : M ≃ₘ^1⟮I, I⟯ M) (hs : 1 < s) (hT : Pesin.IsContMDiffReal I I s T)
    (hInv : Pesin.IsContMDiffReal I I s T.symm) (μ : Measure M)
    [IsProbabilityMeasure μ] (hinv : MeasurePreserving T μ μ)
    (hac : μ ≪ μH[(Module.finrank ℝ E : ℝ)]) (C : Manifold.CompactChartCover I M)
    {α : ℝ} (hα : 0 < α) (hMix : C.ExpMixingReal α T μ) :
    letI : Nonempty M := nonempty_of_isProbabilityMeasure μ
    letI : PathConnectedSpace M := Manifold.pathConnectedSpace_of_riemannian_metric (I := I)
    Pesin.IsSRB I (min 1 (s - 1)) T.toHomeomorph μ ∧
    (∀ b ∈ Ioc (0 : ℝ) 1, ∀ f : M → ℝ, IsHolder b f → ∫ x, f x ∂μ = 0 →
      Tendsto (fun n : ℕ => law μ (fun x => birkhoffSum T f n x / Real.sqrt n)) atTop
        (𝓝 (gaussian (greenKubo T μ f))) ∧
      ∃ Q : ProbabilityMeasure PathSpace,
        IsBrownianLaw (Real.sqrt (greenKubo T μ f)) (Q : Measure PathSpace) ∧
        Tendsto (fun n : ℕ => law μ (polygonal T f n)) atTop (𝓝 Q)) ∧
    ∃ f₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f₀ ∧ ∫ x, f₀ x ∂μ = 0 ∧ 0 < greenKubo T μ f₀ :=
  Corollary_B_Riemannian_of_real_mixing I
    (Pesin.C1PlusHolderDiffeo.ofContMDiffRealAboveOne T hs hT hInv) μ hinv hac C hα hMix

end RenormalisationCLT
