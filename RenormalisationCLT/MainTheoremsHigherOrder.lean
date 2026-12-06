import RenormalisationCLT.MainTheoremsRiemannianHolder
import RenormalisationCLT.Manifold.HigherOrderMixing
import RenormalisationCLT.Manifold.CompactChartRegularity
import RenormalisationCLT.Pesin.Defs.HigherRegularity
import RenormalisationCLT.Pesin.Defs.RealDiffeomorph

/-! The Riemannian theorems with a higher-order correlation bound. -/

open Bundle MeasureTheory Set
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Theorem A** when exponential mixing is given in a higher-order
Hölder or integer differentiability norm. -/
theorem Theorem_A_Riemannian_of_higherOrder_mixing {β : ℝ}
    (T : Pesin.C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (hSRB : Pesin.IsSRB I β T.toHomeomorph μ)
    (C : Manifold.CompactChartCover I M) {k : ℕ} {θ : ℝ} (hθ : θ ≤ 1)
    (hMix : C.ExpMixing k θ T μ) : RiemannianTheoremAConclusions I T μ := by
  have h := C.expMixing_holder_of_higherOrder hθ hμ.measurable
    (b := 1 / 2) (by norm_num) (by norm_num) hMix
  exact Theorem_A_Riemannian_all_holder I T μ hμ hSRB (by norm_num) (by norm_num) h

/-- **Theorem 7.5** for a higher-order mixing norm on observables. The map
itself is a `C¹` diffeomorphism. -/
theorem hasPositiveExponent_of_higherOrder_mixing
    (T : M ≃ₘ^1⟮I, I⟯ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (hNoAtoms : ∀ x, μ {x} = 0)
    (C : Manifold.CompactChartCover I M) {k : ℕ} {θ : ℝ} (hθ : θ ≤ 1)
    (hMix : C.ExpMixing k θ T μ) : Pesin.HasPositiveExponent I T μ := by
  have h := C.expMixing_holder_of_higherOrder hθ hμ.measurable
    (b := 1 / 2) (by norm_num) (by norm_num) hMix
  exact hasPositiveExponent_of_expMixing (Manifold.riemannianManifoldModel I M)
    T μ hμ hNoAtoms (by norm_num) (by norm_num) h

/-- The limit laws also apply when the map and its inverse are specified
in the manuscript's real regularity convention at order at least two. -/
theorem Theorem_A_Riemannian_of_realRegularity {s : ℝ}
    (T : M ≃ₘ^1⟮I, I⟯ M) (hs : 2 ≤ s) (hT : Pesin.IsContMDiffReal I I s T)
    (hInv : Pesin.IsContMDiffReal I I s T.symm)
    (μ : Measure M) [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ)
    (hSRB : Pesin.IsSRB I 1 T.toHomeomorph μ)
    (C : Manifold.CompactChartCover I M) {k : ℕ} {θ : ℝ} (hθ : θ ≤ 1)
    (hMix : C.ExpMixing k θ T μ) : RiemannianTheoremAConclusions I T μ := by
  let D := Pesin.C1PlusHolderDiffeo.ofContMDiffReal T hs hT hInv
  have hHD : D.toHomeomorph = T.toHomeomorph :=
    Pesin.C1PlusHolderDiffeo.ofContMDiffReal_toHomeomorph T hs hT hInv
  have hD : (D : M → M) = T := congrArg (fun e : M ≃ₜ M => (e : M → M)) hHD
  exact hD ▸ Theorem_A_Riemannian_of_higherOrder_mixing I D μ
    (hD.symm ▸ hμ) (hHD.symm ▸ hSRB) C hθ (hD.symm ▸ hMix)

/-- **Theorem A** under the mixing hypothesis at any positive real
regularity exponent in the manuscript's convention. -/
theorem Theorem_A_Riemannian_of_real_mixing {β : ℝ}
    (T : Pesin.C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (hSRB : Pesin.IsSRB I β T.toHomeomorph μ)
    (C : Manifold.CompactChartCover I M) {K : ℝ} (hK : 1 ≤ K)
    (hChart : ∀ i, ∀ x ∈ (C.chart i).source, C.chart i x ∈ C.closedDomain i →
      ‖mfderiv I 𝓘(ℝ, E) (C.chart i) x‖ ≤ K)
    {α : ℝ} (hα : 0 < α) (hMix : C.ExpMixingReal α T μ) : RiemannianTheoremAConclusions I T μ := by
  have hMix' := (C.expMixingReal_iff_holder hK hChart (b := 1 / 2) hα (by norm_num)
    (by norm_num) hμ.measurable).mp hMix
  exact Theorem_A_Riemannian_all_holder I T μ hμ hSRB (by norm_num) (by norm_num) hMix'

/-- The manuscript's positive real regularity convention for observables. -/
def IsRealRegularObservable (a : ℝ) (f : M → ℝ) : Prop :=
  if a < 1 then IsHolder a f else Pesin.IsContMDiffReal I 𝓘(ℝ) a f

/-- **Theorem A** with arbitrary positive real regularity orders for the
mixing norm and for each centred observable. -/
theorem Theorem_A_Riemannian_real {β : ℝ}
    (T : Pesin.C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (hSRB : Pesin.IsSRB I β T.toHomeomorph μ)
    (C : Manifold.CompactChartCover I M) {α : ℝ} (hα : 0 < α) (hMix : C.ExpMixingReal α T μ) :
    (∀ a > 0, ∀ f : M → ℝ, IsRealRegularObservable I a f → ∫ x, f x ∂μ = 0 →
      RiemannianObservableConclusions T μ f) ∧
      ∃ f₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f₀ ∧ ∫ x, f₀ x ∂μ = 0 ∧ 0 < greenKubo T μ f₀ := by
  have hEM := C.expMixing_holder_of_real hα (b := 1) zero_lt_one le_rfl hμ.measurable hMix
  obtain ⟨hObs, hPositive⟩ := Theorem_A_Riemannian_all_holder I T μ hμ hSRB zero_lt_one le_rfl hEM
  refine ⟨?_, hPositive⟩
  intro a ha f hf hzero
  unfold IsRealRegularObservable at hf
  split at hf
  · rename_i h
    exact hObs a ⟨ha, h.le⟩ f hf hzero
  · rename_i h
    obtain ⟨A, K, hK, hChart⟩ := Manifold.exists_compactChartCover_with_chartDerivativeBound
      (I := I) (M := M)
    obtain ⟨B, hB⟩ := A.exists_normLE_of_contMDiff (hf.contMDiff I 𝓘(ℝ) (k := 1) (by simpa using le_of_not_gt h))
    exact hObs 1 ⟨zero_lt_one, le_rfl⟩ f
      ⟨_, A.holderNormLE_one_of_normLE hK hChart le_rfl hB⟩ hzero

/-- **Theorem A** with dynamics specified at any real order `s > 1`,
and with the SRB witness read at the admissible first-derivative exponent. -/
theorem Theorem_A_Riemannian_of_real_orders {s : ℝ}
    (T : M ≃ₘ^1⟮I, I⟯ M) (hs : 1 < s) (hT : Pesin.IsContMDiffReal I I s T)
    (hInv : Pesin.IsContMDiffReal I I s T.symm) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (hSRB : Pesin.IsSRB I (min 1 (s - 1)) T.toHomeomorph μ)
    (C : Manifold.CompactChartCover I M) {α : ℝ} (hα : 0 < α) (hMix : C.ExpMixingReal α T μ) :
    (∀ a > 0, ∀ f : M → ℝ, IsRealRegularObservable I a f → ∫ x, f x ∂μ = 0 →
      RiemannianObservableConclusions T μ f) ∧
      ∃ f₀ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f₀ ∧ ∫ x, f₀ x ∂μ = 0 ∧ 0 < greenKubo T μ f₀ :=
  Theorem_A_Riemannian_real I (Pesin.C1PlusHolderDiffeo.ofContMDiffRealAboveOne T hs hT hInv)
    μ hμ hSRB C hα hMix

end RenormalisationCLT
