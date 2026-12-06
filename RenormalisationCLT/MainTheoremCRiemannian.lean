import RenormalisationCLT.MainTheoremC
import RenormalisationCLT.MainTheorems
import RenormalisationCLT.Manifold.CompactChartRegularity
import RenormalisationCLT.Manifold.HigherOrderMixing
import RenormalisationCLT.Manifold.RiemannianModel

/-! Theorem C for compact connected Riemannian manifolds. -/

open Bundle Filter MeasureTheory Topology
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

/-- **Theorem C** for a compact connected Riemannian manifold and any positive real
regularity order in (EM), including its scalar central limit theorem. -/
theorem Theorem_C_Riemannian
    (T : M ≃ₘ^1⟮I, I⟯ M) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (C : Manifold.CompactChartCover I M)
    {α : ℝ} (hα : 0 < α) (hMix : C.ExpMixingReal α T μ)
    (f : M → ℝ) (hf : if α < 1 then IsHolder α f else Pesin.IsContMDiffReal I 𝓘(ℝ) α f)
    (hf0 : ∫ x, f x ∂μ = 0) :
    let W := polygonal T f
    let U (m : ℕ) (x : M) : PathSpace :=
      ⟨fun t : unitInterval => W m ((T.symm : M → M)^[m] x) t,
        (W m ((T.symm : M → M)^[m] x)).continuous⟩
    let V (m : ℕ) (x : M) : PathSpace :=
      ⟨fun t : unitInterval => W m x t, (W m x).continuous⟩
    let AI := Tendsto (fun m : ℕ => dBLProdSum
      (μ.map (fun x => (U m x, V m x)))
      ((law μ (W m) : Measure PathSpace).prod (law μ (W m) : Measure PathSpace))) atTop (𝓝 0)
    (AI ↔ ∃ P : ProbabilityMeasure PathSpace,
      IsBrownianLaw (Real.sqrt (greenKubo T μ f)) (P : Measure PathSpace) ∧
      Tendsto (fun n => law μ (W n)) atTop (𝓝 P)) ∧
    (AI → Tendsto (fun n : ℕ => law μ (fun x => birkhoffSum T f n x / Real.sqrt n))
      atTop (𝓝 (gaussian (greenKubo T μ f)))) := by
  let b := min α 1
  have hb : 0 < b := lt_min hα zero_lt_one
  have hb1 : b ≤ 1 := min_le_right _ _
  have hfb : IsHolder b f := by
    by_cases ha : α < 1
    · simpa [b, min_eq_left ha.le, ha] using hf
    · rw [ite_eq_right ha] at hf
      rw [show b = 1 from min_eq_right (le_of_not_gt ha)]
      obtain ⟨A, K, hK, hChart⟩ := Manifold.exists_compactChartCover_with_chartDerivativeBound
        (I := I) (M := M)
      obtain ⟨B, hB⟩ := A.exists_normLE_of_contMDiff
        (hf.contMDiff I 𝓘(ℝ) (k := 1) (by simpa using le_of_not_gt ha))
      exact ⟨_, A.holderNormLE_one_of_normLE hK hChart le_rfl hB⟩
  obtain ⟨C₀, c, hc, hEM⟩ := C.expMixing_holder_of_real hα hb hb1 hμ.measurable hMix
  obtain ⟨K, hK⟩ := Manifold.exists_lipschitzWith_of_contMDiff_self (I := I) T T.contMDiff
  let system := mkEMSystem T.toHomeomorph K hK μ hμ b C₀ c hb hb1 hc hEM
  let S : Standing M := { system with f := f, f_holder := hfb, f_centred := hf0 }
  exact ⟨asymptoticallyIndependent_iff_wip S, clt_of_asymptoticallyIndependent_prodSum S⟩

end RenormalisationCLT
