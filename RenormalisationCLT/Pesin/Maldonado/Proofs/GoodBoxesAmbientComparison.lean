import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesAmbientUniform
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesProductSRB
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! The ambient volume comparison for small good boxes in coherent charts. -/

open Set Metric MeasureTheory Topology Manifold Bundle
open scoped Manifold ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open SRBDensityAux PesinUnstable.Charts

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}

/-- All sufficiently small boxes with centers in the same Pesin block can
use the same accuracy for normalized ambient volume in chart coordinates. -/
theorem exists_uniform_ambientVolumeComparison_of_coherent
    (hC : HasCoherentAffineCharts (I := I) C) {η : ℝ} (hη : 0 < η) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∃ ε > 0,
      ∀ (B : BoxFamily M du ds) (i : Fin B.N), B.z i ∈ C.pesinSet τ →
      ∀ {ξ r : ℝ}, B.hat ξ r i ⊆ ball 0 ε →
      ∀ {A : Set M}, MeasurableSet A → A ⊆ B.box C ξ r i →
      ApproxMul (1 + η)
        (μH[((du + ds : ℕ) : ℝ)] A / μH[((du + ds : ℕ) : ℝ)] (B.box C ξ r i))
        (((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) ((C.chart (B.z i)).symm '' A) /
          ((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) (B.hat ξ r i)) := by
  let P := WithLp 2 (Coord du ds)
  let L₀ : P ≃L[ℝ] Coord du ds := WithLp.prodContinuousLinearEquiv 2 ℝ (Eu du) (Eu ds)
  obtain ⟨τ₀, hτ₀, hUniform⟩ := exists_uniform_ambientChart_area_bounds hC L₀ hη
  obtain ⟨centre, frame, hChart, _⟩ := hC
  refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
  obtain ⟨ε, hε, hBound⟩ := hUniform τ hτ
  refine ⟨min ε τ, lt_min hε hτ.1, fun B i hx ξ r hSmall A hA hABox => ?_⟩
  let x := B.z i
  let e := C.chart x
  let c := centre ⟨x, hx.1⟩
  let L := frame ⟨x, hx.1⟩
  let LP := L₀.trans L
  let Q := B.hat ξ r i
  let Ac := e.symm '' A
  have hChart' : e = affineChart I c x L := hChart ⟨x, hx.1⟩
  have hf : (e ∘ L₀ : P → M) = affineChart I c x LP := by rw [hChart']; rfl
  have hMapSource (p : P) (hp : p ∈ L₀ ⁻¹' e.source) : p ∈ (affineChart I c x LP).source := by
    change L₀ p ∈ e.source at hp
    rw [hChart'] at hp
    exact (mem_affineChart_source I).mpr ((mem_affineChart_source I).mp hp)
  have hSmooth : ContMDiffOn 𝓘(ℝ, P) I 1 (e ∘ L₀) (L₀ ⁻¹' e.source) := by
    rw [hf]
    intro p hp
    exact ((contMDiffAt_affineChart (hMapSource p hp)).of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contMDiffWithinAt
  have hDeriv : ∀ p ∈ L₀ ⁻¹' e.source, Function.Injective (plaqueTangentMap I (e ∘ L₀) p) := by
    rw [hf]
    intro p hp
    exact (injective_mfderiv_affineChart (hMapSource p hp)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.injective
  have hQSrc : Q ⊆ e.source :=
    hSmall.trans ((ball_subset_ball ((min_le_right ε τ).trans hx.2)).trans (C.ball_subset_source x hx.1))
  have hAQ : Ac ⊆ Q := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hABox hw
    rwa [e.left_inv (hQSrc hp)]
  have hQ : MeasurableSet Q := ((isOpen_chartCube _ _).prod (isOpen_chartCube _ _)).measurableSet
  have hAc : MeasurableSet Ac := BoxFamily.measurableSet_in_boxChart hQSrc hA hABox
  obtain ⟨a, ha, hJac⟩ := hBound x hx
  have hVol := approxMul_normalized_ambientChart_of_area_bounds e L₀ hSmooth hDeriv
    hAc hQ hAQ hQSrc hη.le ha (fun p hp => hJac p
      ((mem_ball_zero_iff.mp (hSmall hp)).trans_le (min_le_left _ _)))
  have hAImage : e '' Ac = A := by
    have ht : A ⊆ e.target := by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := hABox hw
      exact e.map_source (hQSrc hp)
    ext w
    constructor
    · rintro ⟨p, ⟨z, hz, rfl⟩, rfl⟩
      rwa [e.right_inv (ht hz)]
    · intro hw
      exact ⟨e.symm w, mem_image_of_mem _ hw, e.right_inv (ht hw)⟩
  rw [hAImage] at hVol
  exact hVol

end RenormalisationCLT.Pesin.Maldonado
