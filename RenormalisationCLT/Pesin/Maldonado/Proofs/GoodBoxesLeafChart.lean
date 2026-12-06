import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesLeafVolume

/-! Leafwise normalization in the horizontal coordinate of a box. -/

open Set Metric MeasureTheory Topology Manifold Bundle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open SRBDensityAux

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {du ds : ℕ}

/-- The tangent map of a box chart with the tangent to its product model
identified with the product itself. -/
def boxChartTangentMap (e : Coord du ds → M) (p : Coord du ds) : Coord du ds →L[ℝ] TangentSpace I (e p) :=
  (mfderiv 𝓘(ℝ, Coord du ds) I e p).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.toContinuousLinearMap

set_option synthInstance.maxHeartbeats 150000 in
/-- The tangent map of a horizontal graph in a box is the chart derivative
composed with the graph of its slope. -/
theorem plaqueTangentMap_in_box {e : Coord du ds → M} {g : Eu du → Eu ds} {a : Eu du}
    (hE : MDifferentiableAt 𝓘(ℝ, Coord du ds) I e (a, g a)) (hG : DifferentiableAt ℝ g a) :
    plaqueTangentMap I (fun u => e (u, g u)) a =
      (boxChartTangentMap (I := I) e (a, g a)).comp (graphCLM (fderiv ℝ g a)) := by
  let F : Eu du → Coord du ds := fun u => (u, g u)
  have hF : HasFDerivAt F (graphCLM (fderiv ℝ g a)) a :=
    (hasFDerivAt_id a).prodMk hG.hasFDerivAt
  change plaqueTangentMap I (e ∘ F) a = _
  have hFm : MDifferentiableAt 𝓘(ℝ, Eu du) 𝓘(ℝ, Coord du ds) F a :=
    hF.differentiableAt.mdifferentiableAt
  have hFr : fderiv ℝ F a = graphCLM (fderiv ℝ g a) := hF.fderiv
  rw [plaqueTangentMap, mfderiv_comp a hE hFm, mfderiv_eq_fderiv, hFr]
  ext w
  simp only [boxChartTangentMap, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- Small slope and a small relative variation of the pulled-back metric
compare normalized plaque volume with normalized horizontal Lebesgue
volume in a box. -/
theorem approxMul_normalized_plaqueVolume_of_chartMetric
    (e : OpenPartialHomeomorph (Coord du ds) M) {g : Eu du → Eu ds} {c : Coord du ds} {ξ r : ℝ}
    (hSrc : boxSet c ξ r ⊆ e.source)
    (hSmooth : ContMDiffOn 𝓘(ℝ, Coord du ds) I 1 e e.source)
    (hInj : ∀ p ∈ e.source, Function.Injective (boxChartTangentMap (I := I) e p))
    (hg : ContDiff ℝ 1 g) (hIn : MapsTo g (chartCube c.1 ξ) (chartCube c.2 r))
    {m B ℓ s η : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hs : 0 ≤ s) (hs₁ : s < 1) (hη : 0 ≤ η)
    (hLower : ∀ w, m * ‖w‖ ≤ ‖boxChartTangentMap (I := I) e 0 w‖)
    (hUpper : ‖boxChartTangentMap (I := I) e 0‖ ≤ B)
    (hD : ∀ a ∈ chartCube c.1 ξ, ‖fderiv ℝ g a‖ ≤ ℓ) (hSmall : B * ℓ / m ≤ s)
    (hBudget : ((1 + s) / (1 - s)) ^ (2 * du) ≤ 1 + η)
    (hMetric : ∀ p ∈ boxSet c ξ r, ∀ w,
      ‖boxChartTangentMap (I := I) e p w‖ ≤ (1 + s) * ‖boxChartTangentMap (I := I) e 0 w‖ ∧
      ‖boxChartTangentMap (I := I) e 0 w‖ ≤ (1 + s) * ‖boxChartTangentMap (I := I) e p w‖)
    {W A : Set M} (hGraph : W = (fun a => e (a, g a)) '' chartCube c.1 ξ)
    (hAT : A ⊆ e.target) (hAChart : MeasurableSet (e.symm '' A)) :
    ApproxMul (1 + η) (μH[(du : ℝ)] (A ∩ W) / μH[(du : ℝ)] W)
      (volume {a | a ∈ chartCube c.1 ξ ∧ (a, g a) ∈ e.symm '' A} / volume (chartCube c.1 ξ)) := by
  let U := chartCube c.1 ξ
  let F (u : Eu du) := (u, g u)
  let f := e ∘ F
  let N := boxChartTangentMap (I := I) e 0
  let L := N.comp (graphCLM (0 : Eu du →L[ℝ] Eu ds))
  let S := {a | a ∈ U ∧ F a ∈ e.symm '' A}
  have hU : IsOpen U := isOpen_chartCube _ _
  have hF : ContMDiff 𝓘(ℝ, Eu du) 𝓘(ℝ, Coord du ds) 1 F :=
    contMDiff_iff_contDiff.mpr (contDiff_id.prodMk hg)
  have hFMap : MapsTo F U e.source := fun a ha => hSrc ⟨ha, hIn ha⟩
  have hf : ContMDiffOn 𝓘(ℝ, Eu du) I 1 f U := hSmooth.comp hF.contMDiffOn hFMap
  have hfInj : InjOn f U := fun a ha b hb he => congrArg Prod.fst (e.injOn (hFMap ha) (hFMap hb) he)
  have hT (a : Eu du) (ha : a ∈ U) : plaqueTangentMap I f a =
      (boxChartTangentMap (I := I) e (a, g a)).comp (graphCLM (fderiv ℝ g a)) :=
    plaqueTangentMap_in_box ((hSmooth.contMDiffAt (e.open_source.mem_nhds (hFMap ha))).mdifferentiableAt one_ne_zero)
      (hg.differentiable one_ne_zero a)
  have hDf (a : Eu du) (ha : a ∈ U) : Function.Injective (plaqueTangentMap I f a) := by
    rw [hT a ha]
    exact (hInj _ (hFMap ha)).comp (fun _ _ ht => congrArg Prod.fst ht)
  have hNi : Function.Injective N := by
    refine (injective_iff_map_eq_zero N).mpr fun w hw => ?_
    have hh := hLower w
    rw [show N w = 0 from hw, norm_zero] at hh
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh hm) (norm_nonneg _))
  have hL : Function.Injective L := hNi.comp (fun _ _ ht => congrArg Prod.fst ht)
  have hS : MeasurableSet S := hU.measurableSet.inter ((continuous_id.prodMk hg.continuous).measurable hAChart)
  have hSA : f '' S = A ∩ f '' U := by
    ext w
    constructor
    · rintro ⟨a, ⟨ha, z, hz, he⟩, rfl⟩
      refine ⟨?_, mem_image_of_mem _ ha⟩
      change e (F a) ∈ A
      rwa [← he, e.right_inv (hAT hz)]
    · rintro ⟨hw, a, ha, rfl⟩
      refine ⟨a, ⟨ha, f a, hw, ?_⟩, rfl⟩
      exact e.left_inv (hFMap ha)
  have hNorm : 1 ≤ (1 + s) / (1 - s) := (le_div_iff₀ (sub_pos.mpr hs₁)).mpr (by linarith)
  let : MeasurableSpace (TangentSpace I (e 0)) := borel _
  let : BorelSpace (TangentSpace I (e 0)) := ⟨rfl⟩
  have hArea := approxMul_normalized_leafVolume_of_tangent_comparison hU hf hfInj hDf L hL hNorm hη
    (by simpa [Eu] using hBudget) (fun a ha u => by
      rw [hT a ha]
      exact norm_comparison_graph_of_metric_comparison (boxChartTangentMap (I := I) e (a, g a)) N _
        hm hB hs hs₁ hLower hUpper (hD a ha) hSmall (hMetric _ ⟨ha, hIn ha⟩) u)
    hS (fun _ h => h.1)
  rw [hSA] at hArea
  rw [hGraph]
  simpa [f, F, U, Eu, S] using hArea

end RenormalisationCLT.Pesin.Maldonado
