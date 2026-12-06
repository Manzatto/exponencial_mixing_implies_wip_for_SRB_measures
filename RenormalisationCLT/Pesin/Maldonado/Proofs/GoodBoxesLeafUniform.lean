import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesLeafChart
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesLeafMetricContinuity
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesAmbientUniform
import RenormalisationCLT.Manifold.MetricDerivativeLower
import RenormalisationCLT.Pesin.Unstable.AffineChartSmooth

/-! Uniform tangent metric bounds in coherent affine Lyapunov charts. -/

open Set Metric Filter MeasureTheory Topology Manifold Bundle
open scoped Manifold ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open SRBDensityAux PesinUnstable.Charts

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}

set_option synthInstance.maxHeartbeats 150000 in
private theorem boxChartTangentMap_affine {c x : M} {L : Coord du ds ≃L[ℝ] E}
    {p : Coord du ds} (hp : p ∈ (affineChart I c x L).source) :
    boxChartTangentMap (I := I) (affineChart I c x L) p =
      (plaqueTangentMap I (extChartAt I c).symm (L p + extChartAt I c x)).comp L.toContinuousLinearMap := by
  let F (q : Coord du ds) := L q + extChartAt I c x
  let e := extChartAt I c
  have hF : HasFDerivAt F L.toContinuousLinearMap p := L.toContinuousLinearMap.hasFDerivAt.add_const _
  have hD : MDifferentiableAt 𝓘(ℝ, E) I e.symm (F p) :=
    ((contMDiffOn_extChartAt_symm c).contMDiffAt
      ((isOpen_extChartAt_target c).mem_nhds ((mem_affineChart_source I).mp hp))).mdifferentiableAt
      (n := 1) one_ne_zero
  change boxChartTangentMap (I := I) (e.symm ∘ F) p = _
  have hFm : MDifferentiableAt 𝓘(ℝ, Coord du ds) 𝓘(ℝ, E) F p :=
    hF.differentiableAt.mdifferentiableAt
  have hFr : fderiv ℝ F p = L.toContinuousLinearMap := hF.fderiv
  rw [boxChartTangentMap, mfderiv_comp p hD hFm, mfderiv_eq_fderiv, hFr]
  apply ContinuousLinearMap.ext
  intro w
  simp only [plaqueTangentMap, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem exists_uniform_norm_ordinaryChart_comparison {c : M} {K : Set M}
    (hK : IsCompact K) (hKS : K ⊆ (extChartAt I c).source) {s : ℝ} (hs : 0 < s) :
    ∃ ρ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < ρ → ∀ w : E,
      ‖plaqueTangentMap I (extChartAt I c).symm (extChartAt I c x) w‖ ≤
        (1 + s) * ‖plaqueTangentMap I (extChartAt I c).symm (extChartAt I c y) w‖ := by
  let e := extChartAt I c
  have hCont : ContinuousOn e K := (continuousOn_extChartAt c).mono hKS
  have hImage : IsCompact (e '' K) := hK.image_of_continuousOn hCont
  have hTarget : e '' K ⊆ e.target := image_subset_iff.mpr fun x hx => e.map_source (hKS hx)
  obtain ⟨d, hd, hD⟩ := exists_uniform_norm_plaqueTangentMap_comparison
    (isOpen_extChartAt_target c) (contMDiffOn_extChartAt_symm c) hImage hTarget
    (fun p hp => (injective_mfderiv_ordinaryChart_symm (hTarget hp)).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.injective) hs
  obtain ⟨ρ, hρ, hUC⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hCont) d hd
  exact ⟨ρ, hρ, fun x hx y hy hxy => hD (e x) (mem_image_of_mem e hx) (e y) (mem_image_of_mem e hy)
    (hUC x hx y hy hxy)⟩

/-- On each fixed coherent Pesin block the derivative of the Lyapunov chart
varies by an arbitrarily small factor in lengths near its center. At the
center, the two metric bounds of the charts control the derivative. -/
theorem exists_uniform_boxChart_metric_comparison (hC : HasCoherentAffineCharts (I := I) C)
    {s : ℝ} (hs : 0 < s) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∃ ε ∈ Ioo 0 τ, ∀ x ∈ C.pesinSet τ,
      ContMDiffOn 𝓘(ℝ, Coord du ds) I 1 (C.chart x) (C.chart x).source ∧
      (∀ p ∈ (C.chart x).source, Function.Injective (boxChartTangentMap (I := I) (C.chart x) p)) ∧
      (∀ w, τ * ‖w‖ ≤ ‖boxChartTangentMap (I := I) (C.chart x) 0 w‖) ∧
      ‖boxChartTangentMap (I := I) (C.chart x) 0‖ ≤ τ⁻¹ ∧
      ∀ p : Coord du ds, ‖p‖ < ε → ∀ w,
        ‖boxChartTangentMap (I := I) (C.chart x) p w‖ ≤
          (1 + s) * ‖boxChartTangentMap (I := I) (C.chart x) 0 w‖ ∧
        ‖boxChartTangentMap (I := I) (C.chart x) 0 w‖ ≤
          (1 + s) * ‖boxChartTangentMap (I := I) (C.chart x) p w‖ := by
  classical
  obtain ⟨τ₀, hτ₀, hCollars⟩ := exists_finite_compact_collars_of_coherent hC
  refine ⟨τ₀, hτ₀, fun τ hτ => ?_⟩
  have hτpos := hτ.1
  obtain ⟨S, hFinite, c, K, hK, hCover⟩ := hCollars τ hτ
  choose ρ hρ hWindow using fun j : S => exists_uniform_norm_ordinaryChart_comparison (hK j).1 (hK j).2 hs
  let : Finite S := hFinite.to_subtype
  have hAll : ∀ᶠ d : ℝ in 𝓝 0, ∀ j : S, d < ρ j :=
    Filter.eventually_all.mpr fun j => Iio_mem_nhds (hρ j)
  obtain ⟨d₀, hd₀, hdNear⟩ := Metric.mem_nhds_iff.mp hAll
  let d := d₀ / 2
  have hd : 0 < d := half_pos hd₀
  have hdρ : ∀ j : S, d < ρ j := hdNear (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
    exact half_lt_self hd₀)
  let r := min d (τ ^ 2 / 2)
  let ε := min (τ / 2) (τ * r)
  have hr : 0 < r := lt_min hd (by positivity)
  have hε : 0 < ε := lt_min (half_pos hτpos) (mul_pos hτpos hr)
  refine ⟨ε, ⟨hε, (min_le_left _ _).trans_lt (half_lt_self hτpos)⟩, fun x hx => ?_⟩
  obtain ⟨j, L, heq, hJK⟩ := hCover x hx
  let e := C.chart x
  let F (p : Coord du ds) := L p + extChartAt I (c j) x
  let φ := extChartAt I (c j)
  have hSmooth : ContMDiffOn 𝓘(ℝ, Coord du ds) I 1 e e.source := by
    rw [show e = affineChart I (c j) x L from heq]
    intro p hp
    exact ((contMDiffAt_affineChart hp).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contMDiffWithinAt
  have h0B := mem_ball_self (C.rad_pos x hx.1) (x := (0 : Coord du ds))
  have h0S : (0 : Coord du ds) ∈ e.source := C.ball_subset_source x hx.1 h0B
  have hD0 : MDifferentiableAt 𝓘(ℝ, Coord du ds) I e 0 :=
    (hSmooth.contMDiffAt (e.open_source.mem_nhds h0S)).mdifferentiableAt one_ne_zero
  have hNormForm (p : Coord du ds) (hp : p ∈ e.source) (w : Coord du ds) :
      ‖boxChartTangentMap (I := I) e p w‖ = ‖plaqueTangentMap I φ.symm (F p) (L w)‖ := by
    rw [show e = affineChart I (c j) x L from heq] at hp ⊢
    rw [boxChartTangentMap_affine hp]
    rfl
  have hOrd (p : Coord du ds) (hp : p ∈ e.source) : F p ∈ φ.target := by
    rw [show e = affineChart I (c j) x L from heq] at hp
    exact (mem_affineChart_source I).mp hp
  refine ⟨hSmooth, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [heq] at hp ⊢
    exact (injective_mfderiv_affineChart hp).comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm.injective
  · intro w
    apply RenormalisationCLT.Manifold.mul_norm_le_mfderiv_apply_of_eventually_le_dist hD0
    filter_upwards [ball_mem_nhds (0 : Coord du ds) (C.rad_pos x hx.1)] with p hp
    have h := C.dist_le_chart x hx.1 p hp 0 h0B
    rw [dist_zero_right] at h
    rw [sub_zero]
    exact (mul_le_mul_of_nonneg_right hx.2 (norm_nonneg p)).trans
      ((le_inv_mul_iff₀ (C.rad_pos x hx.1)).mp h)
  · apply RenormalisationCLT.Manifold.norm_mfderiv_le_of_eventually_dist_le hD0 (inv_nonneg.mpr hτpos.le)
    filter_upwards [ball_mem_nhds (0 : Coord du ds) (C.rad_pos x hx.1)] with p hp
    have h := C.dist_chart_le x hx.1 p hp 0 h0B
    rw [dist_zero_right] at h
    rw [sub_zero]
    exact h.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hτpos hx.2) (norm_nonneg _))
  · intro p hp w
    let y := e p
    have hpB : p ∈ ball 0 (C.rad x) := mem_ball_zero_iff.mpr
      (hp.trans_le (((min_le_left _ _).trans (half_le_self hτpos.le)).trans hx.2))
    have hpS : p ∈ e.source := C.ball_subset_source x hx.1 hpB
    have hDist := C.dist_chart_le x hx.1 p hpB 0 h0B
    rw [C.chart_zero x hx.1, dist_zero_right] at hDist
    have hy : dist y x < r := by
      calc
        _ ≤ (C.rad x)⁻¹ * ‖p‖ := hDist
        _ ≤ τ⁻¹ * ‖p‖ := mul_le_mul_of_nonneg_right (inv_anti₀ hτpos hx.2) (norm_nonneg _)
        _ < τ⁻¹ * (τ * r) := mul_lt_mul_of_pos_left (hp.trans_le (min_le_right _ _)) (inv_pos.mpr hτpos)
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hτpos.ne', one_mul]
    have hxK : x ∈ K j := hJK (mem_ball_self (by positivity))
    have hyK : y ∈ K j := hJK (mem_ball.mpr (hy.trans_le (min_le_right _ _)))
    have hyρ : dist y x < ρ j := (hy.trans_le (min_le_left _ _)).trans (hdρ j)
    have hRead (p : Coord du ds) (hp : p ∈ e.source) : φ (e p) = F p := by
      simp only [e, heq, affineChart_apply]
      exact φ.right_inv (hOrd p hp)
    have hF0 : φ x = F 0 := by simp [F, φ]
    rw [hNormForm p hpS w, hNormForm 0 h0S w]
    have hPair := And.intro (hWindow j y hyK x hxK hyρ (L w))
      (hWindow j x hxK y hyK ((dist_comm x y).trans_lt hyρ) (L w))
    change ‖plaqueTangentMap I φ.symm (φ (e p)) (L w)‖ ≤
        (1 + s) * ‖plaqueTangentMap I φ.symm (φ x) (L w)‖ ∧
      ‖plaqueTangentMap I φ.symm (φ x) (L w)‖ ≤
        (1 + s) * ‖plaqueTangentMap I φ.symm (φ (e p)) (L w)‖ at hPair
    rwa [hRead p hpS, hF0] at hPair

end RenormalisationCLT.Pesin.Maldonado
