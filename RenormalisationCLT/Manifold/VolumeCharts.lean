import RenormalisationCLT.Manifold.RiemannianVolume

/-!
# Absolute continuity of Riemannian volume in good charts
-/

open MeasureTheory Set Metric Manifold Bundle
open scoped MeasureTheory ENNReal NNReal ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Manifold

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- A Lipschitz parametrization carries Hausdorff-null sets to Hausdorff-null sets.
Equivalently, the Hausdorff measure on its image is dominated in absolute continuity
by the pushforward of the corresponding Hausdorff measure on the parameter set. -/
theorem hausdorff_restrict_image_absolutelyContinuous_map {f : X → Y} {U : Set X}
    (hm : Measurable f) {K : ℝ≥0} (hf : LipschitzOnWith K f U)
    {d : ℝ} (hd : 0 ≤ d) :
    (μH[d] : Measure Y).restrict (f '' U) ≪ ((μH[d] : Measure X).restrict U).map f := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)] at hz
  rw [Measure.restrict_apply hs, show s ∩ f '' U = f '' (f ⁻¹' s ∩ U) from by
    aesop (add safe Set.mem_image_of_mem)]
  have hsmall : LipschitzOnWith K f (f ⁻¹' s ∩ U) := hf.mono inter_subset_right
  have hle := hsmall.hausdorffMeasure_image_le hd
  simpa only [hz, mul_zero, nonpos_iff_eq_zero] using hle

/-- When the inverse of a parametrization is Lipschitz, the pushed parameter measure is
absolutely continuous with respect to Hausdorff measure on any set containing its image. -/
theorem map_hausdorff_restrict_absolutelyContinuous_of_antilipschitz
    {f : X → Y} {U : Set X} {V : Set Y} (hm : Measurable f) (hV : MapsTo f U V)
    {K : ℝ≥0} (hf : AntilipschitzWith K (fun x : U => f x))
    {d : ℝ} (hd : 0 ≤ d) :
    ((μH[d] : Measure X).restrict U).map f ≪ (μH[d] : Measure Y).restrict V := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.restrict_apply hs] at hz
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
  let Q : Set U := {x | f x ∈ s}
  have hi : (fun x : U => (x : X)) '' Q = f ⁻¹' s ∩ U := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, q.property⟩
    · rintro ⟨hx, hu⟩
      exact ⟨⟨x, hu⟩, hx, rfl⟩
  have hzero : (μH[d] : Measure Y) ((fun x : U => f x) '' Q) = 0 := by
    apply measure_mono_null _ hz
    rintro y ⟨x, hx, rfl⟩
    exact ⟨hx, hV x.property⟩
  have hsub : (μH[d] : Measure U) Q = 0 := by
    have hle := hf.le_hausdorffMeasure_image hd Q
    simpa only [hzero, mul_zero, nonpos_iff_eq_zero] using hle
  have hval : Isometry (fun x : U => (x : X)) := fun _ _ => rfl
  rw [← hi, hval.hausdorffMeasure_image (Or.inl hd), hsub]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M]

/-- An inverse good chart gives a Euclidean reference measure for the restriction of
Riemannian volume to the chart domain. -/
theorem riemannianVolume_restrict_goodChart_absolutelyContinuous {c : M} {A : E ≃L[ℝ] E} {r : ℝ}
    (hg : IsGoodChart (I := I) c A r) :
    ∃ φ : E → M, Measurable φ ∧
      EqOn φ (extChartAt I c).symm (ball (extChartAt I c c) r) ∧
      (riemannianVolume I).restrict ((extChartAt I c).symm '' ball (extChartAt I c c) r) ≪
        ((μH[(Module.finrank ℝ E : ℝ)] : Measure E).restrict (ball (extChartAt I c c) r)).map φ := by
  classical
  let U := ball (extChartAt I c c) r
  let φ : E → M := U.piecewise (extChartAt I c).symm (fun _ => c)
  have hU : MeasurableSet U := measurableSet_ball
  have heq : EqOn φ (extChartAt I c).symm U := fun _ hx => Set.piecewise_eq_of_mem U _ _ hx
  have hm : Measurable φ :=
    ((continuousOn_extChartAt_symm c).mono hg.ball_subset).measurable_piecewise
      continuous_const.continuousOn hU
  refine ⟨φ, hm, heq, ?_⟩
  have hL : LipschitzOnWith (lam * ‖(A : E →L[ℝ] E)‖).toNNReal φ U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [heq hx, heq hy]
    calc
      _ ≤ lam * ‖A (y - x)‖ := dist_extChartAt_symm_le hg hx hy
      _ ≤ lam * (‖(A : E →L[ℝ] E)‖ * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left ((A : E →L[ℝ] E).le_opNorm _) lam_pos.le
      _ = _ := by
        rw [Real.coe_toNNReal _ (mul_nonneg lam_pos.le (norm_nonneg _)), dist_comm, dist_eq_norm]
        ring
  rw [← heq.image_eq]
  exact hausdorff_restrict_image_absolutelyContinuous_map hm hL (by positivity)

end RenormalisationCLT.Manifold
