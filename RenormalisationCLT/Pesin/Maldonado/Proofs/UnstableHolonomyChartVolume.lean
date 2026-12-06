import RenormalisationCLT.Manifold.VolumeCharts
import RenormalisationCLT.Pesin.Defs.Unstable
import RenormalisationCLT.Pesin.Maldonado.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Product volume and horizontal boundaries in Lyapunov charts. -/

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped MeasureTheory ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds) {z : M} (hz : z ∈ C.reg)

local notation "mCoord[" u "," s "]" => (Measure.prod (volume : Measure (Eu u)) (volume : Measure (Eu s)))
local notation "mTop[" u "," s "]" => (μH[((u + s : ℕ) : ℝ)])

private theorem hausdorff_coord_absolutelyContinuous_prod (du ds : ℕ) :
    (mTop[du, ds] : Measure (Coord du ds)) ≪ mCoord[du, ds] := by
  let m : Measure (Coord du ds) := mTop[du, ds]
  have hDim : Module.finrank ℝ (Coord du ds) = du + ds := by
    simp [Coord, Eu, Module.finrank_prod]
  let : m.IsAddHaarMeasure := by unfold m; rw [← hDim]; infer_instance
  change m ≪ mCoord[du, ds]
  rw [Measure.isAddLeftInvariant_eq_smul m mCoord[du, ds]]
  exact Measure.smul_absolutelyContinuous

include hz

/-- Ambient volume in a Lyapunov chart is dominated by pushed-forward
product volume on its coordinate ball. -/
theorem LyapunovCharts.exists_measurable_chart_volume_reference :
    ∃ f : Coord du ds → M, Measurable f ∧
      EqOn f (C.chart z) (ball 0 (C.rad z)) ∧
      (mTop[du, ds] : Measure M).restrict (C.chart z '' ball 0 (C.rad z)) ≪
        (mCoord[du, ds].restrict (ball 0 (C.rad z))).map f := by
  classical
  let U := ball (0 : Coord du ds) (C.rad z)
  let f := U.piecewise (C.chart z) (fun _ => z)
  have hU : MeasurableSet U := measurableSet_ball
  have hf : EqOn f (C.chart z) U := fun _ hp => piecewise_eq_of_mem U _ _ hp
  have hM : Measurable f :=
    ((C.chart z).continuousOn.mono (C.ball_subset_source z hz)).measurable_piecewise
      continuous_const.continuousOn hU
  refine ⟨f, hM, hf, ?_⟩
  have hlip : LipschitzOnWith ((C.rad z)⁻¹).toNNReal f U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [hf hp, hf hq, Real.coe_toNNReal _ (inv_nonneg.mpr (C.rad_pos z hz).le)]
    exact C.dist_chart_le z hz p hp q hq
  rw [← hf.image_eq]
  exact (Manifold.hausdorff_restrict_image_absolutelyContinuous_map hM hlip (by positivity)).trans
    (((hausdorff_coord_absolutelyContinuous_prod du ds).restrict U).map hM)

/-- A null horizontal set, cut down to the Lyapunov coordinate ball, has
ambient volume zero. -/
theorem LyapunovCharts.measure_image_horizontal_null_eq_zero
    {ρ : Measure M} (hρ : ρ ≪ (mTop[du, ds] : Measure M))
    {N : Set (Eu du)} (hN : volume N = 0) :
    ρ (C.chart z '' (ball 0 (C.rad z) ∩ (N ×ˢ (univ : Set (Eu ds))))) = 0 := by
  let U := ball (0 : Coord du ds) (C.rad z)
  let S := N ×ˢ (univ : Set (Eu ds))
  have hS : mCoord[du, ds] S = 0 := by
    rw [show S = N ×ˢ (univ : Set (Eu ds)) from rfl, Measure.prod_prod, hN, zero_mul]
  have hzS : (mTop[du, ds] : Measure (Coord du ds)) (U ∩ S) = 0 :=
    hausdorff_coord_absolutelyContinuous_prod du ds (measure_mono_null inter_subset_right hS)
  have hlip : LipschitzOnWith ((C.rad z)⁻¹).toNNReal (C.chart z) (U ∩ S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (C.rad_pos z hz).le)]
    exact C.dist_chart_le z hz p hp.1 q hq.1
  apply hρ
  exact le_antisymm ((hlip.hausdorffMeasure_image_le (by positivity)).trans_eq (by rw [hzS, mul_zero]))
    bot_le

/-- A horizontal sphere, cut down to the Lyapunov coordinate ball, has
ambient volume zero. Positive radius also covers zero-dimensional factors. -/
theorem LyapunovCharts.measure_image_horizontal_sphere_eq_zero
    {ρ : Measure M} (hρ : ρ ≪ (mTop[du, ds] : Measure M))
    (a : Eu du) {R : ℝ} (hR : 0 < R) :
    ρ (C.chart z '' (ball 0 (C.rad z) ∩ (sphere a R ×ˢ (univ : Set (Eu ds))))) = 0 :=
  C.measure_image_horizontal_null_eq_zero hz hρ (Measure.addHaar_sphere_of_ne_zero _ _ hR.ne')

/-- Almost every point in a horizontal window lies in any part of the
window whose complement in that window has horizontal volume zero. -/
theorem LyapunovCharts.ae_read_fst_mem_of_horizontal_diff_null
    {ρ : Measure M} (hρ : ρ ≪ (mTop[du, ds] : Measure M))
    {W V : Set (Eu du)} (hNull : volume (W \ V) = 0) {K : Set M} (hK : MeasurableSet K)
    (hIn : K ⊆ C.chart z '' (ball 0 (C.rad z) ∩ (W ×ˢ (univ : Set (Eu ds))))) :
    ∀ᵐ x ∂ρ.restrict K, ((C.chart z).symm x).1 ∈ V := by
  have hZero := C.measure_image_horizontal_null_eq_zero hz hρ hNull
  have hAvoid : ∀ᵐ x ∂ρ, x ∉ C.chart z ''
      (ball 0 (C.rad z) ∩ ((W \ V) ×ˢ (univ : Set (Eu ds)))) :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hZero)
  filter_upwards [Measure.restrict_le_self.absolutelyContinuous.ae_le hAvoid, ae_restrict_mem hK]
    with x hx hKx
  obtain ⟨p, hp, rfl⟩ := hIn hKx
  rw [(C.chart z).left_inv (C.ball_subset_source z hz hp.1)]
  by_contra hOut
  exact hx ⟨p, ⟨hp.1, ⟨hp.2.1, hOut⟩, mem_univ _⟩, rfl⟩

/-- On a compact family with a closed horizontal window, almost every point
for an ambient absolutely continuous measure has horizontal read in the
open window. -/
theorem LyapunovCharts.ae_read_fst_mem_horizontal_ball
    {ρ : Measure M} (hρ : ρ ≪ (mTop[du, ds] : Measure M))
    (a : Eu du) {R : ℝ} (hR : 0 < R) {K : Set M} (hK : MeasurableSet K)
    (hIn : K ⊆ C.chart z '' (ball 0 (C.rad z) ∩ (closedBall a R ×ˢ (univ : Set (Eu ds))))) :
    ∀ᵐ x ∂ρ.restrict K, ((C.chart z).symm x).1 ∈ ball a R := by
  apply C.ae_read_fst_mem_of_horizontal_diff_null hz hρ (K := K) ?_ hK hIn
  rw [closedBall_sdiff_ball]
  exact Measure.addHaar_sphere_of_ne_zero _ _ hR.ne'

/-- The horizontal parameter measure of a graph in a Lyapunov chart maps
to a measure absolutely continuous with respect to the volume of the
unstable leaf containing it. -/
theorem LyapunovCharts.map_horizontalVolume_absolutelyContinuous_leafVolume
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {β : ℝ}
    (L : ImmersedLeaf I M β) (hDim : L.dim ≤ du)
    {W : Set (Eu du)} {f : Eu du → M} (hf : Measurable f)
    (hRange : MapsTo f W (range L.param))
    (hGraph : ∀ u ∈ W, ∃ v : Eu ds, (u, v) ∈ ball 0 (C.rad z) ∧ C.chart z (u, v) = f u) :
    ((volume : Measure (Eu du)).restrict W).map f ≪ L.volume := by
  let m : Measure (Eu du) := μH[(du : ℝ)]
  let : m.IsAddHaarMeasure := by
    have hd : Module.finrank ℝ (Eu du) = du := finrank_euclideanSpace_fin
    unfold m
    rw [← hd]
    infer_instance
  have hHaar : (volume : Measure (Eu du)) ≪ m := by
    rw [Measure.isAddLeftInvariant_eq_smul (volume : Measure (Eu du)) m]
    exact Measure.smul_absolutelyContinuous
  apply ((hHaar.restrict W).map hf).trans
  have hDimAC : (μH[(du : ℝ)] : Measure M) ≪ μH[(L.dim : ℝ)] := by
    apply Measure.AbsolutelyContinuous.mk
    intro s _ hs
    exact bot_unique ((Measure.hausdorffMeasure_mono (by exact_mod_cast hDim) s).trans_eq hs)
  refine (Manifold.map_hausdorff_restrict_absolutelyContinuous_of_antilipschitz hf hRange
    (d := (du : ℝ)) (K := ((C.rad z)⁻¹).toNNReal) ?_ (by positivity)).trans
      (hDimAC.restrict (range L.param))
  apply AntilipschitzWith.of_le_mul_dist
  intro u v
  obtain ⟨b, hb, hbEq⟩ := hGraph u u.property
  obtain ⟨c, hc, hcEq⟩ := hGraph v v.property
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr (C.rad_pos z hz).le)]
  calc
    dist u v ≤ dist ((u : Eu du), b) ((v : Eu du), c) := le_max_left _ _
    _ ≤ (C.rad z)⁻¹ * dist (f u) (f v) := by
      rw [← hbEq, ← hcEq]
      exact C.dist_le_chart z hz (u, b) hb (v, c) hc

end RenormalisationCLT.Pesin.Maldonado
