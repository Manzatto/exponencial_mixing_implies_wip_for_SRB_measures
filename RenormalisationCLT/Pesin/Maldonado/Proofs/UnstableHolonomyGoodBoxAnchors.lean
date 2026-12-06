import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesDensityInput
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesMixing

/-! The quantitative anchors furnished by the geometry of a good box. -/

open Set Metric MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds}
  {τ ε D γ l r ξ : ℝ}

/-- Every admissible centre of a box lies uniformly close to its reference
chart centre. -/
theorem dist_goodCenter_reference_le
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hτ : 0 < τ) (hξ : 0 < ξ) (hrξ : r ≤ ξ)
    (i : Fin B.N) {w : M} (hw : w ∈ B.goodCenters C ξ r l τ i) :
    dist w (B.z i) ≤ τ⁻¹ * ((2 * τ⁻¹ ^ 2 + 1) * ξ) := by
  obtain ⟨p, hp, rfl⟩ := hw.1
  have hZ := hB.center_mem i
  have hRad := C.rad_pos _ hZ.1
  have hBall := hB.hat_subset i hp.1
  have h := C.dist_chart_le _ hZ.1 p hBall 0 (mem_ball_self hRad)
  rw [C.chart_zero _ hZ.1, dist_zero_right] at h
  have hp' : ‖p‖ ≤ (2 * τ⁻¹ ^ 2 + 1) * ξ := by
    refine (GoodBoxesMixing.norm_lt_of_mem_boxSet hξ hrξ hp.1).le.trans ?_
    rw [add_mul, one_mul]
    exact add_le_add (hB.norm_c_lt i).le le_rfl
  exact h.trans (mul_le_mul (inv_anti₀ hτ hZ.2) hp' (norm_nonneg _) (inv_pos.mpr hτ).le)

/-- A pair of points on a good-box plaque has reads in the centre's chart
unstable graph with the small norm and separation required by transverse
holonomy. -/
theorem exists_goodBox_unstable_pair_coordinates [CompactSpace M] [BorelSpace M]
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hτ : 0 < τ) (hξ : 0 < ξ) (hr : 0 < r) (hrξ : r ≤ ξ)
    (hSmall : τ⁻¹ * (τ⁻¹ * (2 * ξ)) ≤ min (τ / 2) (τ ^ 3 / 8))
    (hCone : ∀ w ∈ C.reg, ∀ p ∈ C.chartUnstable w, ‖p‖ ≤ ‖p.1‖)
    (i : Fin B.N) {w : M} (hw : w ∈ B.goodCenters C ξ r l τ i)
    {u v : M} (hu : u ∈ B.plaqueOf C ξ r τ i w) (hv : v ∈ B.plaqueOf C ξ r τ i w) :
    ∃ p q : Coord du ds, p ∈ C.chartUnstable w ∧ q ∈ C.chartUnstable w ∧
      ‖p‖ ≤ τ / 2 ∧ ‖q‖ ≤ τ / 2 ∧ ‖p - q‖ ≤ τ ^ 3 / 8 ∧
      C.chart w p = u ∧ C.chart w q = v := by
  have hReg := hw.2.1
  have hRad := C.rad_pos w hReg
  have hWB : w ∈ B.box C ξ r i := by
    obtain ⟨p, hp, rfl⟩ := hw.1
    exact mem_image_of_mem _ hp.1
  have hZero : (0 : Coord du ds) ∈ C.chartUnstable w :=
    ⟨0, fun n => by simp [bwd_zero_of_chart C w n]⟩
  have hW : w ∈ B.plaqueOf C ξ r τ i w := ⟨⟨0, ⟨hZero, by simpa using hτ⟩, C.chart_zero _ hReg⟩, hWB⟩
  have hDiam := BoxFamily.diam_plaqueOf_le_of_good_box hB hτ hξ hr hrξ i w
  obtain ⟨p, hp, hP⟩ := hu.1
  obtain ⟨q, hq, hQ⟩ := hv.1
  have hIn (t : Coord du ds) (ht : t ∈ C.chartUnstable w ∧ ‖t.1‖ < τ) :
      t ∈ ball 0 (C.rad w) :=
    mem_ball_zero_iff.mpr (((hCone w hReg t ht.1).trans_lt ht.2).trans_le hw.2.2)
  have hPball := hIn p hp
  have hQball := hIn q hq
  have hBound {a b : Coord du ds} (ha : a ∈ ball 0 (C.rad w)) (hb : b ∈ ball 0 (C.rad w))
      (ha' : C.chart w a ∈ B.plaqueOf C ξ r τ i w) (hb' : C.chart w b ∈ B.plaqueOf C ξ r τ i w) :
      ‖a - b‖ ≤ min (τ / 2) (τ ^ 3 / 8) := by
    have h := C.dist_le_chart w hReg a ha b hb
    rw [dist_eq_norm] at h
    refine h.trans (le_trans ?_ hSmall)
    apply mul_le_mul (inv_anti₀ hτ hw.2.2) _ dist_nonneg (inv_pos.mpr hτ).le
    exact (dist_le_diam_of_mem (isBounded_of_compactSpace) ha' hb').trans hDiam
  have hZeroBall : (0 : Coord du ds) ∈ ball 0 (C.rad w) := mem_ball_self hRad
  have hZeroMem : C.chart w (0 : Coord du ds) ∈ B.plaqueOf C ξ r τ i w := by
    rw [C.chart_zero w hReg]
    exact hW
  have hp' : C.chart w p ∈ B.plaqueOf C ξ r τ i w := by rwa [hP]
  have hq' : C.chart w q ∈ B.plaqueOf C ξ r τ i w := by rwa [hQ]
  have hpn := (hBound hPball hZeroBall hp' hZeroMem).trans (min_le_left _ _)
  have hqn := (hBound hQball hZeroBall hq' hZeroMem).trans (min_le_left _ _)
  rw [sub_zero] at hpn hqn
  exact ⟨p, q, hp.1, hq.1, hpn, hqn, (hBound hPball hQball hp' hq').trans (min_le_right _ _), hP, hQ⟩

end RenormalisationCLT.Pesin.Maldonado
