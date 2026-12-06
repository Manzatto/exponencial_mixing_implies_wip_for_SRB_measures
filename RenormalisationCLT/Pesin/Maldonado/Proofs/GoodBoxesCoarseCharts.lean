import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesDNice
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesBoundaryTransport
import RenormalisationCLT.Pesin.Maldonado.Basic
import RenormalisationCLT.Pesin.Charts.PesinSets

open Set Filter Metric MeasureTheory
open scoped ENNReal

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

/-- A sufficiently small Pesin level has a compact subset of arbitrarily
large mass. Its upper bound can be fixed before choosing this compact set. -/
theorem exists_compact_large_pesin_set (C : LyapunovCharts T μ lam δ du ds)
    [IsProbabilityMeasure μ] [μ.InnerRegularCompactLTTop]
    {ε τ₀ : ℝ} (hε : 0 < ε) (hτ₀ : 0 < τ₀) :
    ∃ τ ∈ Ioo 0 τ₀, ∃ K ⊆ C.pesinSet τ, IsCompact K ∧ 1 - ε < μ.real K := by
  obtain ⟨F, hF, _, hProps, hlim⟩ := PesinCharts.exists_compact_pesin_sets C.measurable_rad.inv
    ((ae_iff.2 C.measure_reg_compl) : ∀ᵐ x ∂μ, x ∈ C.reg)
  have hμ : μ univ = 1 := measure_univ
  rw [hμ] at hlim
  have hlt : ENNReal.ofReal (1 - ε) < (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, one_pos⟩
  obtain ⟨n, hn⟩ := (hlim.eventually_const_lt hlt).exists
  let τ := min (τ₀ / 2) (((n : ℝ) + 1)⁻¹)
  have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨τ, ⟨lt_min (half_pos hτ₀) (inv_pos.mpr hden),
    (min_le_left _ _).trans_lt (half_lt_self hτ₀)⟩, F n, ?_, hF n, ?_⟩
  · intro x hx
    obtain ⟨hR, hxR⟩ := hProps n x hx
    have hpos := C.rad_pos x hxR
    have hrad : ((n : ℝ) + 1)⁻¹ ≤ C.rad x := by
      rw [← inv_inv (C.rad x)]
      exact inv_anti₀ (inv_pos.mpr hpos) (hR.trans (by linarith))
    exact ⟨hxR, (min_le_right _ _).trans hrad⟩
  · have hr := (ENNReal.toReal_lt_toReal (by simp) (measure_ne_top μ _) ).mpr hn
    exact (le_max_left (1 - ε) 0).trans_lt (by
      simpa only [measureReal_def, ENNReal.toReal_ofReal'] using hr)

/-- Cut a compact regular block into disjoint, open atoms with thin boundaries.
Each atom lies in the inner half of a Lyapunov chart, reserving space for
the neighbourhoods of the cells used in the first grid. -/
theorem exists_coarse_chart_atoms (C : LyapunovCharts T μ lam δ du ds)
    (hOpen : ∀ z ∈ C.reg, ball z (C.rad z ^ 2 / 2) ⊆
      C.chart z '' ball (0 : Coord du ds) (C.rad z / 2)) [IsFiniteMeasure μ]
    {R : Set M} (hReg : R ⊆ C.reg) {K : Set M} (hK : IsCompact K) (hKR : K ⊆ R) :
    ∃ (N : ℕ) (z : Fin N → M) (Q : Fin N → Set M) (D : ℝ),
      (∀ i, z i ∈ R ∧ IsOpen (Q i) ∧
        Q i ⊆ C.chart (z i) '' ball (0 : Coord du ds) (C.rad (z i) / 2)) ∧
      Pairwise (Function.onFun Disjoint Q) ∧ μ (K \ ⋃ i, Q i) = 0 ∧
      0 ≤ D ∧ ∀ t > 0, μ (thickening t (⋃ i, frontier (Q i))) ≤ ENNReal.ofReal (D * t) := by
  let lo (z : ↥R) := C.rad z ^ 2 / 4
  let hi (z : ↥R) := C.rad z ^ 2 / 2
  let V (z : ↥R) := C.chart z '' ball (0 : Coord du ds) (C.rad z / 2)
  have hCover : K ⊆ ⋃ z : ↥R, ball (z : M) (lo z) := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hKR hx⟩, mem_ball_self ?_⟩
    exact div_pos (sq_pos_of_pos (C.rad_pos x (hReg (hKR hx)))) (by norm_num)
  have hWidths (z : ↥R) : lo z < hi z := by
    dsimp only [lo, hi]
    linarith only [sq_pos_of_pos (C.rad_pos z (hReg z.property))]
  have hSub (z : ↥R) : ball (z : M) (hi z) ⊆ V z := hOpen z (hReg z.property)
  obtain ⟨N, j, Q, D, hQ, hDisj, hCov, hD⟩ :=
    exists_compact_chart_atoms μ hK (fun z : ↥R => (z : M)) lo hi V hCover hWidths hSub
  exact ⟨N, fun i => (j i : M), Q, D, fun i => ⟨(j i).property, hQ i⟩, hDisj, hCov, hD⟩

/-- An open atom inside a collared chart has a bounded open coordinate
domain. Measures of cells inside that domain are their ambient masses. -/
theorem coarse_chart_atom_coordinates (C : LyapunovCharts T μ lam δ du ds)
    {z : M} (hz : z ∈ C.reg) {Q : Set M} (hQ : IsOpen Q)
    (hSub : Q ⊆ C.chart z '' ball (0 : Coord du ds) (C.rad z / 2)) :
    let U := (C.chart z).symm '' Q
    IsOpen U ∧ U ⊆ ball 0 (C.rad z / 2) ∧ Bornology.IsBounded U ∧
      (∀ A ⊆ U, MeasurableSet A → measureInChart (C.chart z) μ Q A = μ (C.chart z '' A)) ∧
      measureInChart (C.chart z) μ Q U = μ Q := by
  let e := C.chart z
  let U := e.symm '' Q
  have hr := C.rad_pos z hz
  have hInner : ball (0 : Coord du ds) (C.rad z / 2) ⊆ e.source :=
    (ball_subset_ball (half_le_self hr.le)).trans (C.ball_subset_source z hz)
  have hTarget : Q ⊆ e.target := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := hSub hy
    exact e.map_source (hInner hp)
  have hU : U ⊆ ball 0 (C.rad z / 2) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨p, hp, hpEq⟩ := hSub hy
    rw [← hpEq, e.left_inv (hInner hp)]
    exact hp
  have hOpen : IsOpen U := e.symm.isOpen_image_of_subset_source hQ hTarget
  have hImage : e '' U = Q := by
    ext y
    constructor
    · rintro ⟨p, ⟨q, hq, rfl⟩, rfl⟩
      rwa [e.right_inv (hTarget hq)]
    · intro hy
      exact ⟨e.symm y, mem_image_of_mem _ hy, e.right_inv (hTarget hy)⟩
  have hMeasure (A : Set (Coord du ds)) (hAU : A ⊆ U) (hA : MeasurableSet A) :
      measureInChart e μ Q A = μ (e '' A) := by
    rw [measureInChart_apply e μ hQ.measurableSet hTarget hA (hAU.trans (hU.trans hInner)),
      inter_eq_left.mpr ((image_mono hAU).trans hImage.subset)]
  exact ⟨hOpen, hU, isBounded_ball.subset hU, hMeasure,
    (hMeasure U Subset.rfl hOpen.measurableSet).trans (congrArg μ hImage)⟩

/-- The boundary error of the first grid in a chart is paid from the
ambient boundary band of the initial atom. -/
theorem coarse_chart_atom_boundary (C : LyapunovCharts T μ lam δ du ds)
    {z : M} (hz : z ∈ C.reg) {Q : Set M} (hQ : IsOpen Q)
    (hSub : Q ⊆ C.chart z '' ball (0 : Coord du ds) (C.rad z / 2)) (s : ℝ) :
    let U := (C.chart z).symm '' Q
    measureInChart (C.chart z) μ Q (thickening s (frontier U)) ≤
      μ (thickening ((C.rad z)⁻¹ * s) (frontier Q)) := by
  let e := C.chart z
  let U := e.symm '' Q
  let V := ball (0 : Coord du ds) (C.rad z)
  let L := thickening s (frontier U)
  change measureInChart e μ Q L ≤ μ (thickening ((C.rad z)⁻¹ * s) (frontier Q))
  obtain ⟨hOpen, hU, hBdd, _, _⟩ := coarse_chart_atom_coordinates C hz hQ hSub
  have hr := C.rad_pos z hz
  have hUT : U ⊆ e.source :=
    hU.trans ((ball_subset_ball (half_le_self hr.le)).trans (C.ball_subset_source z hz))
  have hQV : Q ⊆ e.target := by
    rintro y hy
    obtain ⟨p, hp, rfl⟩ := hSub hy
    exact e.map_source (C.ball_subset_source z hz (ball_subset_ball (half_le_self hr.le) hp))
  have hEq : e '' U = Q := by
    ext y
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rwa [e.right_inv (hQV hq)]
    · intro hy
      exact ⟨e.symm y, mem_image_of_mem _ hy, e.right_inv (hQV hy)⟩
  have hClosure : closure U ⊆ V :=
    (closure_minimal (hU.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball (half_lt_self hr))
  have hClosureC : IsCompact (closure U) := hBdd.isCompact_closure
  have hBD : e '' (L ∩ U) ⊆ thickening ((C.rad z)⁻¹ * s) (frontier Q) := by
    rw [← hEq]
    refine (image_mono (inter_subset_inter_right _ (subset_closure.trans hClosure))).trans
      (image_thickening_frontier_subset e hOpen hClosureC
        (hClosure.trans (C.ball_subset_source z hz)) (frontier_subset_closure.trans hClosure)
        (inv_pos.mpr hr) (fun x hx y hy => C.dist_chart_le z hz x hx y hy))
  have hMeas : AEMeasurable e.symm (μ.restrict Q) :=
    (e.symm.continuousOn.mono hQV).aemeasurable hQ.measurableSet
  have hRestrict : (μ.restrict Q).map e.symm L = (μ.restrict Q).map e.symm (L ∩ U) := by
    rw [Measure.map_apply_of_aemeasurable hMeas isOpen_thickening.measurableSet,
      Measure.map_apply_of_aemeasurable hMeas (isOpen_thickening.measurableSet.inter hOpen.measurableSet),
      Measure.restrict_apply' hQ.measurableSet, Measure.restrict_apply' hQ.measurableSet]
    congr 1
    ext y
    constructor
    · rintro ⟨hy, hyQ⟩
      exact ⟨⟨hy, mem_image_of_mem _ hyQ⟩, hyQ⟩
    · exact fun hy => ⟨hy.1.1, hy.2⟩
  unfold measureInChart
  rw [hRestrict]
  change measureInChart e μ Q (L ∩ U) ≤ _
  rw [measureInChart_apply e μ hQ.measurableSet hQV
      (isOpen_thickening.measurableSet.inter hOpen.measurableSet) (inter_subset_right.trans hUT)]
  exact measure_mono (inter_subset_left.trans hBD)

/-- The first-grid atom can be read in the Lyapunov chart of any regular
point it contains. Its coordinate volume has order `R ^ (du + ds)`, so the
fine-grid minimum mass bound does not carry an additional coarse-scale loss. -/
theorem recentered_coarse_atom_bounds (C : LyapunovCharts T μ lam δ du ds)
    (hOpen : ∀ z ∈ C.reg, ball z (C.rad z ^ 2 / 2) ⊆
      C.chart z '' ball (0 : Coord du ds) (C.rad z / 2))
    {x y : M} {c p : Coord du ds} {R τ : ℝ}
    (hτ : 0 < τ) (hR : 0 < R) (hx : x ∈ C.pesinSet τ) (hy : y ∈ C.pesinSet τ)
    (hQ : euclideanRectangle c R R ⊆ ball 0 (C.rad x))
    (hp : p ∈ euclideanRectangle c R R) (hpy : C.chart x p = y)
    (hWidth : τ⁻¹ * (2 * Real.sqrt ((max du ds : ℕ) + 1) * R) ≤ τ ^ 2 / 2) :
    let Q := C.chart x '' euclideanRectangle c R R
    let U := (C.chart y).symm '' Q
    Q ⊆ C.chart y '' ball (0 : Coord du ds) (C.rad y / 2) ∧
      volume.real U ≤
        (2 * (τ⁻¹ ^ 2 * (2 * Real.sqrt ((max du ds : ℕ) + 1)))) ^ (du + ds) * R ^ (du + ds) := by
  let Q := C.chart x '' euclideanRectangle c R R
  let U := (C.chart y).symm '' Q
  let D := 2 * Real.sqrt ((max du ds : ℕ) + 1)
  let B := τ⁻¹ ^ 2 * D
  change Q ⊆ C.chart y '' ball 0 (C.rad y / 2) ∧ volume.real U ≤ (2 * B) ^ (du + ds) * R ^ (du + ds)
  have hRadX : (C.rad x)⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ hx.2
  have hRadY : (C.rad y)⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ hy.2
  have hτR : τ ^ 2 / 2 ≤ C.rad y ^ 2 / 2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hτ.le hy.2 2) (by norm_num)
  have hNear (m : M) (hm : m ∈ Q) : dist m y < τ⁻¹ * (D * R) := by
    obtain ⟨q, hq, rfl⟩ := hm
    have hpD := norm_sub_lt_of_mem_euclideanRectangle hR le_rfl hp
    have hqD := norm_sub_lt_of_mem_euclideanRectangle hR le_rfl hq
    have hd : dist q p < D * R := by
      rw [← dist_eq_norm] at hpD hqD
      dsimp [D]
      linarith only [hpD, hqD, dist_triangle_right q p c]
    rw [← hpy]
    exact ((C.dist_chart_le x hx.1 q (hQ hq) p (hQ hp)).trans
      (mul_le_mul_of_nonneg_right hRadX dist_nonneg)).trans_lt
      (mul_lt_mul_of_pos_left hd (inv_pos.mpr hτ))
  have hY : Q ⊆ C.chart y '' ball 0 (C.rad y / 2) :=
    fun m hm => hOpen y hy.1 (mem_ball.mpr ((hNear m hm).trans_le (hWidth.trans hτR)))
  refine ⟨hY, ?_⟩
  have hU : U ⊆ euclideanRectangle 0 (B * R) (B * R) := by
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨q, hq, hqm⟩ := hY hm
    have hqRad := ball_subset_ball (half_le_self (C.rad_pos y hy.1).le) hq
    have hInv : (C.chart y).symm m = q := hqm ▸ (C.chart y).left_inv (C.ball_subset_source y hy.1 hqRad)
    rw [hInv]
    have hN : ‖q‖ < B * R := by
      have hcmp := C.dist_le_chart y hy.1 q hqRad 0 (mem_ball_self (C.rad_pos y hy.1))
      rw [hqm, C.chart_zero y hy.1, dist_zero_right] at hcmp
      calc
        _ ≤ τ⁻¹ * dist m y := hcmp.trans (mul_le_mul_of_nonneg_right hRadY dist_nonneg)
        _ < τ⁻¹ * (τ⁻¹ * (D * R)) := mul_lt_mul_of_pos_left (hNear m hm) (inv_pos.mpr hτ)
        _ = _ := by dsimp [B]; ring
    exact ⟨ball_subset_euclideanCube _ _ (mem_ball_zero_iff.mpr ((norm_fst_le q).trans_lt hN)),
      ball_subset_euclideanCube _ _ (mem_ball_zero_iff.mpr ((norm_snd_le q).trans_lt hN))⟩
  have hB : 0 ≤ B := by dsimp [B, D]; positivity
  have hn : 0 ≤ B * R := mul_nonneg hB hR.le
  calc
    _ ≤ volume.real (euclideanRectangle 0 (B * R) (B * R)) := by
      exact ENNReal.toReal_mono (by
        rw [volume_euclideanRectangle]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (measure_mono hU)
    _ = _ := by
      rw [volume_real_euclideanRectangle _ hn hn, ← pow_add, ← mul_pow]
      ring

/-- Recover the full ambient boundary band of a first-grid cell from the
band in its original chart. The substantially larger chart domain makes
the inverse chart available even for exterior points of the band. -/
theorem thickening_coarse_cell_frontier_subset (C : LyapunovCharts T μ lam δ du ds)
    {x : M} {τ R s : ℝ} {c : Coord du ds}
    (hτ : 0 < τ) (hx : x ∈ C.pesinSet τ)
    (hInside : ∀ p : Coord du ds, ‖p‖ ≤ 3 / 4 * C.rad x →
      ball (C.chart x p) (C.rad x ^ 2 / 4) ⊆ C.chart x '' ball 0 (C.rad x))
    (hQ : euclideanRectangle c R R ⊆ ball 0 (C.rad x / 2)) (hs : s ≤ τ ^ 2 / 4) :
    thickening s (frontier (C.chart x '' euclideanRectangle c R R)) ⊆
      C.chart x '' thickening (τ⁻¹ * s) (frontier (euclideanRectangle c R R)) := by
  let U := euclideanRectangle c R R
  let e := C.chart x
  have hr := C.rad_pos x hx.1
  have hBnd : closure U ⊆ closedBall 0 (C.rad x / 2) :=
    closure_minimal (hQ.trans ball_subset_closedBall) isClosed_closedBall
  have hR : closure U ⊆ ball 0 (C.rad x) :=
    hBnd.trans (closedBall_subset_ball (half_lt_self hr))
  have hCompact : IsCompact (closure U) := (isBounded_ball.subset hQ).isCompact_closure
  intro q hq
  obtain ⟨m, hm, hqm⟩ := mem_thickening_iff.mp hq
  change m ∈ frontier (e '' U) at hm
  rw [← image_frontier_of_isCompact_closure e (isOpen_euclideanRectangle c R R) hCompact
    (hR.trans (C.ball_subset_source x hx.1))] at hm
  obtain ⟨p, hp, hpm⟩ := hm
  have hp₀ : ‖p‖ ≤ C.rad x / 2 := by
    simpa only [mem_closedBall, dist_zero_right] using hBnd (frontier_subset_closure hp)
  have hsRad : s ≤ C.rad x ^ 2 / 4 := hs.trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hτ.le hx.2 2) (by norm_num))
  rw [← hpm] at hqm
  obtain ⟨w, hw, rfl⟩ :=
    hInside p (by linarith) (mem_ball.mpr (hqm.trans_le hsRad))
  refine ⟨w, mem_thickening_iff.mpr ⟨p, hp, ?_⟩, rfl⟩
  calc
    _ ≤ (C.rad x)⁻¹ * dist (e w) (e p) := C.dist_le_chart x hx.1 w hw p (hR (frontier_subset_closure hp))
    _ ≤ τ⁻¹ * dist (e w) (e p) := mul_le_mul_of_nonneg_right (inv_anti₀ hτ hx.2) dist_nonneg
    _ < τ⁻¹ * s := mul_lt_mul_of_pos_left hqm (inv_pos.mpr hτ)

end RenormalisationCLT.Pesin.Maldonado
