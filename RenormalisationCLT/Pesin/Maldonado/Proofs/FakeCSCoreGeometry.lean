import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBTracking
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSComponents
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSLeafTransport
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesMixing
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesShifting
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Plaques

/-! Protection of a source or terminal reference seed by the P4 margin. -/

open Set Metric MeasureTheory Manifold Bundle
open scoped NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {τ η D γ l r ξ : ℝ} {B : BoxFamily M du ds}

set_option synthInstance.maxHeartbeats 150000 in
/-- A terminal horizontal label can be anywhere in its unstable cube.
Only the centre-stable displacement from the P4 reference is paid in this test. -/
theorem mem_hat_of_horizontal_mem_and_stable_near_core (i : Fin B.N) (hl : 0 < l)
    {p q : Coord du ds} (hp : p ∈ B.hat ξ r i \ boundaryLayer (B.hat ξ r i) l)
    (hq : q.1 ∈ chartCube (B.c i).1 ξ) (hNear : dist q.2 p.2 < l) : q ∈ B.hat ξ r i := by
  have hFar : p ∉ thickening l (frontier (B.hat ξ r i)) := by
    intro h
    obtain ⟨y, hy, hpy⟩ := mem_thickening_iff.mp h
    exact hp.2 ((infDist_le_dist_of_mem hy).trans_lt hpy)
  have hInner : ball p l ⊆ B.hat ξ r i :=
    ball_subset_of_notMem_thickening_frontier ((isOpen_chartCube _ _).prod (isOpen_chartCube _ _))
      hp.1 hl (convex_ball _ _).isPreconnected hFar
  have hNear' : (p.1, q.2) ∈ ball p l := by
    change max (dist p.1 p.1) (dist q.2 p.2) < l
    rw [dist_self]
    exact max_lt_iff.mpr ⟨hl, hNear⟩
  exact ⟨hq, (hInner hNear').2⟩

set_option synthInstance.maxHeartbeats 150000 in
/-- A point in the P4 core may be displaced by `τ * l` in the ambient
metric while staying in the good box. -/
theorem ball_subset_box_of_mem_coreBox
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    (hB : IsGoodBoxFamily C τ η D γ l r ξ B) (hτ : 0 < τ) (hξ : 0 < ξ) (hrξ : r ≤ ξ)
    (hl : 0 < l) (hlSmall : l ≤ τ / 4) (hSize : (2 * τ⁻¹ ^ 2 + 1) * ξ ≤ 3 / 4 * τ)
    {i : Fin B.N} {x : M} (hx : x ∈ B.coreBox C ξ r l i) : ball x (τ * l) ⊆ B.box C ξ r i := by
  obtain ⟨p, hp, rfl⟩ := hx
  let z := B.z i
  have hz := hB.center_mem i
  have hpSize := GoodBoxesMixing.norm_lt_of_mem_boxSet hξ hrξ hp.1
  have hp' : ‖p‖ ≤ 3 / 4 * C.rad z := by
    have hA : ‖p‖ ≤ (2 * τ⁻¹ ^ 2 + 1) * ξ := by nlinarith only [hpSize, hB.norm_c_lt i]
    exact (hA.trans hSize).trans (mul_le_mul_of_nonneg_left hz.2 (by norm_num))
  have hFar : p ∉ thickening l (frontier (B.hat ξ r i)) := by
    intro h
    obtain ⟨q, hq, hpq⟩ := mem_thickening_iff.mp h
    exact hp.2 ((infDist_le_dist_of_mem hq).trans_lt hpq)
  have hInner : ball p l ⊆ B.hat ξ r i :=
    ball_subset_of_notMem_thickening_frontier ((isOpen_chartCube _ _).prod (isOpen_chartCube _ _))
      hp.1 hl (convex_ball _ _).isPreconnected hFar
  have hAmbient : τ * l ≤ C.rad z ^ 2 / 4 := by
    calc
      _ ≤ τ * (τ / 4) := mul_le_mul_of_nonneg_left hlSmall hτ.le
      _ = τ ^ 2 / 4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hτ.le hz.2 2) (by norm_num)
  intro y hy
  obtain ⟨q, hq, rfl⟩ := ball_subset_chart_image_of_interior (I := I) C hz.1 hp'
    (ball_subset_ball hAmbient hy)
  have hDist := C.dist_le_chart z hz.1 q hq p (hB.hat_subset i hp.1)
  have hQ : q ∈ ball p l := by
    rw [mem_ball]
    calc
      _ ≤ (C.rad z)⁻¹ * dist (C.chart z q) (C.chart z p) := hDist
      _ < (C.rad z)⁻¹ * (τ * l) := mul_lt_mul_of_pos_left (mem_ball.mp hy)
        (inv_pos.mpr (C.rad_pos z hz.1))
      _ ≤ τ⁻¹ * (τ * l) := mul_le_mul_of_nonneg_right (inv_anti₀ hτ hz.2) (mul_nonneg hτ.le hl.le)
      _ = _ := by field_simp [hτ.ne']
  exact mem_image_of_mem _ (hInner hQ)

/-- Pulling a terminal path back through one source core stays in the original
component whenever every point obeys the P4 displacement bound. -/
theorem preimage_path_mem_component_of_coreBox
    {Bb : BoxFamily M du ds} {ξb rb : ℝ} {n : ℕ} {j : Fin B.N}
    {Ij : Finset (Fin Bb.N)} {i : Fin Bb.N} (hi : i ∈ Ij)
    {w y : M} (ζ : Path ((⇑T)^[n] w) y) (hζ : range ζ ⊆ Bb.box C ξb rb i)
    {s : ℝ} (hBall : ball w s ⊆ B.box C ξ r j)
    (hShift : ∀ a, dist ((⇑T.symm)^[n] (ζ a)) w < s) :
    (⇑T.symm)^[n] y ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) w := by
  let f := (⇑T.symm)^[n] ∘ ζ
  have hLeft : Function.LeftInverse (⇑T.symm) (⇑T) := T.symm_apply_apply
  have hRight : Function.LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
  have hIn : range f ⊆ B.pullbackSet C Bb ξ r ξb rb n j Ij := by
    rintro _ ⟨a, rfl⟩
    refine ⟨hBall (mem_ball.mpr (hShift a)), mem_iUnion₂.mpr ⟨i, hi, ?_⟩⟩
    change (⇑T)^[n] ((⇑T.symm)^[n] (ζ a)) ∈ Bb.box C ξb rb i
    rw [hRight.iterate n (ζ a)]
    exact hζ (mem_range_self a)
  have hPre : IsPreconnected (range f) :=
    isPreconnected_range ((T.symm.continuous.iterate n).comp ζ.continuous)
  have hw : w ∈ range f := ⟨0, by simp only [f, Function.comp_apply, ζ.source, hLeft.iterate n w]⟩
  exact (hPre.subset_connectedComponentIn hw hIn) ⟨1, by simp only [f, Function.comp_apply, ζ.target]⟩

/-- For every desired terminal label, pull an anchor on the reference P6
plaque back into the same source component. -/
theorem exists_pullback_anchor_in_component [BorelSpace M]
    {Bb : BoxFamily M du ds} {ξb rb lb : ℝ}
    (hBb : IsGoodBoxFamily C τ η D γ lb rb ξb Bb) (hτ : 0 < τ) (hξb : 0 < ξb)
    {n : ℕ} {j : Fin B.N} {Ij : Finset (Fin Bb.N)} {i : Fin Bb.N} (hi : i ∈ Ij) {w x : M}
    (hw : w ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x)
    (hwGood : (⇑T)^[n] w ∈ Bb.goodCenters C ξb rb lb τ i)
    {s : ℝ} (hBall : ball w s ⊆ B.box C ξ r j)
    (hShift : ∀ y ∈ Bb.plaqueOf C ξb rb τ i ((⇑T)^[n] w), dist ((⇑T.symm)^[n] y) w < s)
    {a : Eu du} (ha : a ∈ chartCube (Bb.c i).1 ξb) :
    ∃ z ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
      (⇑T)^[n] z ∈ Bb.plaqueOf C ξb rb τ i ((⇑T)^[n] w) ∧
      ((C.chart (Bb.z i)).symm ((⇑T)^[n] z)).1 = a ∧ dist z w < s := by
  let y₀ := (⇑T)^[n] w
  have hY₀ : y₀ ∈ Bb.plaqueOf C ξb rb τ i y₀ := by
    have hZ : (0 : Coord du ds) ∈ C.chartUnstable y₀ := ⟨0, fun k => by simp [bwd_zero_of_chart]⟩
    refine ⟨⟨0, ⟨hZ, by simpa using hτ⟩, C.chart_zero y₀ hwGood.2.1⟩, ?_⟩
    exact coreBox_subset_box i hwGood.1
  obtain ⟨y, hy, hLabel, ζ, hζ⟩ := hBb.exists_plaqueOf_path_to_label hξb hwGood hY₀ ha
  have hz := preimage_path_mem_component_of_coreBox hi ζ (hζ.trans inter_subset_right) hBall
    (fun a => hShift _ (hζ (mem_range_self a)))
  have hInv : Function.LeftInverse (⇑T) (⇑T.symm) := T.apply_symm_apply
  refine ⟨(⇑T.symm)^[n] y, ?_, ?_, ?_, hShift y hy⟩
  · rw [connectedComponentIn_eq hw]
    exact hz
  · rwa [hInv.iterate n y]
  · rwa [hInv.iterate n y]

/-- The centre-stable coordinate of a terminal P6 plaque varies by
`2 * K * ξ^(1+γ)` from the terminal reference point. -/
theorem norm_sub_le_of_uniformSlope_on_chartCube
    {g : Eu du → Eu ds} (hg : Differentiable ℝ g) (c : Eu du)
    {ξ γ K : ℝ} (hξ : 0 < ξ) (hK : 0 ≤ K)
    (hDer : ∀ a ∈ chartCube c ξ, ‖fderiv ℝ g a‖ ≤ K * ξ ^ γ)
    {a b : Eu du} (ha : a ∈ chartCube c ξ) (hb : b ∈ chartCube c ξ) :
    ‖g a - g b‖ ≤ 2 * K * ξ ^ (1 + γ) := by
  have hBase : Convex ℝ (chartCube c ξ) := convex_euclideanCube _ _
  have ha' := mem_ball.mp (chartCube_subset_ball _ hξ ha)
  have hb' := mem_ball.mp (chartCube_subset_ball _ hξ hb)
  have hDist : ‖a - b‖ ≤ 2 * ξ := by
    rw [← dist_eq_norm]
    exact (dist_triangle_right _ _ c).trans (by linarith)
  calc
    _ ≤ (K * ξ ^ γ) * ‖a - b‖ :=
      hBase.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hg x) hDer hb ha
    _ ≤ (K * ξ ^ γ) * (2 * ξ) := mul_le_mul_of_nonneg_left hDist
      (mul_nonneg hK (Real.rpow_nonneg hξ.le _))
    _ = _ := by rw [Real.rpow_add hξ, Real.rpow_one]; ring

/-- The horizontal values stay in the open coordinate cube even on the
boundary of the stable cube. -/
theorem mapsTo_closure_chartCube_of_reference_margin
    {φ : Eu ds → Eu du} {A : ℝ≥0} (hφ : LipschitzWith A φ) (c : Coord du ds)
    {ξ r σ D : ℝ} (hr : 0 < r)
    {a : Eu du} (ha : a ∈ chartCube c.1 ((1 - σ) * ξ))
    {b : Eu ds} (hb : b ∈ chartCube c.2 r) (hAnchor : dist (φ b) a ≤ D)
    (hMargin : D + 2 * (A : ℝ) * r ≤ σ * ξ / Real.sqrt (du + 1)) :
    MapsTo φ (closure (chartCube c.2 r)) (chartCube c.1 ξ) := by
  intro p hp
  have hp' := mem_closedBall.mp ((closure_minimal
    ((chartCube_subset_ball c.2 hr).trans ball_subset_closedBall) isClosed_closedBall) hp)
  have hb' := mem_ball.mp (chartCube_subset_ball c.2 hr hb)
  have hSep : dist p b ≤ 2 * r := (dist_triangle_right _ _ c.2).trans (by linarith)
  have hOsc : dist (φ p) a ≤ 2 * (A : ℝ) * r + D := by
    calc
      _ ≤ dist (φ p) (φ b) + dist (φ b) a := dist_triangle _ _ _
      _ ≤ (A : ℝ) * (2 * r) + D :=
        add_le_add ((hφ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hSep A.coe_nonneg)) hAnchor
      _ = _ := by ring
  intro i
  have hCoord := (PiLp.norm_apply_le (φ p - a) i).trans (by simpa only [dist_eq_norm] using hOsc)
  rw [Real.norm_eq_abs, PiLp.sub_apply] at hCoord
  have ha' : |a i - c.1 i| < (1 - σ) * ξ / Real.sqrt (du + 1) := by
    simpa only [Fintype.card_fin] using ha i
  change |(φ p) i - c.1 i| < ξ / Real.sqrt ((Fintype.card (Fin du) : ℝ) + 1)
  rw [Fintype.card_fin]
  calc
    _ = |((φ p) i - a i) + (a i - c.1 i)| := by rw [sub_add_sub_cancel]
    _ ≤ |(φ p) i - a i| + |a i - c.1 i| := abs_add_le _ _
    _ < (2 * (A : ℝ) * r + D) + ((1 - σ) * ξ / Real.sqrt (du + 1)) :=
      add_lt_add_of_le_of_lt hCoord ha'
    _ ≤ _ := by
      have hEq : σ * ξ / Real.sqrt (du + 1) + (1 - σ) * ξ / Real.sqrt (du + 1) =
          ξ / Real.sqrt (du + 1) := by rw [← add_div]; congr 1; ring
      linarith only [hMargin, hEq]

/-- The graph stays in the coordinate box along its whole stable base. -/
theorem vGraph_subset_boxSet_of_reference_margin
    {φ : Eu ds → Eu du} {A : ℝ≥0} (hφ : LipschitzWith A φ) (c : Coord du ds)
    {ξ r σ D : ℝ} (hr : 0 < r)
    {a : Eu du} (ha : a ∈ chartCube c.1 ((1 - σ) * ξ))
    {b : Eu ds} (hb : b ∈ chartCube c.2 r) (hAnchor : dist (φ b) a ≤ D)
    (hMargin : D + 2 * (A : ℝ) * r ≤ σ * ξ / Real.sqrt (du + 1)) :
    vGraph c r φ ⊆ boxSet c ξ r := by
  intro p hp
  exact ⟨hp.2.symm ▸ mapsTo_closure_chartCube_of_reference_margin hφ c hr ha hb hAnchor hMargin
    (subset_closure hp.1), hp.1⟩

/-- Finish the full crossing once the model orbit has the prescribed terminal
label and keeps its centre-stable coordinate within the terminal P4 margin. -/
theorem fakeCSLeaf_eq_vGraph_of_stable_terminal_margin
    {Bb : BoxFamily M du ds} {ξb rb lb : ℝ}
    (hB : IsGoodBoxFamily C τ η D γ l r ξ B) (hBb : IsGoodBoxFamily C τ η D γ lb rb ξb Bb)
    (hlb : 0 < lb) {n : ℕ} {j : Fin B.N} {Ij : Finset (Fin Bb.N)} {i : Fin Bb.N} (hi : i ∈ Ij)
    {x : M} (hx : x ∈ B.pullbackSet C Bb ξ r ξb rb n j Ij) (hxi : (⇑T)^[n] x ∈ Bb.box C ξb rb i)
    {φ : Eu ds → Eu du} (hφ : Continuous φ) (hBox : vGraph (B.c j) r φ ⊆ B.hat ξ r j)
    (hSubset : (C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x ⊆ vGraph (B.c j) r φ)
    {p₀ : Coord du ds} (hp₀ : p₀ ∈ Bb.hat ξb rb i \ boundaryLayer (Bb.hat ξb rb i) lb)
    (hFinal : ∀ p ∈ vGraph (B.c j) r φ, ∃ q : Coord du ds,
      C.chart (Bb.z i) q = (⇑T)^[n] (C.chart (B.z j) p) ∧
      q.1 = ((C.chart (Bb.z i)).symm ((⇑T)^[n] x)).1 ∧ dist q.2 p₀.2 < lb) :
    (C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x = vGraph (B.c j) r φ := by
  refine fakeCSLeaf_eq_vGraph_of_crossing C hB hi hx hφ hBox hSubset ?_ hxi
  intro p hp
  obtain ⟨q, hq, hLabel, hStable⟩ := hFinal p hp
  let e := C.chart (Bb.z i)
  have hLabelMem : ((e.symm ((⇑T)^[n] x)).1 : Eu du) ∈ chartCube (Bb.c i).1 ξb := by
    obtain ⟨u, hu, hU⟩ := hxi
    change e u = (⇑T)^[n] x at hU
    rw [← hU, e.left_inv (C.ball_subset_source _ (hBb.center_mem i).1 (hBb.hat_subset i hu))]
    exact hu.1
  have hqB := mem_hat_of_horizontal_mem_and_stable_near_core i hlb hp₀
    (by rw [hLabel]; exact hLabelMem) hStable
  refine ⟨hxi, ⟨q, hqB, hq⟩, ?_⟩
  rw [← hq, e.left_inv (C.ball_subset_source _ (hBb.center_mem i).1 (hBb.hat_subset i hqB))]
  exact hLabel

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
