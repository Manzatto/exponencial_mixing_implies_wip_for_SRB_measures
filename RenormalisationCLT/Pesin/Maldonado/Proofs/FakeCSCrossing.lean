import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSCoreGeometry
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSGraphInBox
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSVertical
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52EffectiveBounds

/-! The complete crossing of a component with the two P4 margins. -/

open Set Metric MeasureTheory Manifold Bundle
open scoped NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T μ lam δ du ds} {τ η D γ l r ξ lb rb ξb : ℝ}
  {B Bb : BoxFamily M du ds}

private theorem mem_chartTarget_of_mem_box (hB : IsGoodBoxFamily C τ η D γ l r ξ B)
    {j : Fin B.N} {x : M} (hx : x ∈ B.box C ξ r j) : x ∈ (C.chart (B.z j)).target := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact (C.chart (B.z j)).map_source (C.ball_subset_source _ (hB.center_mem j).1 (hB.hat_subset j hp))

set_option synthInstance.maxHeartbeats 150000 in
include I in
/-- The model leaf crosses the full source box. The initial margin controls
the pullback of the terminal anchor. The terminal margin controls the stable
drift along the whole model leaf, with its terminal unstable label fixed. -/
theorem isMostlyVertical_of_model_with_core_margins
    (hB : IsGoodBoxFamily C τ η D γ l r ξ B) (hBb : IsGoodBoxFamily C τ η D γ lb rb ξb Bb)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hξb : 0 < ξb) (hr : 0 < r) (hrξ : r ≤ ξ) (hrbξb : rb ≤ ξb)
    (hl : 0 < l) (hlSmall : l ≤ τ / 4) (hlb : 0 < lb) (hlbSmall : lb ≤ τ / 4)
    (hRoom : (2 * τ⁻¹ ^ 2 + 1) * ξ ≤ 3 / 4 * τ)
    (hRoomb : (2 * τ⁻¹ ^ 2 + 1) * ξb ≤ 3 / 4 * τ)
    {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} {j : Fin B.N} {Ij : Finset (Fin Bb.N)} {i : Fin Bb.N} (hi : i ∈ Ij)
    {x w : M} (hx : x ∈ B.pullbackSet C Bb ξ r ξb rb n j Ij) (hxi : (⇑T)^[n] x ∈ Bb.box C ξb rb i)
    (hw : w ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x)
    (hwCore : w ∈ B.coreBox C ξ r l j) (hwHoriz : w ∈ B.horizontalCoreBox C ξ r σ j)
    (hwTerm : (⇑T)^[n] w ∈ Bb.goodCenters C ξb rb lb τ i)
    (hShift : ∀ y ∈ Bb.plaqueOf C ξb rb τ i ((⇑T)^[n] w), dist ((⇑T.symm)^[n] y) w < τ * l)
    {S : ℝ} (hS : 0 ≤ S)
    (hStable : ∀ y ∈ Bb.plaqueOf C ξb rb τ i ((⇑T)^[n] w),
      dist ((C.chart (Bb.z i)).symm y).2 ((C.chart (Bb.z i)).symm ((⇑T)^[n] w)).2 ≤ S)
    (hTermMargin : 2 * τ⁻¹ ^ 4 * Real.exp (2 * Real.sqrt δ * n) * r + S < lb)
    {ψ : Eu ds → Eu du} {α Aψ : ℝ} (hAψ : 0 ≤ Aψ) (hAψ₁ : Aψ ≤ 1) (hψ : IsC1Hol α Aψ ψ)
    (hSourceMargin : l + 2 * Aψ * r ≤ σ * ξ / Real.sqrt (du + 1))
    (F : CSGraphFoliation du ds) (A Ab : Coord du ds →L[ℝ] Coord du ds) (b bb : Coord du ds)
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ < 1)
    (hAff : ∀ p ∈ (C.chart w).source, (C.chart (B.z j)).symm (C.chart w p) = A p + b)
    (hAffb : ∀ p ∈ (C.chart ((⇑T)^[n] w)).source,
      (C.chart (Bb.z i)).symm (C.chart ((⇑T)^[n] w) p) = Ab p + bb)
    (hTarget : ∀ y ∈ B.box C ξ r j, y ∈ (C.chart w).target)
    (hEq : (fun p => A p + b) '' C.fakeLeaf w n F ((C.chart w).symm x) = {q | q.1 = ψ q.2})
    (hSub : (C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x ⊆ vGraph (B.c j) r ψ)
    (hLabel : ∀ p ∈ C.fakeLeaf w n F ((C.chart w).symm x),
      (Ab (C.fwd w n p) + bb).1 = ((C.chart (Bb.z i)).symm ((⇑T)^[n] x)).1)
    (hRealize : ∀ u ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
      ∀ v ∈ B.box C ξ r j, (C.chart w).symm u ∈ C.fakeLeaf w n F ((C.chart w).symm x) →
      (C.chart w).symm v ∈ C.fakeLeaf w n F ((C.chart w).symm x) →
      C.fwd w n ((C.chart w).symm v) ∈ (C.chart ((⇑T)^[n] w)).source ∧
      C.chart ((⇑T)^[n] w) (C.fwd w n ((C.chart w).symm v)) = (⇑T)^[n] v ∧
      dist ((⇑T)^[n] u) ((⇑T)^[n] v) ≤ τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * n) * dist u v) :
    MapsTo ψ (closure (chartCube (B.c j).2 r)) (chartCube (B.c j).1 ξ) ∧
      (C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x = vGraph (B.c j) r ψ := by
  let e := C.chart (B.z j)
  let eb := C.chart (Bb.z i)
  let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
  let V := vGraph (B.c j) r ψ
  let label := (eb.symm ((⇑T)^[n] x)).1
  let G := C.fakeLeaf w n F ((C.chart w).symm x)
  have hLabelBox : label ∈ chartCube (Bb.c i).1 ξb := (symm_mem_hat_of_mem_box hBb hxi).1
  have hBall := ball_subset_box_of_mem_coreBox (I := I) hB hτ hξ hrξ hl hlSmall hRoom hwCore
  obtain ⟨z, hz, hzTerm, hzLabel, hzNear⟩ :=
    exists_pullback_anchor_in_component hBb hτ hξb hi hw hwTerm hBall hShift hLabelBox
  have hzLeaf : z ∈ B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x :=
    ⟨hz, mem_iUnion₂.mpr ⟨i, hi, hxi, hzTerm.2, hzLabel⟩⟩
  have hZV : e.symm z ∈ V := hSub (mem_image_of_mem _ hzLeaf)
  have hwBox : w ∈ B.box C ξ r j := coreBox_subset_box j hwCore
  have hzBox : z ∈ B.box C ξ r j := (connectedComponentIn_subset U x hz).1
  have hWPos : (e.symm w).1 ∈ chartCube (B.c j).1 ((1 - σ) * ξ) :=
    (mem_horizontalCoreBox_iff hB hξ.le hσ hwBox).mp hwHoriz
  have hInv (y : M) (hy : y ∈ B.box C ξ r j) : e (e.symm y) = y :=
    e.right_inv (mem_chartTarget_of_mem_box hB hy)
  have hZW : dist (e.symm z) (e.symm w) ≤ l := by
    have h := C.dist_le_chart _ (hB.center_mem j).1 _ (hB.hat_subset j (symm_mem_hat_of_mem_box hB hzBox))
      _ (hB.hat_subset j (symm_mem_hat_of_mem_box hB hwBox))
    change _ ≤ (C.rad (B.z j))⁻¹ * dist (e (e.symm z)) (e (e.symm w)) at h
    rw [hInv z hzBox, hInv w hwBox] at h
    calc
      _ ≤ (C.rad (B.z j))⁻¹ * dist z w := h
      _ ≤ τ⁻¹ * (τ * l) := mul_le_mul (inv_anti₀ hτ (hB.center_mem j).2) hzNear.le dist_nonneg
        (inv_nonneg.mpr hτ.le)
      _ = _ := by field_simp [hτ.ne']
  have hLip : LipschitzWith Aψ.toNNReal ψ :=
    lipschitzWith_of_nnNorm_fderiv_le (hψ.1.differentiable one_ne_zero) (fun p =>
      NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hAψ]; exact hψ.2.1 p))
  have hClosure : MapsTo ψ (closure (chartCube (B.c j).2 r)) (chartCube (B.c j).1 ξ) :=
    mapsTo_closure_chartCube_of_reference_margin (D := l) hLip (B.c j) hr hWPos hZV.1
      (by rw [← hZV.2]; exact (le_max_left _ _).trans hZW)
      (by rwa [Real.coe_toNNReal _ hAψ])
  have hBox : V ⊆ B.hat ξ r j := fun _ hp => ⟨hp.2.symm ▸ hClosure (subset_closure hp.1), hp.1⟩
  have hRead {p : Coord du ds} (hp : p ∈ V) : (C.chart w).symm (e p) ∈ G := by
    have hP : p ∈ (fun p => A p + b) '' G := by rw [hEq]; exact hp.2
    exact read_mem_set_of_affine_transition A b hA hAff
      (C.ball_subset_source _ (hB.center_mem j).1 (hB.hat_subset j (hBox hp)))
      (hTarget _ (mem_image_of_mem e (hBox hp))) hP
  have hzRead : (C.chart w).symm z ∈ G := by rw [← hInv z hzBox]; exact hRead hZV
  obtain ⟨p₀, hp₀, hp₀Eq⟩ := hwTerm.1
  have hp₀Read : eb.symm ((⇑T)^[n] w) = p₀ := by
    change eb p₀ = _ at hp₀Eq
    rw [← hp₀Eq, eb.left_inv (C.ball_subset_source _ (hBb.center_mem i).1 (hBb.hat_subset i hp₀.1))]
  let ua := (⇑T)^[n] z
  let qa := eb.symm ua
  have haHat : qa ∈ Bb.hat ξb rb i := symm_mem_hat_of_mem_box hBb hzTerm.2
  have haInv : eb qa = ua := eb.right_inv (mem_chartTarget_of_mem_box hBb hzTerm.2)
  have haSize : ‖qa‖ ≤ 3 / 4 * C.rad (Bb.z i) := by
    have h := GoodBoxesMixing.norm_lt_of_mem_boxSet hξb hrbξb haHat
    have hA : ‖qa‖ ≤ (2 * τ⁻¹ ^ 2 + 1) * ξb := by nlinarith only [h, hBb.norm_c_lt i]
    exact (hA.trans hRoomb).trans (mul_le_mul_of_nonneg_left (hBb.center_mem i).2 (by norm_num))
  have hEqV : (C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x = V := by
    refine fakeCSLeaf_eq_vGraph_of_stable_terminal_margin (C := C) hB hBb hlb hi hx hxi
      hψ.1.continuous hBox hSub hp₀ ?_
    intro p hp
    let v := e p
    let q' := C.fwd w n ((C.chart w).symm v)
    obtain ⟨hqSrc, hqEq, hSep⟩ := hRealize z hz v (mem_image_of_mem e (hBox hp)) hzRead (hRead hp)
    have hNearInitial : dist z v ≤ 2 * τ⁻¹ * r := by
      rw [← hInv z hzBox]
      exact dist_image_verticalGraph_in_chartCubes_le e ψ (hLip.weaken (NNReal.coe_le_coe.mp
        (by rw [Real.coe_toNNReal _ hAψ]; exact hAψ₁))) (B.c j) hr (inv_nonneg.mpr hτ.le)
        (fun u hu v hv => (C.dist_chart_le _ (hB.center_mem j).1 _ (hB.hat_subset j hu)
          _ (hB.hat_subset j hv)).trans (mul_le_mul_of_nonneg_right
            (inv_anti₀ hτ (hB.center_mem j).2) dist_nonneg)) (hBox hZV) (hBox hp) hZV.2 hp.2
    have hAmbient : dist ((⇑T)^[n] v) ua ≤ 2 * τ⁻¹ ^ 3 * Real.exp (2 * Real.sqrt δ * n) * r := by
      rw [dist_comm]
      exact hSep.trans ((mul_le_mul_of_nonneg_left hNearInitial (by positivity)).trans_eq (by ring))
    have hAmbient' : dist ((⇑T)^[n] v) ua < τ * lb := hAmbient.trans_lt (by
      have h := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_add_of_nonneg_right hS) hTermMargin) hτ
      refine lt_of_eq_of_lt ?_ h
      field_simp [hτ.ne'])
    have hRad : τ * lb ≤ C.rad (Bb.z i) ^ 2 / 4 := by
      calc
        _ ≤ τ * (τ / 4) := mul_le_mul_of_nonneg_left hlbSmall hτ.le
        _ = τ ^ 2 / 4 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hτ.le (hBb.center_mem i).2 2) (by norm_num)
    obtain ⟨q, hqBall, hqReal⟩ := ball_subset_chart_image_of_interior (I := I) C (hBb.center_mem i).1 haSize
      (by rw [haInv]; exact mem_ball.mpr (hAmbient'.trans_le hRad))
    have hqRead : eb.symm ((⇑T)^[n] v) = q := by
      change eb q = _ at hqReal
      rw [← hqReal, eb.left_inv (C.ball_subset_source _ (hBb.center_mem i).1 hqBall)]
    have hLabel' : q.1 = label := by
      have h := hAffb q' hqSrc
      rw [hqEq, hqRead] at h
      exact (congrArg Prod.fst h).trans (hLabel _ (hRead hp))
    have hStable' : dist q.2 qa.2 ≤ 2 * τ⁻¹ ^ 4 * Real.exp (2 * Real.sqrt δ * n) * r := by
      have h := C.dist_le_chart _ (hBb.center_mem i).1 q hqBall qa (hBb.hat_subset i haHat)
      change _ ≤ (C.rad (Bb.z i))⁻¹ * dist (eb q) (eb qa) at h
      rw [hqReal, haInv] at h
      calc
        _ ≤ dist q qa := le_max_right _ _
        _ ≤ (C.rad (Bb.z i))⁻¹ * dist ((⇑T)^[n] v) ua := h
        _ ≤ τ⁻¹ * (2 * τ⁻¹ ^ 3 * Real.exp (2 * Real.sqrt δ * n) * r) :=
          mul_le_mul (inv_anti₀ hτ (hBb.center_mem i).2) hAmbient dist_nonneg (inv_nonneg.mpr hτ.le)
        _ = _ := by ring
    have haStable : dist qa.2 p₀.2 ≤ S := by
      rw [← hp₀Read]
      exact hStable _ hzTerm
    exact ⟨q, hqReal, hLabel', (dist_triangle _ _ _).trans_lt ((add_le_add hStable' haStable).trans_lt hTermMargin)⟩
  exact ⟨hClosure, hEqV⟩

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
