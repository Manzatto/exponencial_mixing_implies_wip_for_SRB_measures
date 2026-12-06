import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSRealization
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSComponents
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesMixing

/-! Transfer of model realization to pullback components of good boxes. -/

open Set Filter Topology Metric MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {du ds : ℕ} {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- Every point of a box lies in a controlled coordinate ball around a reference
point of that box belonging to the same Pesin set. -/
theorem box_in_reference_chart (hOpen : GoodBoxesMixing.ChartOpen C)
    {B : BoxFamily M du ds} {τ e D γ l r ξ : ℝ}
    (hB : IsGoodBoxFamily C τ e D γ l r ξ B) (hτ : 0 < τ) (hξ : 0 < ξ)
    (hrξ : r ≤ ξ) (hwidth : 2 * τ⁻¹ ^ 2 * ξ ≤ τ) {i : Fin B.N}
    {w y : M} (hw : w ∈ C.pesinSet τ) (hwi : w ∈ B.box C ξ r i)
    (hyi : y ∈ B.box C ξ r i) :
    y ∈ (C.chart w).target ∧ ‖(C.chart w).symm y‖ < 2 * τ⁻¹ ^ 2 * ξ := by
  have hDist : dist y w < 2 * τ⁻¹ * ξ := by
    obtain ⟨p, hp, rfl⟩ := hwi
    obtain ⟨q, hq, rfl⟩ := hyi
    have hp' := GoodBoxesMixing.dist_lt_of_mem_boxSet hξ hrξ (show p ∈ boxSet (B.c i) ξ r from hp)
    have hq' := GoodBoxesMixing.dist_lt_of_mem_boxSet hξ hrξ (show q ∈ boxSet (B.c i) ξ r from hq)
    have hqp : dist q p < 2 * ξ := by
      calc
        dist q p ≤ dist q (B.c i) + dist p (B.c i) := dist_triangle_right _ _ _
        _ < 2 * ξ := by linarith
    have hi := hB.center_mem i
    calc
      _ ≤ (C.rad (B.z i))⁻¹ * dist q p :=
        C.dist_chart_le _ hi.1 _ (hB.hat_subset i hq) _ (hB.hat_subset i hp)
      _ ≤ τ⁻¹ * dist q p :=
        mul_le_mul_of_nonneg_right ((inv_le_inv₀ (C.rad_pos _ hi.1) hτ).mpr hi.2) dist_nonneg
      _ < τ⁻¹ * (2 * ξ) := mul_lt_mul_of_pos_left hqp (inv_pos.mpr hτ)
      _ = _ := by ring
  let ρ := 2 * τ⁻¹ ^ 2 * ξ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hRad : ball (0 : Coord du ds) ρ ⊆ ball 0 (C.rad w) :=
    ball_subset_ball (hwidth.trans hw.2)
  have hCover := hOpen w hw.1 0 ρ hρ hRad
  rw [C.chart_zero _ hw.1] at hCover
  obtain ⟨p, hp, rfl⟩ := hCover (show y ∈ ball w (C.rad w * ρ) from hDist.trans_le (by
    calc
      _ = τ * ρ := by dsimp [ρ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hw.2 hρ.le))
  have hpSrc := C.ball_subset_source _ hw.1 (hRad hp)
  exact ⟨(C.chart w).map_source hpSrc,
    by rw [(C.chart w).left_inv hpSrc]; exact mem_ball_zero_iff.mp hp⟩

/-- Every point of the box is close to its defining chart centre, which
can lie outside the box itself. -/
theorem dist_reference_box_center_lt {B : BoxFamily M du ds} {τ e D γ l r ξ : ℝ}
    (hB : IsGoodBoxFamily C τ e D γ l r ξ B) (hτ : 0 < τ)
    (hrξ : r ≤ ξ) {i : Fin B.N} {w : M} (hw : w ∈ B.box C ξ r i) :
    dist w (B.z i) < τ⁻¹ * (1 + 2 * τ⁻¹ ^ 2) * ξ := by
  obtain ⟨p, hp, rfl⟩ := hw
  have hξ : 0 < ξ := pos_of_mul_pos_right
    ((norm_nonneg _).trans_lt (hB.norm_c_lt i)) (by positivity)
  have hpc : ‖p - B.c i‖ < ξ := by
    rw [← dist_eq_norm]
    exact GoodBoxesMixing.dist_lt_of_mem_boxSet hξ hrξ (show p ∈ boxSet (B.c i) ξ r from hp)
  have hpn : ‖p‖ < (1 + 2 * τ⁻¹ ^ 2) * ξ := by
    have hp' := norm_sub_le_norm_sub_add_norm_sub p (B.c i) 0
    rw [sub_zero, sub_zero] at hp'
    nlinarith only [hp', hpc, hB.norm_c_lt i]
  have hi := hB.center_mem i
  calc
    _ = dist (C.chart (B.z i) p) (C.chart (B.z i) 0) := by rw [C.chart_zero _ hi.1]
    _ ≤ (C.rad (B.z i))⁻¹ * ‖p‖ := by
      rw [← dist_zero_right]
      exact C.dist_chart_le _ hi.1 _ (hB.hat_subset i hp) _ (mem_ball_self (C.rad_pos _ hi.1))
    _ ≤ τ⁻¹ * ‖p‖ := mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ (C.rad_pos _ hi.1) hτ).mpr hi.2) (norm_nonneg _)
    _ < _ := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_left hpn (inv_pos.mpr hτ)

/-- The model realizes every point of a pullback component containing a Pesin
reference point at both ends of the orbit segment. -/
theorem chart_endpoint_eq_of_box_component (hOpen : GoodBoxesMixing.ChartOpen C)
    {B Bb : BoxFamily M du ds} {τ e D γ l r ξ lb rb ξb : ℝ}
    (hB : IsGoodBoxFamily C τ e D γ l r ξ B)
    (hBb : IsGoodBoxFamily C τ e D γ lb rb ξb Bb) (hτ : 0 < τ)
    (hξ : 0 < ξ) (hξb : 0 < ξb) (hr : r ≤ ξ) (hrb : rb ≤ ξb)
    (hWidth : 2 * τ⁻¹ ^ 2 * ξ ≤ τ) (hWidthb : 2 * τ⁻¹ ^ 2 * ξb < τ)
    (j : Fin B.N) (i : Fin Bb.N) (n : ℕ) {w : M}
    (hw : w ∈ C.pesinSet τ) (hwn : (⇑T)^[n] w ∈ C.pesinSet τ)
    (hwj : w ∈ B.box C ξ r j) (hwni : (⇑T)^[n] w ∈ Bb.box C ξb rb i)
    (hModel : ∀ p : Coord du ds, ‖p.2‖ < 2 * τ⁻¹ ^ 2 * ξ →
      ‖C.fwd w n p‖ ≤ 2 * τ⁻¹ ^ 2 * ξb →
      C.chart ((⇑T)^[n] w) (C.fwd w n p) = (⇑T)^[n] (C.chart w p)) :
    ∀ y ∈ connectedComponentIn (B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i) w,
      C.fwd w n ((C.chart w).symm y) = (C.chart ((⇑T)^[n] w)).symm ((⇑T)^[n] y) := by
  let U := B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i
  have hwU : w ∈ U := ⟨hwj, hwni⟩
  refine chart_endpoint_eq_of_connectedComponent C hw.1 hwU n (by positivity)
    (fun y hy => (box_in_reference_chart C hOpen hB hτ hξ hr hWidth hw hwj hy.1).1)
    (fun y hy => (le_max_right _ _).trans_lt
      (box_in_reference_chart C hOpen hB hτ hξ hr hWidth hw hwj hy.1).2)
    (fun y hy => (box_in_reference_chart C hOpen hBb hτ hξb hrb hWidthb.le hwn hwni hy.2).2)
    ((closedBall_subset_ball (hWidthb.trans_le hwn.2)).trans (C.ball_subset_source _ hwn.1))
    hModel

open BoxFamily in
/-- A connected pullback component with a Pesin reference point has controlled
coordinates at both ends. Its terminal coordinates agree exactly with the model
orbit. -/
theorem modelCoordinates_of_pullback_component (hOpen : GoodBoxesMixing.ChartOpen C)
    {B Bb : BoxFamily M du ds} {τ e D γ l r ξ lb rb ξb : ℝ}
    (hB : IsGoodBoxFamily C τ e D γ l r ξ B)
    (hBb : IsGoodBoxFamily C τ e D γ lb rb ξb Bb)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hξb : 0 < ξb) (hr : r ≤ ξ) (hrb : rb ≤ ξb)
    (hWidth : 2 * τ⁻¹ ^ 2 * ξ ≤ τ) (hWidthb : 2 * τ⁻¹ ^ 2 * ξb < τ)
    (j : Fin B.N) (i : Fin Bb.N) (n : ℕ) (Ij : Finset (Fin Bb.N)) {x w : M}
    (hw : w ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x)
    (hwτ : w ∈ C.pesinSet τ) (hwnτ : (⇑T)^[n] w ∈ C.pesinSet τ)
    (hwni : (⇑T)^[n] w ∈ Bb.box C ξb rb i)
    (hModel : ∀ p : Coord du ds, ‖p.2‖ < 2 * τ⁻¹ ^ 2 * ξ →
      ‖C.fwd w n p‖ ≤ 2 * τ⁻¹ ^ 2 * ξb →
      C.chart ((⇑T)^[n] w) (C.fwd w n p) = (⇑T)^[n] (C.chart w p)) :
    ∀ y ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
      (⇑T)^[n] y ∈ Bb.box C ξb rb i ∧
      y ∈ (C.chart w).target ∧ ‖((C.chart w).symm y).2‖ < 2 * τ⁻¹ ^ 2 * ξ ∧
      (⇑T)^[n] y ∈ (C.chart ((⇑T)^[n] w)).target ∧
      ‖C.fwd w n ((C.chart w).symm y)‖ < 2 * τ⁻¹ ^ 2 * ξb ∧
      C.fwd w n ((C.chart w).symm y) = (C.chart ((⇑T)^[n] w)).symm ((⇑T)^[n] y) := by
  let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
  have hwU : w ∈ U := connectedComponentIn_subset U x hw
  have hCC : connectedComponentIn U x = connectedComponentIn U w := connectedComponentIn_eq hw
  have hTo (y : M) (hy : y ∈ connectedComponentIn U x) :
      (⇑T)^[n] y ∈ Bb.box C ξb rb i :=
    component_mapsTo_box hBb hwU hwni (hCC ▸ hy)
  have hInto : connectedComponentIn U x ⊆
      B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i :=
    fun y hy => ⟨(connectedComponentIn_subset U x hy).1, hTo y hy⟩
  have hSmall := isPreconnected_connectedComponentIn.subset_connectedComponentIn hw hInto
  intro y hy
  have hReal := chart_endpoint_eq_of_box_component C hOpen hB hBb hτ hξ hξb hr hrb hWidth
    hWidthb j i n hwτ hwnτ hwU.1 hwni hModel y (hSmall hy)
  obtain ⟨hTgt, hNorm⟩ := box_in_reference_chart C hOpen hB hτ hξ hr hWidth hwτ hwU.1
    (hInto hy).1
  obtain ⟨hTgtb, hNormb⟩ := box_in_reference_chart C hOpen hBb hτ hξb hrb hWidthb.le
    hwnτ hwni (hTo y hy)
  exact ⟨hTo y hy, hTgt, (le_max_right _ _).trans_lt hNorm, hTgtb, hReal ▸ hNormb, hReal⟩

end RenormalisationCLT.Pesin.Maldonado
