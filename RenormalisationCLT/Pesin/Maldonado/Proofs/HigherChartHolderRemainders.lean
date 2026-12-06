import RenormalisationCLT.Pesin.Maldonado.Proofs.HigherChartRemainders
import RenormalisationCLT.Pesin.Charts.AtlasHigherHolder

/-! The fractional derivative bound in the original, uncut remainders. -/

open Bundle Set Filter Function Metric Manifold MeasureTheory
open scoped ContDiff Manifold Topology NNReal

namespace RenormalisationCLT.Pesin.Maldonado

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The last derivative of a genuine remainder has a Hölder bound
proportional to the inverse Lyapunov chart radius. -/
theorem exists_holderOn_higher_chart_remainder {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hT : Pesin.IsContMDiffHolder I I k α T) (hα : α ∈ Ioc (0 : ℝ) 1) (hδ : 0 ≤ δ)
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds)
    (hC : HasCollaredAffineCharts (I := I) C) :
    ∃ a ∈ Ioo (0 : ℝ) (1 / 2), ∃ H ≥ (0 : ℝ), ∀ x ∈ C.reg,
      HolderOn (iteratedFDeriv ℝ k (fun v => C.fext x v - C.lin x v))
        (closedBall (0 : Coord du ds) (2 * (a * C.rad x))) (H * (C.rad x)⁻¹) α := by
  classical
  obtain ⟨A, frame, b, hb, a, ha, hRead⟩ := exists_small_affine_chartRep hC hδ
  have hAtlas (ij : Fin A.N × Fin A.N) :=
    A.exists_holderOn_iteratedFDeriv_chartRep hT hα ij.1 ij.2
  choose B hB hAtlas using hAtlas
  let B₀ := ∑ ij, B ij
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun ij _ => hB ij
  let W := max 1 b
  let H := b * Real.exp δ * W ^ k * B₀ * W ^ α
  have hW : 0 ≤ W := zero_le_one.trans (le_max_left _ _)
  refine ⟨a, ha, H, by positivity, fun x hx p hp q hq => ?_⟩
  let X : C.reg := ⟨x, hx⟩
  let y := T.toHomeomorph x
  let Y : C.reg := ⟨y, (C.apply_mem_reg_iff x).mpr hx⟩
  let i := A.pick x
  let j := A.pick y
  let L := frame X
  let L' := frame Y
  let φ := extChartAt I (A.centre i)
  let g := affineRep (I := I) T (A.centre i) (A.centre j) x L L'
  obtain ⟨hL, hInv, hRead⟩ := hRead x hx
  have hR (v : Coord du ds) (hv : v ∈ closedBall (0 : Coord du ds) (2 * (a * C.rad x))) :
      v ∈ ball (0 : Coord du ds) (4 * a * C.rad x) := by
    apply mem_ball_zero_iff.mpr
    exact (mem_closedBall_zero_iff.mp hv).trans_lt (by nlinarith [mul_pos ha.1 (C.rad_pos _ hx)])
  have hRep (v : Coord du ds) (hv : v ∈ ball (0 : Coord du ds) (4 * a * C.rad x)) :
      ContDiffAt ℝ k (chartRep I T (A.centre i) (A.centre j)) (L v + φ x) :=
    ((contMDiff_iff.mp hT.1).2 (A.centre i) (A.centre j)).contDiffAt
      ((isOpen_chartDom hT.1.continuous (A.centre i) (A.centre j)).mem_nhds (hRead v hv).1)
  have hDeriv (v : Coord du ds) (hv : v ∈ ball (0 : Coord du ds) (4 * a * C.rad x)) :
      iteratedFDeriv ℝ k (fun p => C.fext x p - C.lin x p) v = iteratedFDeriv ℝ k g v := by
    have hNear : (fun p => C.fext x p - C.lin x p) =ᶠ[𝓝 v]
        (fun p => g p - C.lin x p) :=
      Filter.EventuallyEq.fun_sub
        (mem_of_superset (isOpen_ball.mem_nhds hv) (fun p hp => (hRead p hp).2.1))
        Filter.EventuallyEq.rfl
    have hInput : ContDiffAt ℝ k (fun p : Coord du ds => L p + φ x) v :=
      (L.contDiff.add contDiff_const).contDiffAt
    have hAdapt : ContDiffAt ℝ k g v :=
      (L'.symm.contDiff.contDiffAt).comp v (((hRep v hv).comp v hInput).sub contDiffAt_const)
    have hLinZero : iteratedFDeriv ℝ k (C.lin x) v = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hm : m ≠ 0 := by omega
      have hConst : fderiv ℝ (⇑(C.lin x)) = fun _ : Coord du ds => C.lin x :=
        funext fun z => ((C.lin x).hasFDerivAt (x := z)).fderiv
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hConst,
        iteratedFDeriv_const_of_ne hm, Pi.zero_apply]
      exact (continuousMultilinearCurryRightEquiv' ℝ m (Coord du ds) (Coord du ds)).symm.map_zero
    rw [(hNear.iteratedFDeriv ℝ k).self_of_nhds]
    change iteratedFDeriv ℝ k (g - ⇑(C.lin x)) v = _
    rw [iteratedFDeriv_sub_apply (f := g) (g := ⇑(C.lin x)) hAdapt
      (C.lin x).contDiff.contDiffAt, hLinZero, sub_zero]
  have hPoint (v : Coord du ds) (hv : v ∈ ball (0 : Coord du ds) (4 * a * C.rad x)) :
      L v + φ x ∈ φ '' (closedBall (A.centre i) (A.outer i) ∩ T ⁻¹'
        closedBall (A.centre j) (A.outer j)) :=
    ⟨C.chart x v, ⟨(hRead v hv).2.2.2.1, (hRead v hv).2.2.2.2⟩, (hRead v hv).2.2.1⟩
  have hOrd := hAtlas (i, j) _ (hPoint p (hR p hp)) _ (hPoint q (hR q hq))
  have hBsum : B (i, j) ≤ B₀ :=
    Finset.single_le_sum (fun z _ => hB z) (Finset.mem_univ (i, j))
  have hOrd' := hOrd.trans (mul_le_mul_of_nonneg_right hBsum
    (Real.rpow_nonneg (norm_nonneg _) _))
  rw [hDeriv p (hR p hp), hDeriv q (hR q hq)]
  refine (norm_iteratedFDeriv_affineRep_sub_le (Lx := L) (Ly := L')
    (by omega) hα.1.le hB₀ (hRep p (hR p hp)) (hRep q (hR q hq)) hOrd').trans ?_
  have hW' : ‖(L : Coord du ds →L[ℝ] E)‖ ≤ W := hL.trans (le_max_right _ _)
  have hBound :
      ‖(L'.symm : E →L[ℝ] Coord du ds)‖ * ‖(L : Coord du ds →L[ℝ] E)‖ ^ k * B₀ *
        ‖(L : Coord du ds →L[ℝ] E)‖ ^ α ≤ H * (C.rad x)⁻¹ := by
    calc
      _ ≤ (b * Real.exp δ * (C.rad x)⁻¹) * W ^ k * B₀ * W ^ α := by
        have hB₁ : 0 ≤ b * Real.exp δ * (C.rad x)⁻¹ :=
          mul_nonneg (mul_nonneg hb.le (Real.exp_pos _).le) (inv_nonneg.mpr (C.rad_pos _ hx).le)
        have hPk := pow_le_pow_left₀ (norm_nonneg _) hW' k
        have hPα := Real.rpow_le_rpow (norm_nonneg _) hW' hα.1.le
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul hInv hPk (pow_nonneg (norm_nonneg _) _) hB₁) hB₀) hPα
          (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg (mul_nonneg hB₁ (pow_nonneg hW _)) hB₀)
      _ = _ := by dsimp [H]; ring
  exact mul_le_mul_of_nonneg_right hBound (Real.rpow_nonneg (norm_nonneg _) _)

end RenormalisationCLT.Pesin.Maldonado
