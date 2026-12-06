import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartConstruction
import RenormalisationCLT.Pesin.Charts.AtlasHigherDerivatives

/-! Higher derivatives of the local remainders in the genuine Lyapunov charts. -/

open Bundle Set Filter Function Metric Manifold MeasureTheory
open scoped ContDiff Manifold Topology NNReal

namespace RenormalisationCLT.Pesin.Maldonado

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

/-- In a sufficiently small fixed fraction of each chart, the original
extension is exactly the collared ordinary representative in the affine frame. -/
theorem exists_small_affine_chartRep {C : LyapunovCharts T.toHomeomorph μ lam δ du ds}
    (hC : HasCollaredAffineCharts (I := I) C) (hδ : 0 ≤ δ) :
    ∃ (A : CollaredTangentAtlas I μ) (frame : C.reg → Coord du ds ≃L[ℝ] E),
      ∃ b > (0 : ℝ), ∃ a ∈ Ioo (0 : ℝ) (1 / 2),
      ∀ x : M, ∀ hx : x ∈ C.reg,
        let X : C.reg := ⟨x, hx⟩
        let y := T.toHomeomorph x
        let Y : C.reg := ⟨y, (C.apply_mem_reg_iff x).mpr hx⟩
        let i := A.pick x
        let j := A.pick y
        let φ := extChartAt I (A.centre i)
        let L := frame X
        let L' := frame Y
        let g := affineRep (I := I) T (A.centre i) (A.centre j) x L L'
        ‖(L : Coord du ds →L[ℝ] E)‖ ≤ b ∧
        ‖(L'.symm : E →L[ℝ] Coord du ds)‖ ≤ b * Real.exp δ * (C.rad x)⁻¹ ∧
        ∀ p ∈ ball (0 : Coord du ds) (4 * a * C.rad x),
          L p + φ x ∈ chartDom I T (A.centre i) (A.centre j) ∧
          C.fext x p = g p ∧ φ (C.chart x p) = L p + φ x ∧
          C.chart x p ∈ closedBall (A.centre i) (A.outer i) ∧
          T (C.chart x p) ∈ closedBall (A.centre j) (A.outer j) := by
  classical
  obtain ⟨A, frame, b, hb, _, _, hFrame⟩ := hC
  let a := Real.exp (-δ) / (8 * (C.K + δ + 1))
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (Real.exp_pos _) (by linarith [C.one_le_K])
  have ha₁ : 4 * a < 1 := by
    dsimp [a]
    rw [← mul_div_assoc, div_lt_one (by linarith [C.one_le_K])]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ), C.one_le_K]
  have ha₂ : (C.K + δ) * (4 * a) ≤ Real.exp (-δ) := by
    dsimp [a]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by linarith [C.one_le_K])]
    nlinarith only [mul_nonneg (show 0 ≤ C.K + δ by linarith [C.one_le_K])
      (Real.exp_pos (-δ)).le, Real.exp_pos (-δ)]
  refine ⟨A, frame, b, hb, a, ⟨ha, by linarith⟩, fun x hx => ?_⟩
  let y := T.toHomeomorph x
  have hy : y ∈ C.reg := (C.apply_mem_reg_iff x).mpr hx
  let X : C.reg := ⟨x, hx⟩
  let Y : C.reg := ⟨y, hy⟩
  let i := A.pick x
  let j := A.pick y
  let φ := extChartAt I (A.centre i)
  let ψ := extChartAt I (A.centre j)
  let L := frame X
  let L' := frame Y
  let g := affineRep (I := I) T (A.centre i) (A.centre j) x L L'
  have hChartX : C.chart x = affineChart I (A.centre i) x L := (hFrame X).1
  have hChartY : C.chart y = affineChart I (A.centre j) y L' := (hFrame Y).1
  have hLip (v : Coord du ds) : ‖C.fext x v‖ ≤ (C.K + δ) * ‖v‖ := by
    have hPert := (C.lipschitz_pert x hx).dist_le_mul v 0
    simp only [C.fext_zero, map_zero, sub_zero, dist_zero_right,
      Real.coe_toNNReal _ hδ] at hPert
    calc
      ‖C.fext x v‖ = ‖C.lin x v + (C.fext x v - C.lin x v)‖ := by
        rw [add_sub_cancel]
      _ ≤ ‖C.lin x v‖ + ‖C.fext x v - C.lin x v‖ := norm_add_le _ _
      _ ≤ C.K * ‖v‖ + δ * ‖v‖ :=
        add_le_add ((C.lin x).le_of_opNorm_le (C.norm_lin_le x hx) v) hPert
      _ = _ := by ring
  have hValid (v : Coord du ds) (hv : v ∈ ball 0 (4 * a * C.rad x)) :
      v ∈ ball 0 (C.rad x) ∧ C.fext x v ∈ ball 0 (C.rad y) := by
    have hv₁ := mem_ball_zero_iff.mp hv
    have hKr : 0 < C.K + δ := by linarith [C.one_le_K]
    refine ⟨mem_ball_zero_iff.mpr (hv₁.trans_le
      (mul_le_of_le_one_left (C.rad_pos _ hx).le ha₁.le)), mem_ball_zero_iff.mpr ?_⟩
    calc
      ‖C.fext x v‖ ≤ (C.K + δ) * ‖v‖ := hLip v
      _ < (C.K + δ) * (4 * a * C.rad x) := mul_lt_mul_of_pos_left hv₁ hKr
      _ ≤ Real.exp (-δ) * C.rad x := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ha₂ (C.rad_pos _ hx).le
      _ ≤ C.rad y := C.le_rad_apply _ hx
  have hRead (v : Coord du ds) (hv : v ∈ ball 0 (4 * a * C.rad x)) :
      L v + φ x ∈ chartDom I T (A.centre i) (A.centre j) ∧
      C.fext x v = g v ∧ φ (C.chart x v) = L v + φ x := by
    obtain ⟨hv₁, hv₂⟩ := hValid v hv
    have hs := C.ball_subset_source x hx hv₁
    have ht := C.ball_subset_source y hy hv₂
    have hSrc : L v + φ x ∈ φ.target :=
      (mem_affineChart_source I).mp (hChartX ▸ hs)
    have hTarg : L' (C.fext x v) + ψ y ∈ ψ.target :=
      (mem_affineChart_source I).mp (hChartY ▸ ht)
    have hX : C.chart x v = φ.symm (L v + φ x) := by rw [hChartX]; rfl
    have hY : C.chart y (C.fext x v) = ψ.symm (L' (C.fext x v) + ψ y) := by rw [hChartY]; rfl
    have hFor : C.chart y (C.fext x v) = T (C.chart x v) := (C.chart_fext x hx v hv₁).2
    have hDom : L v + φ x ∈ chartDom I T (A.centre i) (A.centre j) := by
      refine ⟨hSrc, ?_⟩
      change T (φ.symm (L v + φ x)) ∈ ψ.source
      rw [← hX, ← hFor, hY]
      exact ψ.map_target hTarg
    obtain ⟨_, hgSrc, hgFor⟩ := affineRep_in_chart (I := I) (Lx := L) (Ly := L') hDom
    refine ⟨hDom, (C.chart y).injOn ht (hChartY.symm ▸ hgSrc) ?_, ?_⟩
    · rw [hFor, hChartY, hChartX]
      exact hgFor.symm
    · rw [hX, φ.right_inv hSrc]
  refine ⟨(hFrame X).2.1, ?_, fun p hp => ?_⟩
  · refine (hFrame Y).2.2.1.trans ?_
    have hrad := inv_anti₀ (mul_pos (Real.exp_pos (-δ)) (C.rad_pos _ hx)) (C.le_rad_apply x hx)
    rw [mul_inv, ← Real.exp_neg, neg_neg] at hrad
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hrad hb.le
  · obtain ⟨hp₁, hp₂⟩ := hValid p hp
    have hxCollar := (hFrame X).2.2.2.2 hp₁
    have hyCollar := (hFrame Y).2.2.2.2 hp₂
    have hFwd : C.chart y (C.fext x p) = T (C.chart x p) := (C.chart_fext x hx p hp₁).2
    rw [hFwd] at hyCollar
    exact ⟨(hRead p hp).1, (hRead p hp).2.1, (hRead p hp).2.2, hxCollar, hyCollar⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- On a fixed fraction of each Lyapunov chart the actual extension is an
affine conjugate of an ordinary representative. Its nonlinear remainder is
`C^k` there, with higher derivatives controlled by one inverse chart radius. -/
theorem exists_higher_derivative_chart_remainder_bound {k : ℕ}
    (hT : ContMDiff I I k T) (hδ : 0 ≤ δ)
    (C : LyapunovCharts T.toHomeomorph μ lam δ du ds)
    (hC : HasCollaredAffineCharts (I := I) C) :
    ∃ a ∈ Ioo (0 : ℝ) (1 / 2), ∃ H ≥ (0 : ℝ), ∀ x ∈ C.reg,
      ∀ p ∈ closedBall (0 : Coord du ds) (2 * (a * C.rad x)),
        ContDiffAt ℝ k (fun v => C.fext x v - C.lin x v) p ∧
          ∀ j : ℕ, 2 ≤ j → j ≤ k →
            ‖iteratedFDeriv ℝ j (fun v => C.fext x v - C.lin x v) p‖ ≤ H * (C.rad x)⁻¹ := by
  classical
  obtain ⟨A, frame, b, hb, _, _, hFrame⟩ := hC
  obtain ⟨B, hB, hAtlas⟩ := A.exists_iteratedFDeriv_chartRep_bound hT
  let a := Real.exp (-δ) / (8 * (C.K + δ + 1))
  let H := b * Real.exp δ * max 1 b ^ k * B
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos (Real.exp_pos _) (by linarith [C.one_le_K])
  have ha₁ : 4 * a < 1 := by
    dsimp [a]
    rw [← mul_div_assoc, div_lt_one (by linarith [C.one_le_K])]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hδ), C.one_le_K]
  have ha₂ : (C.K + δ) * (4 * a) ≤ Real.exp (-δ) := by
    dsimp [a]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by linarith [C.one_le_K])]
    nlinarith only [mul_nonneg (show 0 ≤ C.K + δ by linarith [C.one_le_K])
      (Real.exp_pos (-δ)).le, Real.exp_pos (-δ)]
  refine ⟨a, ⟨ha, by linarith⟩, H, by positivity, fun x hx p hp => ?_⟩
  let y := T.toHomeomorph x
  have hy : y ∈ C.reg := (C.apply_mem_reg_iff x).mpr hx
  let X : C.reg := ⟨x, hx⟩
  let Y : C.reg := ⟨y, hy⟩
  let i := A.pick x
  let j := A.pick y
  let φ := extChartAt I (A.centre i)
  let ψ := extChartAt I (A.centre j)
  let L := frame X
  let L' := frame Y
  let g := affineRep (I := I) T (A.centre i) (A.centre j) x L L'
  have hChartX : C.chart x = affineChart I (A.centre i) x L := (hFrame X).1
  have hChartY : C.chart y = affineChart I (A.centre j) y L' := (hFrame Y).1
  have hLip (v : Coord du ds) : ‖C.fext x v‖ ≤ (C.K + δ) * ‖v‖ := by
    have hPert := (C.lipschitz_pert x hx).dist_le_mul v 0
    simp only [C.fext_zero, map_zero, sub_zero, dist_zero_right,
      Real.coe_toNNReal _ hδ] at hPert
    calc
      ‖C.fext x v‖ = ‖C.lin x v + (C.fext x v - C.lin x v)‖ := by
        rw [add_sub_cancel]
      _ ≤ ‖C.lin x v‖ + ‖C.fext x v - C.lin x v‖ := norm_add_le _ _
      _ ≤ C.K * ‖v‖ + δ * ‖v‖ :=
        add_le_add ((C.lin x).le_of_opNorm_le (C.norm_lin_le x hx) v) hPert
      _ = _ := by ring
  have hValid (v : Coord du ds) (hv : v ∈ ball 0 (4 * a * C.rad x)) :
      v ∈ ball 0 (C.rad x) ∧ C.fext x v ∈ ball 0 (C.rad y) := by
    have hv₁ := mem_ball_zero_iff.mp hv
    have hKr : 0 < C.K + δ := by linarith [C.one_le_K]
    refine ⟨mem_ball_zero_iff.mpr (hv₁.trans_le
      (mul_le_of_le_one_left (C.rad_pos _ hx).le ha₁.le)), mem_ball_zero_iff.mpr ?_⟩
    calc
      ‖C.fext x v‖ ≤ (C.K + δ) * ‖v‖ := hLip v
      _ < (C.K + δ) * (4 * a * C.rad x) := mul_lt_mul_of_pos_left hv₁ hKr
      _ ≤ Real.exp (-δ) * C.rad x := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ha₂ (C.rad_pos _ hx).le
      _ ≤ C.rad y := C.le_rad_apply _ hx
  have hRead (v : Coord du ds) (hv : v ∈ ball 0 (4 * a * C.rad x)) :
      L v + φ x ∈ chartDom I T (A.centre i) (A.centre j) ∧
      C.fext x v = g v ∧ φ (C.chart x v) = L v + φ x := by
    obtain ⟨hv₁, hv₂⟩ := hValid v hv
    have hs := C.ball_subset_source x hx hv₁
    have ht := C.ball_subset_source y hy hv₂
    have hSrc : L v + φ x ∈ φ.target :=
      (mem_affineChart_source I).mp (hChartX ▸ hs)
    have hTarg : L' (C.fext x v) + ψ y ∈ ψ.target :=
      (mem_affineChart_source I).mp (hChartY ▸ ht)
    have hX : C.chart x v = φ.symm (L v + φ x) := by rw [hChartX]; rfl
    have hY : C.chart y (C.fext x v) = ψ.symm (L' (C.fext x v) + ψ y) := by rw [hChartY]; rfl
    have hFor : C.chart y (C.fext x v) = T (C.chart x v) := (C.chart_fext x hx v hv₁).2
    have hDom : L v + φ x ∈ chartDom I T (A.centre i) (A.centre j) := by
      refine ⟨hSrc, ?_⟩
      change T (φ.symm (L v + φ x)) ∈ ψ.source
      rw [← hX, ← hFor, hY]
      exact ψ.map_target hTarg
    obtain ⟨_, hgSrc, hgFor⟩ := affineRep_in_chart (I := I) (Lx := L) (Ly := L') hDom
    refine ⟨hDom, (C.chart y).injOn ht (hChartY.symm ▸ hgSrc) ?_, ?_⟩
    · rw [hFor, hChartY, hChartX]
      exact hgFor.symm
    · rw [hX, φ.right_inv hSrc]
  have hp' : p ∈ ball (0 : Coord du ds) (4 * a * C.rad x) := by
    apply mem_ball_zero_iff.mpr
    exact (mem_closedBall_zero_iff.mp hp).trans_lt (by nlinarith [mul_pos ha (C.rad_pos _ hx)])
  have hNear : (fun v => C.fext x v - C.lin x v) =ᶠ[𝓝 p] (fun v => g v - C.lin x v) :=
    Filter.EventuallyEq.fun_sub
      (mem_of_superset (isOpen_ball.mem_nhds hp') (fun v hv => (hRead v hv).2.1))
      (Filter.EventuallyEq.rfl)
  have hPair := (hRead p hp').1
  have hRep : ContDiffAt ℝ k (chartRep I T (A.centre i) (A.centre j)) (L p + φ x) :=
    ((contMDiff_iff.mp hT).2 (A.centre i) (A.centre j)).contDiffAt
      ((isOpen_chartDom hT.continuous (A.centre i) (A.centre j)).mem_nhds hPair)
  have hInput : ContDiffAt ℝ k (fun v : Coord du ds => L v + φ x) p :=
    (L.contDiff.add contDiff_const).contDiffAt
  have hAdapt : ContDiffAt ℝ k g p :=
    (L'.symm.contDiff.contDiffAt).comp p ((hRep.comp p hInput).sub contDiffAt_const)
  have hRem : ContDiffAt ℝ k (fun v => g v - C.lin x v) p := hAdapt.sub (C.lin x).contDiff.contDiffAt
  refine ⟨hRem.congr_of_eventuallyEq hNear, fun m hm hmk => ?_⟩
  have hm' : (m : ℕ∞ω) ≤ k := by exact_mod_cast hmk
  have hLinZero : iteratedFDeriv ℝ m (C.lin x) p = 0 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hq : q ≠ 0 := by omega
    have hConst : fderiv ℝ (⇑(C.lin x)) = fun _ : Coord du ds => C.lin x :=
      funext fun z => ((C.lin x).hasFDerivAt (x := z)).fderiv
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hConst,
      iteratedFDeriv_const_of_ne hq, Pi.zero_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ q (Coord du ds) (Coord du ds)).symm.map_zero
  rw [(hNear.iteratedFDeriv ℝ m).self_of_nhds]
  change ‖iteratedFDeriv ℝ m (g - ⇑(C.lin x)) p‖ ≤ _
  rw [iteratedFDeriv_sub_apply (f := g) (g := ⇑(C.lin x)) (hAdapt.of_le hm')
    (C.lin x).contDiff.contDiffAt, hLinZero, sub_zero]
  obtain ⟨hp₁, hp₂⟩ := hValid p hp'
  have hxCollar := (hFrame X).2.2.2.2 hp₁
  have hyCollar := (hFrame Y).2.2.2.2 hp₂
  have hFwd : C.chart y (C.fext x p) = T (C.chart x p) := (C.chart_fext x hx p hp₁).2
  rw [hFwd] at hyCollar
  have hBrep := hAtlas i j m hmk (C.chart x p) hxCollar hyCollar
  rw [(hRead p hp').2.2] at hBrep
  have hInv : ‖(L'.symm : E →L[ℝ] Coord du ds)‖ ≤ b * Real.exp δ * (C.rad x)⁻¹ := by
    refine (hFrame Y).2.2.1.trans ?_
    have hrad := inv_anti₀ (mul_pos (Real.exp_pos (-δ)) (C.rad_pos _ hx)) (C.le_rad_apply x hx)
    rw [mul_inv, ← Real.exp_neg, neg_neg] at hrad
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hrad hb.le
  have hPow : ‖(L : Coord du ds →L[ℝ] E)‖ ^ m ≤ max 1 b ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) ((hFrame X).2.1.trans (le_max_right _ _)) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hmk)
  calc
    _ ≤ ‖(L'.symm : E →L[ℝ] Coord du ds)‖ * ‖(L : Coord du ds →L[ℝ] E)‖ ^ m *
        ‖iteratedFDeriv ℝ m (chartRep I T (A.centre i) (A.centre j)) (L p + φ x)‖ :=
      norm_iteratedFDeriv_affineRep_le (by omega) (hRep.of_le hm')
    _ ≤ (b * Real.exp δ * (C.rad x)⁻¹) * max 1 b ^ k * B := by
      have hPos : 0 ≤ b * Real.exp δ * (C.rad x)⁻¹ :=
        mul_nonneg (mul_nonneg hb.le (Real.exp_pos _).le) (inv_nonneg.mpr (C.rad_pos _ hx).le)
      exact mul_le_mul (mul_le_mul hInv hPow (pow_nonneg (norm_nonneg _) _) hPos)
        hBrep (norm_nonneg _) (mul_nonneg hPos (pow_nonneg (le_max_left _ _ |>.trans' zero_le_one) _))
    _ = _ := by dsimp [H]; ring

end RenormalisationCLT.Pesin.Maldonado
