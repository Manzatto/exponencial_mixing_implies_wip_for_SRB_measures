import RenormalisationCLT.Pesin.Charts.PivotAdaptedFrame
import RenormalisationCLT.Pesin.Charts.HolderSeries
import RenormalisationCLT.Pesin.Charts.RefineLinearData

/-! Hölder comparison of adapted frames at points that choose the same pivot. -/

open Set MeasureTheory
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace RenormalisationCLT.PesinCharts

open PesinUnstable.Charts

private abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {T : X ≃ᵐ X} {μ : Measure X}
  {d du ds : ℕ} {A : X → Mat d} {lam ε : ℝ} (D : LyapunovLinearData T μ A lam ε du ds)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 650000 in
/-- Replacing the arbitrary adapted bases by the normalized pivot bases gives
Hölder frame differences on every regular block for pairs using the same pivot. -/
theorem exists_holder_frames_on_same_pivot (hA : ∀ x, (A x).det ≠ 0)
    (hε : 0 < ε) (hd : du + ds = d)
    (pick : X → Fin d → Bool) {a α θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hθα : θ ≤ α)
    (hPivot : ∀ x ∈ D.reg, a ≤ |(splitColumns (D.projection x) (pick x)).det|)
    (hBlocks : ∀ L ≥ (1 : ℝ), ∃ B₁ ≥ (0 : ℝ), ∃ B₂ ≥ (0 : ℝ),
      ∀ x ∈ D.reg, D.K x ≤ L → ∀ y ∈ D.reg, D.K y ≤ L → dist x y ≤ 1 →
      ‖D.projection x - D.projection y‖ ≤ B₁ * dist x y ^ α ∧
        ‖lyapGram A D.projection T lam ε x - lyapGram A D.projection T lam ε y‖ ≤ B₂ * dist x y ^ θ) :
    ∃ D' : LyapunovLinearData T μ A lam ε du ds,
      D'.reg = D.reg ∧ D'.K = D.K ∧ D'.projection = D.projection ∧
      ∀ L ≥ (1 : ℝ), ∃ B ≥ (0 : ℝ), ∀ x y : D'.reg, D'.K x ≤ L → D'.K y ≤ L →
        dist (x : X) y ≤ 1 → pick x = pick y →
        ‖(D'.frame x : (Eu du × Eu ds) →L[ℝ] Eu d) - (D'.frame y : (Eu du × Eu ds) →L[ℝ] Eu d)‖ ≤
          B * dist (x : X) y ^ θ := by
  classical
  have hIn : MapsTo T D.reg D.reg := fun x hx => (D.apply_mem_reg_iff x).mpr hx
  have hOut : MapsTo T.symm D.reg D.reg := fun x hx => (D.apply_mem_reg_iff _).mp
    (by simpa only [MeasurableEquiv.apply_symm_apply] using hx)
  let z (x : X) := (D.projection x, lyapGram A D.projection T lam ε x)
  have hDet (x : D.reg) : (splitColumns (D.projection x) (pick x)).det ≠ 0 :=
    abs_pos.mp (ha.trans_le (hPivot x x.property))
  let e (x : D.reg) := pivotIndex (pick x) (splitPivotVector_card D x hd (hDet x)).1
    (splitPivotVector_card D x hd (hDet x)).2
  have hFrame (x : D.reg) := exists_pivot_adaptedFrame D hA hε hd x (pick x) (hDet x)
  choose Q hQ hQU hQS hQN using hFrame
  let D' := D.withFrame hA Q hQU hQS hQN
  refine ⟨D', rfl, rfl, rfl, ?_⟩
  intro L hL
  let U := Real.sqrt 2 * L
  have hU : 0 ≤ U := by have := zero_le_one.trans hL; positivity
  let W := 2 * U ^ 2 / (1 - Real.exp (-ε))
  have hDenom : 0 < 1 - Real.exp (-ε) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε))
  have hW : 0 ≤ W := by positivity
  let L' := max U W
  have hParam (x : D.reg) (hx : D.K x ≤ L) : z x ∈ pivotParameterSet (pick x) L' a := by
    have hTail (n : ℕ) : ‖lyapGramTerm A D.projection T lam ε x n‖ ≤
        2 * U ^ 2 * Real.exp (-(ε * n)) :=
      norm_lyapGramTerm_le hIn hOut hA D.projection_idem D.projection_comm D.finerLyapEstimates
        x.property (zero_le_one.trans hL) hx n
    have hP : ‖D.projection x‖ ≤ U := by
      have h := norm_projected_orbit_le hIn hOut hA D.projection_idem D.projection_comm
        D.finerLyapEstimates x.property (zero_le_one.trans hL) hx 0
      simpa [U] using h.1
    have hG : ‖(z x).2‖ ≤ W := by
      have h := norm_tsum_sub_sum_range_le hε (by positivity) hTail 0
      simpa only [z, lyapGram, W, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero,
        mul_zero, neg_zero, Real.exp_zero, mul_one] using h
    refine ⟨max_le (hP.trans (le_max_left _ _)) (hG.trans (le_max_right _ _)),
      hPivot x x.property, star_lyapGram _ , ?_⟩
    intro v
    have hsumm := summable_lyapGramTerm hIn hOut hA D.projection_idem D.projection_comm
      D.finerLyapEstimates hε x.property (zero_le_one.trans (D.one_le_K x))
    change ‖v‖ ^ 2 / 2 ≤ ⟪v, matrixCLM (lyapGram A D.projection T lam ε x) v⟫_ℝ
    rw [matrixCLM_apply, inner_lyapGram_eq_lyapNorm_sq hsumm]
    have hn := pow_le_pow_left₀ (norm_nonneg v) ((D.lyapEstimates x x.property).2.1 v) 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hn
    linarith
  have hEach (w : (Fin d → Bool) × Fin d) := exists_pivotFrameVector_lipschitz w.1 w.2 L' ha
  choose B hB hEach using hEach
  let H := ∑ w, B w
  have hH : 0 ≤ H := Finset.sum_nonneg fun w _ => hB w
  have hEach_le (b : Fin d → Bool) (i : Fin d) : B (b, i) ≤ H :=
    Finset.single_le_sum (fun w _ => hB w) (Finset.mem_univ (b, i))
  obtain ⟨B₁, hB₁, B₂, hB₂, hBlock⟩ := hBlocks L hL
  let B₀ := max B₁ B₂
  have hB₀ : 0 ≤ B₀ := hB₁.trans (le_max_left _ _)
  refine ⟨d * (H * B₀), by positivity, ?_⟩
  intro x y hx hy hxy hpick
  have hxP := hParam x hx
  have hyP : z y ∈ pivotParameterSet (pick x) L' a := hpick ▸ hParam y hy
  have hExp : dist (x : X) y ^ α ≤ dist (x : X) y ^ θ := by
    rcases (dist_nonneg (x := (x : X)) (y := (y : X))).eq_or_lt with heq | h
    · rw [← heq, Real.zero_rpow (hθ.trans_le hθα).ne', Real.zero_rpow hθ.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge h hxy hθα
  have hPair : ‖z x - z y‖ ≤ B₀ * dist (x : X) y ^ θ := by
    obtain ⟨hP, hG⟩ := hBlock x x.property hx y y.property hy hxy
    refine max_le ?_ (hG.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg dist_nonneg _)))
    exact (hP.trans (mul_le_mul_of_nonneg_left hExp hB₁)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
  have hF (i : Fin d) : ‖pivotFrameVector (pick x) i (z x) - pivotFrameVector (pick x) i (z y)‖ ≤
      (H * B₀) * dist (x : X) y ^ θ := by
    have h := hEach (pick x, i) _ hxP _ hyP
    rw [Real.rpow_one] at h
    exact (h.trans (mul_le_mul (hEach_le _ _) hPair (norm_nonneg _) hH)).trans_eq (by ring)
  have he : e y = e x := by
    dsimp [e]
    congr 1
    exact hpick.symm
  change ‖(Q x : (Eu du × Eu ds) →L[ℝ] Eu d) - (Q y : (Eu du × Eu ds) →L[ℝ] Eu d)‖ ≤ _
  rw [hQ x, hQ y]
  change ‖pivotCombination (pick x) (e x) (z x) - pivotCombination (pick y) (e y) (z y)‖ ≤ _
  rw [show pivotCombination (pick y) (e y) (z y) = pivotCombination (pick x) (e x) (z y) by
    rw [he]
    exact congrArg (fun p => pivotCombination p (e x) (z y)) hpick.symm]
  exact (norm_pivotCombination_sub_le (pick x) (e x) _ _ (by positivity) hF).trans_eq (by ring)

end RenormalisationCLT.PesinCharts
