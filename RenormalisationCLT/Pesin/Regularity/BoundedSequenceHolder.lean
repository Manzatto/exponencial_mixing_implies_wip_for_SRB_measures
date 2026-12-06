import RenormalisationCLT.Pesin.Regularity.BoundedSequenceRegularity
import RenormalisationCLT.Pesin.Regularity.HigherHolder

/-! Uniform Hölder bounds on the derivatives of coordinate maps pass
to the operator on bounded sequences. -/

open Set Filter Metric Function BoundedContinuousFunction
open scoped BoundedContinuousFunction ContDiff Topology

namespace RenormalisationCLT.PesinCore

open PesinUnstable.Charts

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The last derivative of a smooth coordinatewise operator keeps the uniform
Hölder exponent of the coordinate derivatives on bounded balls. -/
theorem locHolder_iteratedFDeriv_coordinatewise {k : ℕ} {α : ℝ}
    (hα : 0 ≤ α) {f : ℕ → X → Y} (hf : ∀ i, ContDiff ℝ k (f i))
    {G : (ℕ →ᵇ X) → (ℕ →ᵇ Y)} (hG : ContDiff ℝ k G)
    (hCoord : ∀ z i, G z i = f i (z i))
    (h : ∀ R > 0, ∃ H ≥ (0 : ℝ), ∀ i, ∀ x y : X, ‖x‖ < R → ‖y‖ < R →
      ‖iteratedFDeriv ℝ k (f i) x - iteratedFDeriv ℝ k (f i) y‖ ≤ H * ‖x - y‖ ^ α)
    (z : ℕ →ᵇ X) :
    LocHolderAt (iteratedFDeriv ℝ k G) α z := by
  have hEq (w : ℕ →ᵇ X) (i : ℕ) (v : Fin k → (ℕ →ᵇ X)) :
      iteratedFDeriv ℝ k G w v i =
        iteratedFDeriv ℝ k (f i) (w i) (fun j => v j i) := by
    let LX := evalCLM (β := X) ℝ i
    let LY := evalCLM (β := Y) ℝ i
    have he : ⇑LY ∘ G = f i ∘ ⇑LX := funext fun x => hCoord x i
    have hDeriv := LY.iteratedFDeriv_comp_left (f := G) (x := w)
      hG.contDiffAt (i := k) le_rfl
    rw [he, LX.iteratedFDeriv_comp_right (hf i) w (i := k) le_rfl] at hDeriv
    exact (congrArg (fun p : (ℕ →ᵇ X) [×k]→L[ℝ] Y => p v) hDeriv).symm
  let R := ‖z‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨H, hH, hB⟩ := h R hR
  refine ⟨H, hH, ball (0 : ℕ →ᵇ X) R,
    isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (lt_add_one _)), ?_⟩
  intro x hx y hy
  have hC : 0 ≤ H * ‖x - y‖ ^ α := mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _)
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun v => ?_
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg hC (Finset.prod_nonneg fun _ _ => norm_nonneg _))).mpr
  intro i
  have hxR : ‖x i‖ < R := (norm_coe_le_norm x i).trans_lt (mem_ball_zero_iff.mp hx)
  have hyR : ‖y i‖ < R := (norm_coe_le_norm y i).trans_lt (mem_ball_zero_iff.mp hy)
  have hdist : ‖x i - y i‖ ≤ ‖x - y‖ := norm_coe_le_norm (x - y) i
  have hDiff : ‖iteratedFDeriv ℝ k (f i) (x i) - iteratedFDeriv ℝ k (f i) (y i)‖ ≤
      H * ‖x - y‖ ^ α :=
    (hB i _ _ hxR hyR).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hdist hα) hH)
  have hProd : (∏ j, ‖v j i‖) ≤ ∏ j, ‖v j‖ :=
    Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => norm_coe_le_norm (v j) i)
  simp only [_root_.sub_apply, hEq]
  rw [← _root_.sub_apply]
  exact (((iteratedFDeriv ℝ k (f i) (x i)) - iteratedFDeriv ℝ k (f i) (y i)).le_opNorm
    (fun j => v j i)).trans (mul_le_mul hDiff hProd
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC)

/-- A uniform Hölder bound valid for the tail of a sequence suffices for
the whole sequence on bounded balls of a finite-dimensional space. -/
theorem exists_uniform_holderOn_ball_of_eventually [FiniteDimensional ℝ X]
    {f : ℕ → X → Y} {α : ℝ} (hα : 0 < α) (hc : ∀ i, Continuous (f i))
    (hLocal : ∀ i x, LocHolderAt (f i) α x)
    (hTail : ∀ R > 0, ∃ B ≥ (0 : ℝ), ∀ᶠ i in atTop, HolderOn (f i) (ball 0 R) B α) :
    ∀ R > 0, ∃ B ≥ (0 : ℝ), ∀ i, HolderOn (f i) (ball 0 R) B α := by
  classical
  intro R hR
  obtain ⟨B, hB, hTail⟩ := hTail R hR
  obtain ⟨N, hN⟩ := eventually_atTop.mp hTail
  have hIndividual (i : ℕ) : ∃ D ≥ (0 : ℝ), HolderOn (f i) (ball 0 R) D α := by
    have hCompact : IsCompact (closedBall (0 : X) R) := isCompact_closedBall _ _
    have hC : ∃ L, ∀ x ∈ closedBall (0 : X) R, ‖f i x‖ ≤ L := by
      obtain ⟨L, hL⟩ := (hCompact.image ((hc i).norm)).bddAbove
      exact ⟨L, fun x hx => hL (mem_image_of_mem _ hx)⟩
    obtain ⟨L, hL⟩ := hC
    obtain ⟨D, hD, hH⟩ := exists_holderOn_of_isCompact hα hCompact
      (fun x _ => hLocal i x) hL
    exact ⟨D, hD, hH.mono ball_subset_closedBall⟩
  choose D hD hH using hIndividual
  let K := max B (∑ i ∈ Finset.range N, D i)
  refine ⟨K, hB.trans (le_max_left _ _), fun i => ?_⟩
  by_cases hi : N ≤ i
  · exact (hN i hi).mono_const (le_max_left _ _)
  · have hi' : i ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hi)
    exact (hH i).mono_const ((Finset.single_le_sum (fun j _ => hD j) hi').trans (le_max_right _ _))

end RenormalisationCLT.PesinCore
