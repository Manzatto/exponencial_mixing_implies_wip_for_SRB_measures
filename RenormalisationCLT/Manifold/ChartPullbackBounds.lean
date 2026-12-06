import RenormalisationCLT.Manifold.CompactChartNorm

/-! Derivative estimates for restricting Euclidean functions through a smooth map. -/

open Bundle Function Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
/-- Derivative bounds through order `k+1` in the ambient space control the
`C^(k+θ)` chart norm for `0 ≤ θ ≤ 1`. The constant depends on the fixed
smooth map and the compact chart cover. -/
theorem CompactChartCover.exists_pullback_norm_bound
    (C : CompactChartCover I M) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (k : ℕ) {θ : ℝ} (hθ : θ ≤ 1) :
    ∃ B ≥ (1 : ℝ), ∀ (g : F → ℝ), ContDiff ℝ ∞ g → ∀ L ≥ (0 : ℝ),
      (∀ j ≤ k + 1, ∀ p, ‖iteratedFDeriv ℝ j g p‖ ≤ L) →
      C.normLE k θ (g ∘ e) (B * L) := by
  classical
  let V (i : Fin C.count) := (C.chart i).target
  let u (i : Fin C.count) := e ∘ (C.chart i).symm
  have hOpen (i : Fin C.count) : IsOpen (V i) := isOpen_extChartAt_target (C.center i)
  have hSub (i : Fin C.count) : C.closedDomain i ⊆ V i := C.subset_target i
  have hu (i : Fin C.count) : ContDiffOn ℝ ∞ (u i) (V i) :=
    (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm (C.center i))).contDiffOn
  have hBound (i : Fin C.count) (j : Fin (k + 2)) :
      ∃ a : ℝ, ∀ x ∈ C.closedDomain i, ‖iteratedFDeriv ℝ (j : ℕ) (u i) x‖ ≤ a := by
    have hCont : ContinuousOn (iteratedFDeriv ℝ (j : ℕ) (u i)) (C.closedDomain i) := by
      refine ((hu i).continuousOn_iteratedFDerivWithin (by simp)
        (hOpen i).uniqueDiffOn).mono (hSub i) |>.congr ?_
      intro x hx
      have hAt := (hu i).contDiffAt ((hOpen i).mem_nhds (hSub i hx))
      exact (iteratedFDerivWithin_eq_iteratedFDeriv (hOpen i).uniqueDiffOn
        (hAt.of_le (by simp)) (hSub i hx)).symm
    obtain ⟨D, hD⟩ := (isCompact_closedBall (C.chart i (C.center i)) (C.radius i)).bddAbove_image
      hCont.norm
    exact ⟨D, fun x hx => hD (mem_image_of_mem _ hx)⟩
  choose a ha using hBound
  obtain ⟨D₀, hD₀⟩ := Finite.bddAbove_range (fun p : Fin C.count × Fin (k + 2) => a p.1 p.2)
  let D := max 1 D₀
  have hD : 1 ≤ D := le_max_left _ _
  obtain ⟨R₀, hR₀⟩ := Finite.bddAbove_range (fun i : Fin C.count => 2 * C.radius i)
  let R := max 1 R₀
  have hR : 1 ≤ R := le_max_left _ _
  let B₀ := ((k + 1).factorial : ℝ) * D ^ (k + 1)
  have hB₀ : 1 ≤ B₀ := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos (k + 1)) (one_le_pow₀ hD)
  refine ⟨B₀ * R, one_le_mul_of_one_le_of_one_le hB₀ hR, fun g hg L hL hLg => ?_⟩
  have hLocal (i : Fin C.count) : ContDiffOn ℝ ∞ (g ∘ u i) (V i) :=
    hg.comp_contDiffOn (hu i)
  have hBig (i : Fin C.count) (j : ℕ) (hj : j ≤ k + 1) (p : E) (hp : p ∈ C.closedDomain i) :
      ‖iteratedFDeriv ℝ j (g ∘ u i) p‖ ≤ B₀ * L := by
    have hp' := hSub i hp
    have hComp := norm_iteratedFDerivWithin_comp_le (n := j) hg.contDiffOn (hu i) (by simp)
      uniqueDiffOn_univ (hOpen i).uniqueDiffOn (mapsTo_univ _ _) hp'
      (fun n hn => by
        rw [iteratedFDerivWithin_univ]
        exact hLg n (hn.trans hj) (u i p)) (D := D) (C := L) (fun n hn₁ hn => by
        have hAt := (hu i).contDiffAt ((hOpen i).mem_nhds hp')
        rw [iteratedFDerivWithin_eq_iteratedFDeriv (hOpen i).uniqueDiffOn
          (hAt.of_le (by simp)) hp']
        let n' : Fin (k + 2) := ⟨n, Nat.lt_succ_of_le (hn.trans hj)⟩
        have hab : a i n' ≤ D := (hD₀ (mem_range_self (i, n'))).trans (le_max_right _ _)
        exact ((ha i n' p hp).trans hab).trans (le_self_pow₀ hD (by omega)))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (hOpen i).uniqueDiffOn
      (((hLocal i).contDiffAt ((hOpen i).mem_nhds hp')).of_le (by simp)) hp'] at hComp
    refine hComp.trans ?_
    calc
      _ = (j.factorial : ℝ) * D ^ j * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (by exact_mod_cast Nat.factorial_le hj) (pow_le_pow_right₀ hD hj)
          (by positivity) (by positivity)) hL
  have hL' : L ≤ B₀ * R * L :=
    le_mul_of_one_le_left hL (one_le_mul_of_one_le_of_one_le hB₀ hR)
  have hBig' : B₀ * L ≤ B₀ * R * L :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (zero_le_one.trans hB₀) hR) hL
  refine ⟨mul_nonneg (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hB₀ hR)) hL,
    ?_, ?_, ?_, ?_⟩
  · exact (hg.contMDiff.comp he).of_le (by simp)
  · intro x
    exact (by simpa using hLg 0 (by omega) (e x) : ‖g (e x)‖ ≤ L).trans hL'
  · intro i j hj p hp
    exact (hBig i j (hj.trans (Nat.le_succ _)) p hp).trans hBig'
  · intro hθ₀ i p hp q hq
    have hDiff (z : E) (hz : z ∈ C.closedDomain i) :
        DifferentiableAt ℝ (iteratedFDeriv ℝ k (g ∘ u i)) z :=
      ((hLocal i).contDiffAt ((hOpen i).mem_nhds (hSub i hz))).differentiableAt_iteratedFDeriv
        (by rw [← WithTop.coe_natCast]; exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    have hDeriv (z : E) (hz : z ∈ C.closedDomain i) :
        ‖fderiv ℝ (iteratedFDeriv ℝ k (g ∘ u i)) z‖ ≤ B₀ * L := by
      rw [norm_fderiv_iteratedFDeriv]
      exact hBig i (k + 1) le_rfl z hz
    have hConv : Convex ℝ (C.closedDomain i) := convex_closedBall _ _
    have hDiffBound := hConv.norm_image_sub_le_of_norm_fderiv_le
      hDiff hDeriv hq hp
    have hDist : dist p q ≤ R :=
      (dist_triangle p (C.chart i (C.center i)) q).trans (by
        have hpc := mem_closedBall.mp hp
        have hqc := mem_closedBall.mp hq
        rw [dist_comm q] at hqc
        exact (add_le_add hpc hqc).trans ((by rw [two_mul] :
          C.radius i + C.radius i = 2 * C.radius i).le.trans
            ((hR₀ (mem_range_self i)).trans (le_max_right _ _))))
    have hPow : dist p q ≤ R * dist p q ^ θ := by
      rcases le_total (dist p q) 1 with h | h
      · exact (Real.self_le_rpow_of_le_one dist_nonneg h hθ).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg dist_nonneg _) hR)
      · exact hDist.trans (le_mul_of_one_le_right (zero_le_one.trans hR)
          (Real.one_le_rpow h hθ₀.le))
    exact hDiffBound.trans (by
      rw [← dist_eq_norm]
      calc
        _ ≤ (B₀ * L) * (R * dist p q ^ θ) :=
          mul_le_mul_of_nonneg_left hPow (mul_nonneg (zero_le_one.trans hB₀) hL)
        _ = _ := by ring)

end RenormalisationCLT.Manifold
