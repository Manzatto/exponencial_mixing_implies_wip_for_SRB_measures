import RenormalisationCLT.Pesin.Regularity.UnstableC1

/-! The unstable graphs retain the full Hölder exponent under a tempered
derivative bound on the chart maps. -/

open Filter Topology

noncomputable section

namespace RenormalisationCLT.PesinCore.DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S] [FiniteDimensional ℝ U]
  {sys : DominatedSystem U S}

private theorem holder_plane_of_tempered (r : sys.Rate) {H : ℤ → ℝ} {β g : ℝ}
    (hH0 : ∀ n, 0 ≤ H n) (hβ : 0 ≤ β) (hg : 0 ≤ g)
    (hHstep : ∀ n, H (n - 1) ≤ g * H n)
    (hH : ∀ n p q, ‖fderiv ℝ (sys.h n) p - fderiv ℝ (sys.h n) q‖ ≤ H n * ‖p - q‖ ^ β)
    (hbunch : g * sys.theta < sys.lam ^ β) (N : ℕ) (n : ℤ) (u v : U) :
    ‖plane r N n u - plane r N n v‖ ≤
      (2 * g / (sys.lam * (sys.lam ^ β - g * sys.theta))) * H n * ‖u - v‖ ^ β := by
  have hpos : 0 < sys.lam := r.pos
  have hθ0 := theta_nonneg r
  have hgap := sub_pos.mpr hbunch
  have hPow : 0 < sys.lam ^ β := Real.rpow_pos_of_pos hpos β
  let A := 2 * g / (sys.lam * (sys.lam ^ β - g * sys.theta))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  induction N generalizing n u v with
  | zero =>
    simp only [plane, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hA (hH0 n)) (Real.rpow_nonneg (norm_nonneg _) _)
  | succ N ih =>
    let m := n - 1
    let u' := pre r m u
    let v' := pre r m v
    have hGT := norm_graphTransform_sub (n := m) r
      (norm_fderiv_h_le m (gpt r m u')) (norm_fderiv_h_le m (gpt r m v'))
      (norm_plane_le r N m u') (norm_plane_le r N m v')
    have hD := hH m (gpt r m u') (gpt r m v')
    rw [norm_gpt_sub] at hD
    have hPre : ‖u' - v'‖ ^ β ≤ ‖u - v‖ ^ β / sys.lam ^ β := by
      rw [← Real.div_rpow (norm_nonneg _) hpos.le]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_pre_sub_le r m u v) hβ
    have hEq : (2 / sys.lam + sys.theta * A) * g = A * sys.lam ^ β := by
      have hAE : A * (sys.lam * (sys.lam ^ β - g * sys.theta)) = 2 * g :=
        div_mul_cancel₀ _ (mul_ne_zero hpos.ne' hgap.ne')
      apply mul_right_cancel₀ hpos.ne'
      calc
        _ = 2 * g + sys.theta * A * g * sys.lam := by
          field_simp [hpos.ne']
        _ = _ := by rw [← hAE]; ring
    change ‖sys.graphTransform m _ _ - sys.graphTransform m _ _‖ ≤ _
    calc
      _ ≤ 2 / sys.lam * ‖fderiv ℝ (sys.h m) (gpt r m u') -
          fderiv ℝ (sys.h m) (gpt r m v')‖ +
          sys.theta * ‖plane r N m u' - plane r N m v'‖ := hGT
      _ ≤ 2 / sys.lam * (H m * ‖u' - v'‖ ^ β) +
          sys.theta * (A * H m * ‖u' - v'‖ ^ β) := by
        gcongr
        exact ih m u' v'
      _ = (2 / sys.lam + sys.theta * A) * H m * ‖u' - v'‖ ^ β := by ring
      _ ≤ (2 / sys.lam + sys.theta * A) * (g * H n) * (‖u - v‖ ^ β / sys.lam ^ β) := by
        have hcoef : 0 ≤ 2 / sys.lam + sys.theta * A := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hHstep n) hcoef) hPre
          (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hcoef (mul_nonneg hg (hH0 n)))
      _ = A * H n * ‖u - v‖ ^ β := by
        rw [← mul_assoc _ g, hEq]
        field_simp [hPow.ne']

/-- Hölder regularity with a coefficient that can grow geometrically along the
backward orbit. The graph transform absorbs this growth under its weighted
contraction condition. -/
theorem holder_fderiv_graphMap_of_tempered (r : sys.Rate) (hd : ∀ n, Differentiable ℝ (sys.h n))
    (hθ : sys.theta < 1) {H : ℤ → ℝ} {β g : ℝ}
    (hH0 : ∀ n, 0 ≤ H n) (hβ : 0 ≤ β) (hg : 0 ≤ g) (hHstep : ∀ n, H (n - 1) ≤ g * H n)
    (hH : ∀ n p q, ‖fderiv ℝ (sys.h n) p - fderiv ℝ (sys.h n) q‖ ≤ H n * ‖p - q‖ ^ β)
    (hbunch : g * sys.theta < sys.lam ^ β) (n : ℤ) (u v : U) :
    ‖fderiv ℝ (graphMap r n) u - fderiv ℝ (graphMap r n) v‖ ≤
      (2 * g / (sys.lam * (sys.lam ^ β - g * sys.theta))) * H n * ‖u - v‖ ^ β := by
  let K := (2 * g / (sys.lam * (sys.lam ^ β - g * sys.theta))) * H n * ‖u - v‖ ^ β
  have hb (N : ℕ) : ‖fderiv ℝ (graphMap r n) u - fderiv ℝ (graphMap r n) v‖ ≤
      K + 2 * sys.theta ^ N := by
    have hu := norm_fderiv_graphMap_sub_plane r hd hθ n u N
    have hv := norm_fderiv_graphMap_sub_plane r hd hθ n v N
    have hp := holder_plane_of_tempered r hH0 hβ hg hHstep hH hbunch N n u v
    change ‖plane r N n u - plane r N n v‖ ≤ K at hp
    calc
      _ = ‖(fderiv ℝ (graphMap r n) u - plane r N n u) + (plane r N n u - plane r N n v) -
          (fderiv ℝ (graphMap r n) v - plane r N n v)‖ := by congr 1; abel
      _ ≤ ‖fderiv ℝ (graphMap r n) u - plane r N n u‖ + ‖plane r N n u - plane r N n v‖ +
          ‖fderiv ℝ (graphMap r n) v - plane r N n v‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ _ := by linarith
  have ht : Tendsto (fun N : ℕ => K + 2 * sys.theta ^ N) atTop (𝓝 K) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (theta_nonneg r) hθ).const_mul 2).const_add K
  exact ge_of_tendsto' ht hb

end RenormalisationCLT.PesinCore.DominatedSystem
