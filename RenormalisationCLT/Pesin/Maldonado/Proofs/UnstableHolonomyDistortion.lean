import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBUnstableDynamics
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartB_A10Det

/-! The stable projected derivatives used in approximations to unstable holonomy. -/

open Set MeasureTheory

noncomputable section

set_option synthInstance.maxHeartbeats 120000

namespace RenormalisationCLT.Pesin.Maldonado

open ChartBA10

variable {du ds : ℕ}

/-- Parametrize a linear graph over the centre-stable coordinate. -/
def csGraphCLM (L : Eu ds →L[ℝ] Eu du) : Eu ds →L[ℝ] Coord du ds :=
  L.prod (ContinuousLinearMap.id ℝ (Eu ds))

/-- The derivative in centre-stable coordinates for the image of a transverse graph. -/
def csProjected (D : Coord du ds →L[ℝ] Coord du ds) (L : Eu ds →L[ℝ] Eu du) :
    Eu ds →L[ℝ] Eu ds :=
  ContinuousLinearMap.snd ℝ (Eu du) (Eu ds) ∘L D ∘L csGraphCLM L

private theorem norm_csGraphCLM_le_one {L : Eu ds →L[ℝ] Eu du} (hL : ‖L‖ ≤ 1) :
    ‖csGraphCLM L‖ ≤ 1 := by
  rw [csGraphCLM, ContinuousLinearMap.opNorm_prod, Prod.norm_def, max_le_iff]
  exact ⟨hL, ContinuousLinearMap.norm_id_le⟩

/-- A change in slope controls the change of the transverse graph inclusion. -/
theorem norm_csGraphCLM_sub_le (L N : Eu ds →L[ℝ] Eu du) :
    ‖csGraphCLM L - csGraphCLM N‖ ≤ ‖L - N‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change max ‖L v - N v‖ ‖v - v‖ ≤ _
  rw [sub_self, norm_zero, max_eq_left (norm_nonneg _)]
  exact (L - N).le_opNorm v

private theorem norm_csProjected_le (D : Coord du ds →L[ℝ] Coord du ds)
    {L : Eu ds →L[ℝ] Eu du} (hL : ‖L‖ ≤ 1) : ‖csProjected D L‖ ≤ ‖D‖ := by
  unfold csProjected
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_csGraphCLM_le_one hL)))

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
  (C : LyapunovCharts T μ lam δ du ds)

private theorem csProjected_lin_eq {x : M} (L N : Eu ds →L[ℝ] Eu du) :
    csProjected (C.lin x) L = csProjected (C.lin x) N := by
  apply ContinuousLinearMap.ext
  intro v
  change (C.lin x (L v, v)).2 = (C.lin x (N v, v)).2
  have hsplit (u : Eu du) : (C.lin x (u, v)).2 = (C.lin x (0, v)).2 := by
    have h : ((u, v) : Coord du ds) = (u, 0) + (0, v) := by simp
    rw [h, map_add]
    change (C.lin x (u, 0)).2 + (C.lin x (0, v)).2 = _
    rw [C.lin_inl_snd, zero_add]
  exact (hsplit _).trans (hsplit _).symm

private theorem stable_linear_lower {x : M} (hx : x ∈ C.reg) (v : Eu ds) :
    C.K⁻¹ * ‖v‖ ≤ ‖(C.lin x (0, v)).2‖ := by
  let D := fderiv ℝ (C.fext x).symm (0 : Coord du ds)
  have hF := ((C.contDiff_fext x).differentiable one_ne_zero (0 : Coord du ds)).hasFDerivAt
  have hInv := ((C.contDiff_fext_symm x).differentiable one_ne_zero (C.fext x 0)).hasFDerivAt
  have hC := (hInv.comp (0 : Coord du ds) hF).fderiv
  have hEq : (⇑(C.fext x).symm ∘ ⇑(C.fext x) : Coord du ds → Coord du ds) = id :=
    funext (C.fext x).symm_apply_apply
  rw [hEq, fderiv_id, C.fext_zero, C.fderiv_fext_zero] at hC
  have hVec : D (C.lin x (0, v)) = (0, v) :=
    (congrArg (fun A : Coord du ds →L[ℝ] Coord du ds => A (0, v)) hC).symm
  have hNorm := (D.le_opNorm (C.lin x (0, v))).trans (mul_le_mul_of_nonneg_right
    (C.norm_fderiv_symm_le x hx) (norm_nonneg _))
  rw [hVec, Prod.norm_def, Prod.norm_def, norm_zero, C.lin_inr_fst, norm_zero,
    max_eq_right (norm_nonneg _), max_eq_right (norm_nonneg _)] at hNorm
  exact (inv_mul_le_iff₀ (zero_lt_one.trans_le C.one_le_K)).mpr hNorm

/-- In a Lyapunov chart, the centre-stable projection of a slope-one
transverse tangent graph has uniform lower and upper derivative bounds. -/
theorem csProjected_fderiv_conorm_and_norm {x : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ)
    (p : Coord du ds) {L : Eu ds →L[ℝ] Eu du} (hL : ‖L‖ ≤ 1) :
    (∀ b, (C.K⁻¹ - δ) * ‖b‖ ≤ ‖csProjected (fderiv ℝ (C.fext x) p) L b‖) ∧
      ‖csProjected (fderiv ℝ (C.fext x) p) L‖ ≤ Real.exp δ + δ := by
  let S := csProjected (C.lin x) (0 : Eu ds →L[ℝ] Eu du)
  let P := csProjected (fderiv ℝ (C.fext x) p) L
  have hEq : P - S = csProjected (fderiv ℝ (C.fext x) p - C.lin x) L := by
    rw [show S = csProjected (C.lin x) L from csProjected_lin_eq C _ _]
    simp only [P, csProjected, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  have hErr : ‖P - S‖ ≤ δ := by
    rw [hEq]
    exact (norm_csProjected_le _ hL).trans (norm_fderiv_fext_sub_lin_le C hδ hx p)
  have hSUpper : ‖S‖ ≤ Real.exp δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun b => ?_
    exact C.lin_contract x hx b
  refine ⟨fun b => ?_, ?_⟩
  · have hSb := stable_linear_lower C hx b
    have hPb : ‖P b - S b‖ ≤ δ * ‖b‖ :=
      ((P - S).le_opNorm b).trans (mul_le_mul_of_nonneg_right hErr (norm_nonneg _))
    have hTri : ‖S b‖ ≤ ‖P b‖ + ‖P b - S b‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (P b) (P b - S b)
    change C.K⁻¹ * ‖b‖ ≤ ‖S b‖ at hSb
    rw [sub_mul]
    linarith only [hSb, hPb, hTri]
  · change ‖P‖ ≤ _
    rw [← sub_add_cancel P S]
    exact (norm_add_le _ _).trans ((add_le_add hErr hSUpper).trans_eq (add_comm _ _))

/-- On two transverse graph tangents the log of the absolute projected
determinant has a uniform modulus in the point and in the slope. -/
theorem abs_log_csProjected_fderiv_sub_le {x : M} (hx : x ∈ C.reg) (hδ : 0 ≤ δ)
    (hm : 0 < C.K⁻¹ - δ) (p q : Coord du ds)
    {L N : Eu ds →L[ℝ] Eu du} (hL : ‖L‖ ≤ 1) (hN : ‖N‖ ≤ 1) :
    |Real.log (|cdet (csProjected (fderiv ℝ (C.fext x) p) L)|) -
        Real.log (|cdet (csProjected (fderiv ℝ (C.fext x) q) N)|)| ≤
      (ds : ℝ) / (C.K⁻¹ - δ) * (δ * ‖p - q‖ ^ C.α₂ + δ * ‖L - N‖) := by
  let D := fderiv ℝ (C.fext x) p
  let E := fderiv ℝ (C.fext x) q
  let A := C.lin x
  let π := ContinuousLinearMap.snd ℝ (Eu du) (Eu ds)
  have hΔ : csProjected D L - csProjected E L = csProjected (D - E) L := by
    simp only [csProjected, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
  have hSlope : csProjected E L - csProjected E N =
      π ∘L (E - A) ∘L (csGraphCLM L - csGraphCLM N) := by
    have hEq : csProjected A L = csProjected A N := csProjected_lin_eq C L N
    have hh : csProjected (E - A) L - csProjected (E - A) N = csProjected E L - csProjected E N := by
      have hsplit (B : Eu ds →L[ℝ] Eu du) :
          csProjected (E - A) B = csProjected E B - csProjected A B := by
        simp only [csProjected, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      rw [hsplit, hsplit, hEq]
      abel
    rw [← hh]
    simp only [csProjected, π, ContinuousLinearMap.comp_sub]
  have hBound : ‖csProjected D L - csProjected E N‖ ≤ δ * ‖p - q‖ ^ C.α₂ + δ * ‖L - N‖ := by
    calc
      _ ≤ ‖csProjected D L - csProjected E L‖ + ‖csProjected E L - csProjected E N‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
        rw [hΔ, hSlope]
        refine add_le_add ((norm_csProjected_le _ hL).trans (C.holder_fderiv _ hx p q)) ?_
        calc
          _ ≤ ‖(E - A) ∘L (csGraphCLM L - csGraphCLM N)‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le _ _ _))
          _ ≤ _ := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            (norm_fderiv_fext_sub_lin_le C hδ hx q) (norm_csGraphCLM_sub_le L N) (norm_nonneg _) hδ)
  refine (abs_log_cdet_sub_le _ _ hm (csProjected_fderiv_conorm_and_norm C hx hδ p hL).1
    (csProjected_fderiv_conorm_and_norm C hx hδ q hN).1).trans ?_
  exact mul_le_mul_of_nonneg_left hBound (div_nonneg (Nat.cast_nonneg _) hm.le)

end RenormalisationCLT.Pesin.Maldonado
