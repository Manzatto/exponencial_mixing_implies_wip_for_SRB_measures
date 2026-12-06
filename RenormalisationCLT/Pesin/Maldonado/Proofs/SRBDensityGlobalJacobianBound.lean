import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityMetricDistortion
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRiemannianArea
import RenormalisationCLT.Manifold.RiemannianDistance

/-! A compact diffeomorphism has bounded log Jacobians on every tangent plane. -/

open Bundle Function Manifold MeasureTheory
open scoped ContDiff Manifold

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The norm bounds on the derivative and its inverse bound all partial
Jacobians, with constants independent of the point and tangent plane. -/
theorem exists_abs_log_tangentPlaneJacobian_le (T : M ≃ₘ^1⟮I, I⟯ M) :
    ∃ K ≥ 0, ∀ (x : M) (V : Submodule ℝ (TangentSpace I x)),
      |Real.log ((mfderiv I I T x).toLinearMap.domRestrict V).normDet| ≤ K := by
  obtain ⟨A, hA, hNorm⟩ := Manifold.exists_norm_mfderiv_le T T.contMDiff
  obtain ⟨B, hB, hInvNorm⟩ := Manifold.exists_norm_mfderiv_le T.symm T.symm.contMDiff
  let D : ℝ := max 1 (max (A : ℝ) (B : ℝ))
  have hD : 1 ≤ D := le_max_left _ _
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hAD : (A : ℝ) ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hBD : (B : ℝ) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨(Module.finrank ℝ E : ℝ) * Real.log D,
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hD), fun x V => ?_⟩
  let L := (mfderiv I I T x).comp V.subtypeL
  let idV := ContinuousLinearMap.id ℝ V
  have hInv : ∀ v : TangentSpace I x,
      mfderiv I I T.symm (T x) (mfderiv I I T x v) = v := by
    have h := mfderiv_comp x (T.symm.contMDiff.mdifferentiable one_ne_zero (T x))
      (T.contMDiff.mdifferentiable one_ne_zero x)
    rw [show ⇑T.symm ∘ ⇑T = id from funext T.symm_apply_apply, mfderiv_id] at h
    intro v
    exact (DFunLike.congr_fun h v).symm
  have hLi : Injective L := by
    intro u v he
    apply Subtype.ext
    exact (hInv u).symm.trans ((congrArg (mfderiv I I T.symm (T x)) he).trans (hInv v))
  let : MeasurableSpace (TangentSpace I (T x)) := borel _
  let : BorelSpace (TangentSpace I (T x)) := ⟨rfl⟩
  let : MeasurableSpace V := borel _
  let : BorelSpace V := ⟨rfl⟩
  have hUpper : L.toLinearMap.normDet ≤ D ^ Module.finrank ℝ V := by
    have h := normDet_le_of_norm_le L idV (fun _ _ h => h) hDpos.le (fun v => by
      change ‖mfderiv I I T x v‖ ≤ D * ‖v‖
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((hNorm x).trans hAD) (norm_nonneg _)))
    simpa [idV, LinearMap.normDet_id] using h
  have hLower : 1 ≤ D ^ Module.finrank ℝ V * L.toLinearMap.normDet := by
    have h := normDet_le_of_norm_le idV L hLi hDpos.le (fun v => by
      let N (y : M) (w : TangentSpace I y) : ℝ := ‖w‖
      let w := mfderiv I I T x v
      let v' := mfderiv I I T.symm (T x) w
      change N x v ≤ D * ‖w‖
      calc
        _ = N x v' := congrArg (N x) (hInv v).symm
        _ = N (T.symm (T x)) v' :=
          congrArg (fun y => N y v') (T.symm_apply_apply x).symm
        _ ≤ _ := (ContinuousLinearMap.le_opNorm (mfderiv I I T.symm (T x)) w).trans
          (mul_le_mul_of_nonneg_right ((hInvNorm (T x)).trans hBD) (norm_nonneg _)))
    simpa [idV, LinearMap.normDet_id] using h
  have hPos : 0 < L.toLinearMap.normDet :=
    lt_of_le_of_ne (LinearMap.normDet_nonneg _)
      (Ne.symm ((LinearMap.normDet_ne_zero_tfae _).out 2 1 |>.mp (LinearMap.ker_eq_bot.mpr hLi)))
  have hLogUpper := Real.log_le_log hPos hUpper
  have hLogLower := Real.log_le_log zero_lt_one hLower
  rw [Real.log_pow] at hLogUpper
  rw [Real.log_one, Real.log_mul (pow_pos hDpos _).ne' hPos.ne', Real.log_pow] at hLogLower
  have hFin : (Module.finrank ℝ V : ℝ) ≤ Module.finrank ℝ E := by
    exact_mod_cast V.finrank_le
  have hBound := mul_le_mul_of_nonneg_right hFin (Real.log_nonneg hD)
  change |Real.log L.toLinearMap.normDet| ≤ _
  exact abs_le.mpr ⟨by linarith, hLogUpper.trans hBound⟩

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
