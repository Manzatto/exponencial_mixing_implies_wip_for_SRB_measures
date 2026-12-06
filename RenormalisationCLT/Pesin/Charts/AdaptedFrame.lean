import RenormalisationCLT.Pesin.Charts.WeightedFrame
import RenormalisationCLT.Pesin.Charts.LyapunovPackage

/-! Linear coordinates adapted to the Lyapunov splitting. -/

open scoped ENNReal Matrix.Norms.L2Operator
noncomputable section

namespace RenormalisationCLT.PesinCharts

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {X : Type*} [MeasurableSpace X] {d : ℕ}
  {A P : X → Matrix (Fin d) (Fin d) ℝ} {T : X ≃ᵐ X}

/-- The unstable and centre-stable weighted inner products admit a joint frame
in which the Lyapunov norm is the Euclidean sum of the two component norms. -/
theorem exists_adapted_frame {a b : ℝ} {x : X}
    (hP : P x * P x = P x) (hfin : ∀ v, lyapSq A P T a b x v ≠ ∞) :
    ∃ (du ds : ℕ) (Q : (Euc du × Euc ds) ≃L[ℝ] Euc d),
      du = Module.finrank ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (P x)).toLinearMap.range ∧
      du + ds = d ∧
      (∀ u : Euc du, act (P x) (Q (u, 0)) = Q (u, 0)) ∧
      (∀ s : Euc ds, act (P x) (Q (0, s)) = 0) ∧
      ∀ z, lyapNorm A P T a b x (Q z) = Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  let P' : Euc d →ₗ[ℝ] Euc d := (Matrix.toEuclideanCLM (𝕜 := ℝ) (P x)).toLinearMap
  have hP' : IsIdempotentElem P' := by
    apply LinearMap.ext
    intro v
    change act (P x) (act (P x) v) = act (P x) v
    rw [← act_mul, hP]
  let U := LinearMap.range P'
  let S := LinearMap.ker P'
  have hcompl : IsCompl U S := ((LinearMap.isProj_range_iff_isIdempotentElem P').mpr hP').isCompl
  have hU (v : U) : act (P x) v = v := by
    obtain ⟨w, hw⟩ := v.property
    change act (P x) w = (v : Euc d) at hw
    rw [← hw, ← act_mul, hP]
  have hS (v : S) : act (P x) v = 0 := v.property
  let Lu (n : ℕ) : U →ₗ[ℝ] Euc d :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (bwdIt A T n x)).toLinearMap.comp U.subtype
  let Ls (n : ℕ) : S →ₗ[ℝ] Euc d :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (fwdIt A T n x)).toLinearMap.comp S.subtype
  have hLu : Function.Injective (Lu 0) := by
    intro v w hvw
    apply Subtype.ext
    change act (bwdIt A T 0 x) (v : Euc d) = act (bwdIt A T 0 x) (w : Euc d) at hvw
    simpa only [bwdIt_zero, act_one] using hvw
  have hLs : Function.Injective (Ls 0) := by
    intro v w hvw
    apply Subtype.ext
    change act (fwdIt A T 0 x) (v : Euc d) = act (fwdIt A T 0 x) (w : Euc d) at hvw
    simpa only [fwdIt_zero, act_one] using hvw
  obtain ⟨Qu, hQu⟩ := exists_frame_weighted_norm Lu
    (fun n => Real.exp (2 * a * n)) (fun _ => (Real.exp_pos _).le)
    (Real.exp_pos _) hLu (fun v => by
      change uSq A T a x v ≠ ∞
      rw [← lyapSq_of_mem_u (A := A) (T := T) (b := b) (hU v)]
      exact hfin v)
  obtain ⟨Qs, hQs⟩ := exists_frame_weighted_norm Ls
    (fun n => Real.exp (-(2 * b * n))) (fun _ => (Real.exp_pos _).le)
    (Real.exp_pos _) hLs (fun v => by
      change csSq A T b x v ≠ ∞
      rw [← lyapSq_of_mem_cs (A := A) (T := T) (a := a) (hS v)]
      exact hfin v)
  let Q := ((Qu.prodCongr Qs).trans (U.prodEquivOfIsCompl S hcompl)).toContinuousLinearEquiv
  have hQ (z) : Q z = (Qu z.1 : Euc d) + (Qs z.2 : Euc d) := rfl
  have hdu : Module.finrank ℝ U + Module.finrank ℝ S = d := by
    rw [← Module.finrank_prod, (U.prodEquivOfIsCompl S hcompl).finrank_eq, finrank_euclideanSpace_fin]
  refine ⟨Module.finrank ℝ U, Module.finrank ℝ S, Q, rfl, hdu, ?_, ?_, ?_⟩
  · intro u
    rw [hQ, map_zero, Submodule.coe_zero, add_zero]
    exact hU (Qu u)
  · intro s
    rw [hQ, map_zero, Submodule.coe_zero, zero_add]
    exact hS (Qs s)
  · intro z
    have hproj : act (P x) (Q z) = Qu z.1 := by
      rw [hQ]
      change P' ((Qu z.1 : Euc d) + (Qs z.2 : Euc d)) = _
      have hQu' : P' (Qu z.1 : Euc d) = Qu z.1 := hU (Qu z.1)
      have hQs' : P' (Qs z.2 : Euc d) = 0 := hS (Qs z.2)
      rw [map_add, hQu', hQs', add_zero]
    have hcs : Q z - act (P x) (Q z) = Qs z.2 := by
      rw [hproj, hQ, add_sub_cancel_left]
    have huFin : uSq A T a x (Qu z.1) ≠ ∞ := by
      rw [← lyapSq_of_mem_u (A := A) (T := T) (b := b) (hU (Qu z.1))]
      exact hfin _
    have hsFin : csSq A T b x (Qs z.2) ≠ ∞ := by
      rw [← lyapSq_of_mem_cs (A := A) (T := T) (a := a) (hS (Qs z.2))]
      exact hfin _
    have huSq : ‖z.1‖ ^ 2 = (uSq A T a x (Qu z.1)).toReal := by
      rw [show ‖z.1‖ = Real.sqrt (uSq A T a x (Qu z.1)).toReal from hQu _, Real.sq_sqrt ENNReal.toReal_nonneg]
    have hsSq : ‖z.2‖ ^ 2 = (csSq A T b x (Qs z.2)).toReal := by
      rw [show ‖z.2‖ = Real.sqrt (csSq A T b x (Qs z.2)).toReal from hQs _, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [lyapNorm, lyapSq_eq, hcs, hproj, ENNReal.toReal_add huFin hsFin, huSq, hsSq]


private theorem norm_le_splitNorm {du ds : ℕ} (z : Euc du × Euc ds) :
    ‖z‖ ≤ Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
  rw [Prod.norm_def, max_le_iff]
  exact ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)),
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))⟩

private theorem splitNorm_le_sqrt_two {du ds : ℕ} (z : Euc du × Euc ds) :
    Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ≤ Real.sqrt 2 * ‖z‖ := by
  have h₁ : ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2
  have h₂ : ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2
  rw [← Real.sqrt_sq (norm_nonneg z), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The adapted chart frame is uniformly bounded, and its inverse is bounded by
the Lyapunov comparison constant. -/
theorem norm_adapted_frame_le {a b K : ℝ} {x : X} {du ds : ℕ}
    (Q : (Euc du × Euc ds) ≃L[ℝ] Euc d)
    (hQ : ∀ z, lyapNorm A P T a b x (Q z) = Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))
    (hLower : ∀ v, ‖v‖ ≤ Real.sqrt 2 * lyapNorm A P T a b x v)
    (hUpper : ∀ v, lyapNorm A P T a b x v ≤ K * ‖v‖) (hK : 0 ≤ K) :
    ‖(Q : (Euc du × Euc ds) →L[ℝ] Euc d)‖ ≤ 2 ∧
      ‖(Q.symm : Euc d →L[ℝ] (Euc du × Euc ds))‖ ≤ K := by
  constructor
  · apply Q.toContinuousLinearMap.opNorm_le_bound (by norm_num)
    intro z
    have h₁ : ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) 2
    have h₂ : ‖z.2‖ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) 2
    calc
      ‖Q z‖ ≤ Real.sqrt 2 * lyapNorm A P T a b x (Q z) := hLower _
      _ ≤ Real.sqrt 2 * Real.sqrt (2 * ‖z‖ ^ 2) := by
        rw [hQ]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      _ = 2 * ‖z‖ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (norm_nonneg _),
          ← mul_assoc, ← sq, Real.sq_sqrt (by norm_num)]
  · apply Q.symm.toContinuousLinearMap.opNorm_le_bound hK
    intro v
    calc
      ‖Q.symm v‖ ≤ Real.sqrt (‖(Q.symm v).1‖ ^ 2 + ‖(Q.symm v).2‖ ^ 2) := norm_le_splitNorm _
      _ = lyapNorm A P T a b x v := by rw [← hQ, Q.apply_symm_apply]
      _ ≤ K * ‖v‖ := hUpper v


/-- The matrix cocycle in consecutive adapted frames is block diagonal and has
the Lyapunov expansion and centre-stable bounds. The norm bounds for the two
directions are independent of the comparison constant of either frame. -/
theorem exists_adapted_step {a b : ℝ} {x : X} {du ds : ℕ}
    (Qx Qy : (Euc du × Euc ds) ≃L[ℝ] Euc d)
    (hAx : (A x).det ≠ 0) (hComm : A x * P x = P (T x) * A x)
    (hFinx : ∀ v, lyapSq A P T a b x v ≠ ∞)
    (hFiny : ∀ v, lyapSq A P T a b (T x) v ≠ ∞)
    (hUx : ∀ u : Euc du, act (P x) (Qx (u, 0)) = Qx (u, 0))
    (hSx : ∀ s : Euc ds, act (P x) (Qx (0, s)) = 0)
    (hUy : ∀ u : Euc du, act (P (T x)) (Qy (u, 0)) = Qy (u, 0))
    (hSy : ∀ s : Euc ds, act (P (T x)) (Qy (0, s)) = 0)
    (hNx : ∀ z, lyapNorm A P T a b x (Qx z) = Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))
    (hNy : ∀ z, lyapNorm A P T a b (T x) (Qy z) = Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) :
    ∃ D : (Euc du × Euc ds) ≃L[ℝ] (Euc du × Euc ds),
      (∀ z, Qy (D z) = act (A x) (Qx z)) ∧
      (∀ u : Euc du, (D (u, 0)).2 = 0 ∧ Real.exp a * ‖u‖ ≤ ‖(D (u, 0)).1‖) ∧
      (∀ s : Euc ds, (D (0, s)).1 = 0 ∧ ‖(D (0, s)).2‖ ≤ Real.exp b * ‖s‖) ∧
      ‖(D : (Euc du × Euc ds) →L[ℝ] (Euc du × Euc ds))‖ ≤
        Real.sqrt 2 * Real.sqrt (‖A x‖ ^ 2 + Real.exp (2 * a) + Real.exp (2 * b)) ∧
      ‖(D.symm : (Euc du × Euc ds) →L[ℝ] (Euc du × Euc ds))‖ ≤
        Real.sqrt 2 * Real.sqrt (Real.exp (-(2 * a)) + ‖(A x)⁻¹‖ ^ 2 + Real.exp (-(2 * b))) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)
  have hInj : Function.Injective L := by
    intro v w hvw
    have h := congrArg (act (A x)⁻¹) hvw
    simpa only [L, act_inv_act hAx] using h
  have hSurj : Function.Surjective L := fun v => ⟨act (A x)⁻¹ v, act_act_inv hAx v⟩
  let LA := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hInj)
    (LinearMap.range_eq_top.mpr hSurj)
  let D := (Qx.trans LA).trans Qy.symm
  have hD (z : Euc du × Euc ds) : Qy (D z) = act (A x) (Qx z) := by
    dsimp [D, LA, L]
    rw [Qy.apply_symm_apply]
  have hP (z : Euc du × Euc ds) : act (P (T x)) (Qy z) = Qy (z.1, 0) := by
    conv_lhs =>
      rw [show z = (z.1, 0) + (0, z.2) by simp]
    rw [map_add]
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (P (T x))) (Qy (z.1, 0) + Qy (0, z.2)) = _
    rw [(Matrix.toEuclideanCLM (𝕜 := ℝ) (P (T x))).map_add]
    change act (P (T x)) (Qy (z.1, 0)) + act (P (T x)) (Qy (0, z.2)) = _
    rw [hUy, hSy, add_zero]
  have hpu (u : Euc du) : (D (u, 0)).2 = 0 := by
    have hu : act (P (T x)) (Qy (D (u, 0))) = Qy (D (u, 0)) := by
      rw [hD, act_P_apply hComm, hUx]
    rw [hP] at hu
    exact (congrArg Prod.snd (Qy.injective hu)).symm
  have hps (s : Euc ds) : (D (0, s)).1 = 0 := by
    have hs : act (P (T x)) (Qy (D (0, s))) = 0 := by
      rw [hD, act_P_apply hComm, hSx, act_zero]
    rw [hP, ← Qy.map_zero] at hs
    exact congrArg Prod.fst (Qy.injective hs)
  have hNormU (u : Euc du) :
      lyapNorm A P T a b (T x) (Qy (D (u, 0))) = ‖(D (u, 0)).1‖ := by
    rw [hNy, hpu, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
      Real.sqrt_sq (norm_nonneg _)]
  have hNormS (s : Euc ds) :
      lyapNorm A P T a b (T x) (Qy (D (0, s))) = ‖(D (0, s)).2‖ := by
    rw [hNy, hps, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add,
      Real.sqrt_sq (norm_nonneg _)]
  refine ⟨D, hD, fun u => ⟨hpu u, ?_⟩, fun s => ⟨hps s, ?_⟩, ?_, ?_⟩
  · have hs := lyapSq_expand (a := a) (b := b) hAx hComm (hUx u)
    have hn := Real.sqrt_le_sqrt (ENNReal.toReal_mono
      (hFiny (act (A x) (Qx (u, 0)))) hs)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      exp_two_mul_eq_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] at hn
    change Real.exp a * lyapNorm A P T a b x (Qx (u, 0)) ≤
      lyapNorm A P T a b (T x) (act (A x) (Qx (u, 0))) at hn
    rw [← hD, hNormU, hNx] at hn
    simpa using hn
  · have hs₀ := lyapSq_contract (a := a) (b := b) hComm (hSx s)
    rw [exp_two_mul_eq_sq] at hs₀
    have hs := sqrt_toReal_le_of_le (Real.exp_pos b).le (hFinx (Qx (0, s))) hs₀
    change lyapNorm A P T a b (T x) (act (A x) (Qx (0, s))) ≤
      Real.exp b * lyapNorm A P T a b x (Qx (0, s)) at hs
    rw [← hD, hNormS, hNx] at hs
    simpa using hs
  · apply D.toContinuousLinearMap.opNorm_le_bound (by positivity)
    intro z
    let k := Real.sqrt (‖A x‖ ^ 2 + Real.exp (2 * a) + Real.exp (2 * b))
    have hk : 0 ≤ k := Real.sqrt_nonneg _
    have hkSq : k ^ 2 = ‖A x‖ ^ 2 + Real.exp (2 * a) + Real.exp (2 * b) :=
      Real.sq_sqrt (by positivity)
    have hs₀ := lyapSq_apply_le (a := a) (b := b) hAx hComm (Qx z)
    rw [← hkSq] at hs₀
    have hs := sqrt_toReal_le_of_le hk (hFinx (Qx z)) hs₀
    change lyapNorm A P T a b (T x) (act (A x) (Qx z)) ≤ k * lyapNorm A P T a b x (Qx z) at hs
    rw [← hD, hNy, hNx] at hs
    calc
      ‖D z‖ ≤ Real.sqrt (‖(D z).1‖ ^ 2 + ‖(D z).2‖ ^ 2) := norm_le_splitNorm _
      _ ≤ k * Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := hs
      _ ≤ _ := by
        change _ ≤ Real.sqrt 2 * k * ‖z‖
        rw [mul_comm (Real.sqrt 2) k, mul_assoc]
        exact mul_le_mul_of_nonneg_left (splitNorm_le_sqrt_two _) hk
  · apply D.symm.toContinuousLinearMap.opNorm_le_bound (by positivity)
    intro z
    let k := Real.sqrt (Real.exp (-(2 * a)) + ‖(A x)⁻¹‖ ^ 2 + Real.exp (-(2 * b)))
    have hk : 0 ≤ k := Real.sqrt_nonneg _
    have hkSq : k ^ 2 = Real.exp (-(2 * a)) + ‖(A x)⁻¹‖ ^ 2 + Real.exp (-(2 * b)) :=
      Real.sq_sqrt (by positivity)
    have hs₀ := lyapSq_le_apply (a := a) (b := b) hAx hComm (Qx (D.symm z))
    rw [← hkSq] at hs₀
    have hs := sqrt_toReal_le_of_le hk (hFiny (act (A x) (Qx (D.symm z)))) hs₀
    change lyapNorm A P T a b x (Qx (D.symm z)) ≤
      k * lyapNorm A P T a b (T x) (act (A x) (Qx (D.symm z))) at hs
    rw [← hD, D.apply_symm_apply, hNy, hNx] at hs
    calc
      ‖D.symm z‖ ≤ Real.sqrt (‖(D.symm z).1‖ ^ 2 + ‖(D.symm z).2‖ ^ 2) := norm_le_splitNorm _
      _ ≤ k * Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := hs
      _ ≤ _ := by
        change _ ≤ Real.sqrt 2 * k * ‖z‖
        rw [mul_comm (Real.sqrt 2) k, mul_assoc]
        exact mul_le_mul_of_nonneg_left (splitNorm_le_sqrt_two _) hk

end RenormalisationCLT.PesinCharts
