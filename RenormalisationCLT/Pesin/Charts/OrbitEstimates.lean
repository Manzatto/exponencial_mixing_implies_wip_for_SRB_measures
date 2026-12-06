import RenormalisationCLT.Pesin.Charts.PesinSets
import RenormalisationCLT.Pesin.Charts.CocycleComparison

/-! Expansion and contraction estimates for Lyapunov projections along finite orbit segments. -/

open Set MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [MeasurableSpace X] {d : ℕ}
  {A P : X → Matrix (Fin d) (Fin d) ℝ} {T : X ≃ᵐ X}
  {a b : ℝ} {R : Set X}

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Projecting onto one summand decreases the Lyapunov norm. -/
theorem lyapNorm_projection_le {x : X} (hP : P x * P x = P x)
    (hfin : ∀ v, lyapSq A P T a b x v ≠ ∞) (v : Euc d) :
    lyapNorm A P T a b x (act (P x) v) ≤ lyapNorm A P T a b x v ∧
      lyapNorm A P T a b x (v - act (P x) v) ≤ lyapNorm A P T a b x v := by
  have hIdem : act (P x) (act (P x) v) = act (P x) v := by rw [← act_mul, hP]
  have hcs : act (P x) (v - act (P x) v) = 0 := by rw [act_sub, hIdem, sub_self]
  constructor
  · apply Real.sqrt_le_sqrt (ENNReal.toReal_mono (hfin v) ?_)
    rw [lyapSq_of_mem_u hIdem, lyapSq_eq]
    exact le_self_add
  · apply Real.sqrt_le_sqrt (ENNReal.toReal_mono (hfin v) ?_)
    rw [lyapSq_of_mem_cs hcs, lyapSq_eq]
    exact le_add_self

/-- Equivariance of a projection persists under iteration of the cocycle. -/
theorem act_P_fwdIt (hR : MapsTo T R R)
    (hComm : ∀ x ∈ R, A x * P x = P (T x) * A x)
    {x : X} (hx : x ∈ R) (n : ℕ) (v : Euc d) :
    act (P ((⇑T)^[n] x)) (act (fwdIt A T n x) v) =
      act (fwdIt A T n x) (act (P x) v) := by
  induction n generalizing x v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, fwdIt_succ, act_mul, ih (hR hx), act_P_apply (hComm x hx), act_mul]

/-- Iteration of the unstable and centre-stable Lyapunov inequalities. -/
theorem lyapNorm_fwdIt_bounds (hR : MapsTo T R R)
    (hComm : ∀ x ∈ R, A x * P x = P (T x) * A x)
    (hExp : ∀ x ∈ R, ∀ v, act (P x) v = v →
      Real.exp a * lyapNorm A P T a b x v ≤ lyapNorm A P T a b (T x) (act (A x) v))
    (hCon : ∀ x ∈ R, ∀ v, act (P x) v = 0 →
      lyapNorm A P T a b (T x) (act (A x) v) ≤ Real.exp b * lyapNorm A P T a b x v)
    {x : X} (hx : x ∈ R) (n : ℕ) (v : Euc d) :
    (act (P x) v = v → Real.exp (a * n) * lyapNorm A P T a b x v ≤
      lyapNorm A P T a b ((⇑T)^[n] x) (act (fwdIt A T n x) v)) ∧
    (act (P x) v = 0 → lyapNorm A P T a b ((⇑T)^[n] x) (act (fwdIt A T n x) v) ≤
      Real.exp (b * n) * lyapNorm A P T a b x v) := by
  induction n generalizing x v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, fwdIt_succ, act_mul, Nat.cast_succ]
    constructor
    · intro hv
      have hv' : act (P (T x)) (act (A x) v) = act (A x) v := by
        rw [act_P_apply (hComm x hx), hv]
      calc
        Real.exp (a * ((n : ℝ) + 1)) * lyapNorm A P T a b x v =
            Real.exp (a * n) * (Real.exp a * lyapNorm A P T a b x v) := by
          rw [mul_add, mul_one, Real.exp_add, mul_assoc]
        _ ≤ Real.exp (a * n) * lyapNorm A P T a b (T x) (act (A x) v) :=
          mul_le_mul_of_nonneg_left (hExp x hx v hv) (Real.exp_pos _).le
        _ ≤ _ := (ih (hR hx) _).1 hv'
    · intro hv
      have hv' : act (P (T x)) (act (A x) v) = 0 := by
        rw [act_P_apply (hComm x hx), hv, act_zero]
      calc
        lyapNorm A P T a b ((⇑T)^[n] (T x)) (act (fwdIt A T n (T x)) (act (A x) v)) ≤
            Real.exp (b * n) * lyapNorm A P T a b (T x) (act (A x) v) :=
          (ih (hR hx) _).2 hv'
        _ ≤ Real.exp (b * n) * (Real.exp b * lyapNorm A P T a b x v) :=
          mul_le_mul_of_nonneg_left (hCon x hx v hv) (Real.exp_pos _).le
        _ = _ := by rw [mul_add, mul_one, Real.exp_add, mul_assoc]

private theorem det_fwdIt_ne_zero (hA : ∀ x, (A x).det ≠ 0) (n : ℕ) (x : X) :
    (fwdIt A T n x).det ≠ 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [fwdIt_succ, Matrix.det_mul]; exact mul_ne_zero (ih (T x)) (hA x)

/-- The forward segment starting at the backward iterate undoes the backward cocycle. -/
theorem act_fwdIt_act_bwdIt (hA : ∀ x, (A x).det ≠ 0) (n : ℕ) (x : X) (v : Euc d) :
    act (fwdIt A T n ((⇑T.symm)^[n] x)) (act (bwdIt A T n x) v) = v := by
  rw [← act_mul]
  change act (fwdIt A T n ((⇑T.symm)^[n] x) * (fwdIt A T n ((⇑T.symm)^[n] x))⁻¹) v = v
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_fwdIt_ne_zero hA n _)), act_one]

/-- The inverse orbit segment respects both invariant summands of the cocycle. -/
theorem act_P_bwdIt (hR : MapsTo T R R) (hR' : MapsTo T.symm R R)
    (hComm : ∀ x ∈ R, A x * P x = P (T x) * A x)
    (hA : ∀ x, (A x).det ≠ 0) {x : X} (hx : x ∈ R) (n : ℕ) (v : Euc d) :
    act (P ((⇑T.symm)^[n] x)) (act (bwdIt A T n x) v) =
      act (bwdIt A T n x) (act (P x) v) := by
  let y := (⇑T.symm)^[n] x
  have hy : y ∈ R := hR'.iterate n hx
  have hyx : (⇑T)^[n] y = x := (Function.LeftInverse.iterate T.apply_symm_apply n) x
  have h := act_P_fwdIt hR hComm hy n (act (bwdIt A T n x) v)
  rw [hyx, act_fwdIt_act_bwdIt hA] at h
  have hinj : Function.Injective (act (fwdIt A T n y)) := by
    have hleft : Function.LeftInverse (act ((fwdIt A T n y)⁻¹)) (act (fwdIt A T n y)) := by
      intro w
      rw [← act_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_fwdIt_ne_zero hA n _)),
        act_one]
    exact hleft.injective
  apply hinj
  rw [← h, act_fwdIt_act_bwdIt hA]

/-- Iterated Lyapunov inequalities in the backward direction. -/
theorem lyapNorm_bwdIt_bounds (hR : MapsTo T R R) (hR' : MapsTo T.symm R R)
    (hComm : ∀ x ∈ R, A x * P x = P (T x) * A x)
    (hA : ∀ x, (A x).det ≠ 0)
    (hExp : ∀ x ∈ R, ∀ v, act (P x) v = v →
      Real.exp a * lyapNorm A P T a b x v ≤ lyapNorm A P T a b (T x) (act (A x) v))
    (hCon : ∀ x ∈ R, ∀ v, act (P x) v = 0 →
      lyapNorm A P T a b (T x) (act (A x) v) ≤ Real.exp b * lyapNorm A P T a b x v)
    {x : X} (hx : x ∈ R) (n : ℕ) (v : Euc d) :
    (act (P x) v = v → lyapNorm A P T a b ((⇑T.symm)^[n] x) (act (bwdIt A T n x) v) ≤
      Real.exp (-(a * n)) * lyapNorm A P T a b x v) ∧
    (act (P x) v = 0 → lyapNorm A P T a b x v ≤
      Real.exp (b * n) * lyapNorm A P T a b ((⇑T.symm)^[n] x) (act (bwdIt A T n x) v)) := by
  let y := (⇑T.symm)^[n] x
  have hy : y ∈ R := hR'.iterate n hx
  have hyx : (⇑T)^[n] y = x := (Function.LeftInverse.iterate T.apply_symm_apply n) x
  have h := lyapNorm_fwdIt_bounds hR hComm hExp hCon hy n (act (bwdIt A T n x) v)
  rw [hyx, act_fwdIt_act_bwdIt hA, act_P_bwdIt hR hR' hComm hA hx] at h
  constructor
  · intro hv
    have hu := h.1 (by rw [hv])
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hu
  · intro hv
    exact h.2 (by rw [hv, act_zero])

end RenormalisationCLT.PesinCharts
