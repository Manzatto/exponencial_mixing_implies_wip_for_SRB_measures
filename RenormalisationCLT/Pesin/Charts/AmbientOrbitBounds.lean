import RenormalisationCLT.Pesin.Charts.OrbitEstimates

/-! Ambient orbit estimates obtained from comparison with the Lyapunov norm. -/

open Set MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [MeasurableSpace X] {d : ℕ}
  {A P : X → Matrix (Fin d) (Fin d) ℝ} {T : X ≃ᵐ X}
  {lam ε : ℝ} {R : Set X} {K : X → ℝ}

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem exp_rescale {a b : ℝ} (n : ℕ) {u v : ℝ}
    (h : Real.exp (a * n) * u ≤ Real.exp (b * n) * v) :
    u ≤ Real.exp ((b - a) * n) * v := by
  rw [sub_mul, Real.exp_sub, div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), mul_comm u]
  exact h

/-- On a block where the comparison factor is bounded, the forward and backward
segments give four estimates for the unstable and centre-stable projections.
Only the lower bounds on growth use the comparison at the end of the segment. -/
theorem ambient_orbit_bounds (hR : MapsTo T R R) (hR' : MapsTo T.symm R R)
    (hA : ∀ x, (A x).det ≠ 0) (hP : ∀ x ∈ R, P x * P x = P x)
    (hComm : ∀ x ∈ R, A x * P x = P (T x) * A x)
    (hEst : ∀ x ∈ R, LyapEstimates A P T lam ε x (K x))
    {x : X} (hx : x ∈ R) (n : ℕ) {K₀ : ℝ}
    (hK₀ : K x ≤ K₀) (hKF : K ((⇑T)^[n] x) ≤ K₀ * Real.exp (ε * n))
    (hKB : K ((⇑T.symm)^[n] x) ≤ K₀ * Real.exp (ε * n)) :
    (∀ v, ‖act (P x) v‖ ≤ (Real.sqrt 2 * K₀ * Real.exp (-((lam - 2 * ε) * n))) *
      ‖act (fwdIt A T n x) v‖) ∧
    (∀ v, act (P x) v = 0 → ‖act (fwdIt A T n x) v‖ ≤
      (Real.sqrt 2 * K₀ * Real.exp (ε * n)) * ‖v‖) ∧
    (∀ v, ‖v - act (P x) v‖ ≤ (Real.sqrt 2 * K₀ * Real.exp ((2 * ε) * n)) *
      ‖act (bwdIt A T n x) v‖) ∧
    (∀ v, act (P x) v = v → ‖act (bwdIt A T n x) v‖ ≤
      (Real.sqrt 2 * K₀ * Real.exp (-((lam - ε) * n))) * ‖v‖) := by
  let L := lyapNorm A P T (lam - ε) ε
  let xF := (⇑T)^[n] x
  let xB := (⇑T.symm)^[n] x
  let F := act (fwdIt A T n x)
  let B := act (bwdIt A T n x)
  let Q := act (P x)
  have hroot : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hLower (z : X) (hz : z ∈ R) (v : Euc d) :
      ‖v‖ ≤ Real.sqrt 2 * L z v := (hEst z hz).2.1 v
  have hUpper (z : X) (hz : z ∈ R) (v : Euc d) :
      L z v ≤ K z * ‖v‖ := (hEst z hz).2.2.1 v
  have hExp (z : X) (hz : z ∈ R) := (hEst z hz).2.2.2.1
  have hCon (z : X) (hz : z ∈ R) := (hEst z hz).2.2.2.2
  have hxF : xF ∈ R := hR.iterate n hx
  have hxB : xB ∈ R := hR'.iterate n hx
  have hIdem (v : Euc d) : Q (Q v) = Q v := by dsimp [Q]; rw [← act_mul, hP x hx]
  have hCompl (v : Euc d) : Q (v - Q v) = 0 := by
    change act (P x) (v - Q v) = 0
    rw [act_sub]
    change Q v - Q (Q v) = 0
    rw [hIdem, sub_self]
  have hF (v : Euc d) := lyapNorm_fwdIt_bounds hR hComm hExp hCon hx n v
  have hB (v : Euc d) := lyapNorm_bwdIt_bounds hR hR' hComm hA hExp hCon hx n v
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    have hstep : Real.exp ((lam - ε) * n) * L x (Q v) ≤ L xF (F v) := by
      apply ((hF (Q v)).1 (hIdem v)).trans
      rw [← act_P_fwdIt hR hComm hx]
      exact (lyapNorm_projection_le (hP xF hxF) (hEst xF hxF).1 (F v)).1
    have hu : Real.exp ((lam - ε) * n) * L x (Q v) ≤
        Real.exp (ε * n) * (K₀ * ‖F v‖) :=
      hstep.trans ((hUpper xF hxF _).trans
        ((mul_le_mul_of_nonneg_right hKF (norm_nonneg _)).trans_eq (by ring)))
    have hr := exp_rescale n hu
    change ‖Q v‖ ≤ _ * ‖F v‖
    apply (hLower x hx (Q v)).trans
    have hf := mul_le_mul_of_nonneg_left hr hroot
    convert hf using 1
    rw [show -((lam - 2 * ε) * (n : ℝ)) = (ε - (lam - ε)) * n by ring]
    ring
  · intro v hv
    have hb : L x v ≤ K₀ * ‖v‖ :=
      (hUpper x hx v).trans (mul_le_mul_of_nonneg_right hK₀ (norm_nonneg _))
    have hstep : L xF (F v) ≤ Real.exp (ε * n) * (K₀ * ‖v‖) :=
      ((hF v).2 hv).trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
    change ‖F v‖ ≤ _
    exact (hLower xF hxF _).trans
      ((mul_le_mul_of_nonneg_left hstep hroot).trans_eq (by ring))
  · intro v
    have hp := (lyapNorm_projection_le (hP xB hxB) (hEst xB hxB).1 (B v)).2
    have heq : B (v - Q v) = B v - act (P xB) (B v) := by
      dsimp only [B, Q, xB]
      rw [act_sub, act_P_bwdIt hR hR' hComm hA hx]
    have hstep : L x (v - Q v) ≤ Real.exp (ε * n) * L xB (B v) := by
      apply ((hB (v - Q v)).2 (hCompl v)).trans
      rw [show act (bwdIt A T n x) (v - Q v) = B v - act (P xB) (B v) from heq]
      exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le
    have hnorm : L xB (B v) ≤ (K₀ * Real.exp (ε * n)) * ‖B v‖ :=
      (hUpper xB hxB _).trans (mul_le_mul_of_nonneg_right hKB (norm_nonneg _))
    change ‖v - Q v‖ ≤ _ * ‖B v‖
    apply (hLower x hx _).trans
    apply (mul_le_mul_of_nonneg_left
      (hstep.trans (mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le)) hroot).trans_eq
    rw [show (2 * ε) * (n : ℝ) = ε * n + ε * n by ring, Real.exp_add]
    ring
  · intro v hv
    have hb : L x v ≤ K₀ * ‖v‖ :=
      (hUpper x hx v).trans (mul_le_mul_of_nonneg_right hK₀ (norm_nonneg _))
    have hstep : L xB (B v) ≤ Real.exp (-((lam - ε) * n)) * (K₀ * ‖v‖) :=
      ((hB v).1 hv).trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
    change ‖B v‖ ≤ _
    exact (hLower xB hxB _).trans
      ((mul_le_mul_of_nonneg_left hstep hroot).trans_eq (by ring))

end RenormalisationCLT.PesinCharts
