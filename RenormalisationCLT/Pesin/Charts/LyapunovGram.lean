import RenormalisationCLT.Pesin.Charts.OrbitEstimates

/-! Matrix terms for the quadratic form defining the adapted Lyapunov norm. -/

open Set MeasureTheory
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace ENNReal

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [MeasurableSpace X] {d : ℕ}
  {A P : X → Matrix (Fin d) (Fin d) ℝ} {T : X ≃ᵐ X}
  {lam ε : ℝ} {R : Set X} {K : X → ℝ}

/-- The unstable and centre-stable terms in the matrix of the Lyapunov form. -/
def lyapGramTerm (A P : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X)
    (lam ε : ℝ) (x : X) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  let U := bwdIt A T n x * P x
  let S := fwdIt A T n x * (1 - P x)
  Real.exp (2 * (lam - ε) * n) • (Uᴴ * U) + Real.exp (-(2 * ε * n)) • (Sᴴ * S)

/-- The adapted quadratic form is given by the sum of its matrix terms. -/
def lyapGram (A P : X → Matrix (Fin d) (Fin d) ℝ) (T : X ≃ᵐ X)
    (lam ε : ℝ) (x : X) : Matrix (Fin d) (Fin d) ℝ :=
  ∑' n, lyapGramTerm A P T lam ε x n

private theorem norm_matrix_le_of_act_le (D : Matrix (Fin d) (Fin d) ℝ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ v, ‖act D v‖ ≤ B * ‖v‖) : ‖D‖ ≤ B := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ hB h

/-- Only the comparison at the start is needed to bound the projected contracting
orbit products. A stronger Lyapunov norm controls the tail for a weaker one. -/
theorem norm_projected_orbit_le (hR : MapsTo T R R) (hR' : MapsTo T.symm R R)
    (hA : ∀ x, (A x).det ≠ 0) (hP : ∀ x ∈ R, P x * P x = P x)
    (hComm : ∀ x ∈ R, A x * P x = P (T x) * A x)
    (hEst : ∀ x ∈ R, LyapEstimates A P T lam ε x (K x))
    {x : X} (hx : x ∈ R) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hxK : K x ≤ K₀) (n : ℕ) :
    ‖bwdIt A T n x * P x‖ ≤ (Real.sqrt 2 * K₀) * Real.exp (-((lam - ε) * n)) ∧
    ‖fwdIt A T n x * (1 - P x)‖ ≤ (Real.sqrt 2 * K₀) * Real.exp (ε * n) := by
  let L := lyapNorm A P T (lam - ε) ε
  have hExp (z : X) (hz : z ∈ R) := (hEst z hz).2.2.2.1
  have hCon (z : X) (hz : z ∈ R) := (hEst z hz).2.2.2.2
  have hupper (v : EuclideanSpace ℝ (Fin d)) : L x v ≤ K₀ * ‖v‖ :=
    ((hEst x hx).2.2.1 v).trans (mul_le_mul_of_nonneg_right hxK (norm_nonneg _))
  constructor
  · apply norm_matrix_le_of_act_le _ (by positivity)
    intro v
    have hU : act (P x) (act (P x) v) = act (P x) v := by rw [← act_mul, hP x hx]
    have hstep := (lyapNorm_bwdIt_bounds hR hR' hComm hA hExp hCon hx n (act (P x) v)).1 hU
    have hp := (lyapNorm_projection_le (hP x hx) (hEst x hx).1 v).1
    rw [act_mul]
    exact ((hEst _ (hR'.iterate n hx)).2.1 _).trans
      ((mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_left
        (hp.trans (hupper v)) (Real.exp_pos _).le)) (Real.sqrt_nonneg _)).trans_eq (by ring))
  · apply norm_matrix_le_of_act_le _ (by positivity)
    intro v
    have hS : act (P x) (v - act (P x) v) = 0 := by rw [act_sub, ← act_mul, hP x hx, sub_self]
    have hstep := (lyapNorm_fwdIt_bounds hR hComm hExp hCon hx n (v - act (P x) v)).2 hS
    have hp := (lyapNorm_projection_le (hP x hx) (hEst x hx).1 v).2
    rw [act_mul, act_sub_left, act_one]
    exact ((hEst _ (hR.iterate n hx)).2.1 _).trans
      ((mul_le_mul_of_nonneg_left (hstep.trans (mul_le_mul_of_nonneg_left
        (hp.trans (hupper v)) (Real.exp_pos _).le)) (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- The Lyapunov matrix terms decay exponentially on any block where the
comparison for precision `ε / 2` is bounded. -/
theorem norm_lyapGramTerm_le (hR : MapsTo T R R) (hR' : MapsTo T.symm R R)
    (hA : ∀ x, (A x).det ≠ 0) (hP : ∀ x ∈ R, P x * P x = P x)
    (hComm : ∀ x ∈ R, A x * P x = P (T x) * A x)
    (hEst : ∀ x ∈ R, LyapEstimates A P T lam (ε / 2) x (K x))
    {x : X} (hx : x ∈ R) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hxK : K x ≤ K₀) (n : ℕ) :
    ‖lyapGramTerm A P T lam ε x n‖ ≤ 2 * (Real.sqrt 2 * K₀) ^ 2 * Real.exp (-(ε * n)) := by
  let U := bwdIt A T n x * P x
  let S := fwdIt A T n x * (1 - P x)
  let k := Real.sqrt 2 * K₀
  have h := norm_projected_orbit_le hR hR' hA hP hComm hEst hx hK₀ hxK n
  have hU : ‖U‖ ^ 2 ≤ (k * Real.exp (-((lam - ε / 2) * n))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h.1 _
  have hS : ‖S‖ ^ 2 ≤ (k * Real.exp (ε / 2 * n)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h.2 _
  change ‖Real.exp (2 * (lam - ε) * n) • (Uᴴ * U) + Real.exp (-(2 * ε * n)) • (Sᴴ * S)‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le, Matrix.l2_opNorm_conjTranspose_mul_self,
    Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two, ← pow_two]
  apply (add_le_add
    (mul_le_mul_of_nonneg_left hU (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le)).trans_eq
  simp only [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_left_comm (Real.exp _),
    ← Real.exp_add]
  rw [show 2 * (lam - ε) * (n : ℝ) + 2 * -((lam - ε / 2) * n) = -(ε * n) by ring,
    show -(2 * ε * (n : ℝ)) + 2 * (ε / 2 * n) = -(ε * n) by ring]
  ring

/-- At a regular point with the finer comparison, the Lyapunov matrix series
is summable in operator norm. -/
theorem summable_lyapGramTerm (hR : MapsTo T R R) (hR' : MapsTo T.symm R R)
    (hA : ∀ x, (A x).det ≠ 0) (hP : ∀ x ∈ R, P x * P x = P x)
    (hComm : ∀ x ∈ R, A x * P x = P (T x) * A x)
    (hEst : ∀ x ∈ R, LyapEstimates A P T lam (ε / 2) x (K x))
    (hε : 0 < ε) {x : X} (hx : x ∈ R) (hK : 0 ≤ K x) :
    Summable (lyapGramTerm A P T lam ε x) := by
  let q := Real.exp (-ε)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε)
  have hs := (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left (2 * (Real.sqrt 2 * K x) ^ 2)
  apply Summable.of_norm_bounded hs
  intro n
  have hExp : Real.exp (-(ε * n)) = q ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← hExp]
  exact norm_lyapGramTerm_le hR hR' hA hP hComm hEst hx hK le_rfl n

/-- The Lyapunov matrix is self-adjoint. -/
theorem star_lyapGram (x : X) : star (lyapGram A P T lam ε x) = lyapGram A P T lam ε x := by
  rw [lyapGram, tsum_star]
  apply tsum_congr
  intro n
  have hGram (D : Matrix (Fin d) (Fin d) ℝ) : star (Dᴴ * D) = Dᴴ * D := by
    change star (star D * D) = star D * D
    rw [star_mul, star_star]
  simp only [lyapGramTerm, star_add, star_smul, star_trivial, hGram]

private theorem inner_act_conjTranspose_mul (D : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ⟪v, act (Dᴴ * D) v⟫_ℝ = ‖act D v‖ ^ 2 := by
  change ⟪v, act (star D * D) v⟫_ℝ = _
  rw [act_mul]
  change ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (star D) (act D v)⟫_ℝ = _
  rw [map_star]
  let U := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  change ⟪v, (U.adjoint.comp U) v⟫_ℝ = ‖U v‖ ^ 2
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]

/-- Evaluating the adapted quadratic form gives exactly the square of the
Lyapunov norm when the matrix series is summable. -/
theorem inner_lyapGram_eq_lyapNorm_sq {x : X}
    (hs : Summable (lyapGramTerm A P T lam ε x))
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, act (lyapGram A P T lam ε x) v⟫_ℝ = lyapNorm A P T (lam - ε) ε x v ^ 2 := by
  let ev : Matrix (Fin d) (Fin d) ℝ →+ ℝ :=
    { toFun := fun D => ⟪v, act D v⟫_ℝ
      map_zero' := by simp [act]
      map_add' := by intro D D'; simp [act, map_add, inner_add_right] }
  have he : Continuous ev := continuous_const.inner (continuous_act_left v)
  let u (n : ℕ) := Real.exp (2 * (lam - ε) * n) * ‖act (bwdIt A T n x * P x) v‖ ^ 2
  let s (n : ℕ) := Real.exp (-(2 * ε * n)) * ‖act (fwdIt A T n x * (1 - P x)) v‖ ^ 2
  have hu (n : ℕ) : 0 ≤ u n := by positivity
  have hs' (n : ℕ) : 0 ≤ s n := by positivity
  have hTerm (w : ℝ) (D : Matrix (Fin d) (Fin d) ℝ) :
      ev (w • (Dᴴ * D)) = w * ‖act D v‖ ^ 2 := by
    change ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (w • (Dᴴ * D)) v⟫_ℝ = _
    rw [map_smul, smul_apply, real_inner_smul_right]
    exact congrArg (w * ·) (inner_act_conjTranspose_mul D v)
  have hEval (n : ℕ) : ev (lyapGramTerm A P T lam ε x n) = u n + s n := by
    rw [lyapGramTerm, map_add, hTerm, hTerm]
  have hsum : HasSum (fun n => u n + s n) (ev (lyapGram A P T lam ε x)) := by
    have h := hs.hasSum.map ev he
    rwa [show (⇑ev ∘ lyapGramTerm A P T lam ε x) = fun n => u n + s n from funext hEval] at h
  have hlyap : lyapSq A P T (lam - ε) ε x v =
      (∑' n, ENNReal.ofReal (u n)) + ∑' n, ENNReal.ofReal (s n) := rfl
  change ev (lyapGram A P T lam ε x) = _
  rw [← hsum.tsum_eq, lyapNorm, Real.sq_sqrt ENNReal.toReal_nonneg, hlyap,
    ← tsum_add, ENNReal.tsum_toReal_eq]
  · simp_rw [← ENNReal.ofReal_add (hu _) (hs' _), ENNReal.toReal_ofReal (add_nonneg (hu _) (hs' _))]
  · intro n
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

/-- The two invariant summands are orthogonal for the adapted quadratic form. -/
theorem inner_lyapGram_eq_zero_of_mem_summands {x : X}
    (hs : Summable (lyapGramTerm A P T lam ε x)) {u v : EuclideanSpace ℝ (Fin d)}
    (hu : act (P x) u = u) (hv : act (P x) v = 0) :
    ⟪u, act (lyapGram A P T lam ε x) v⟫_ℝ = 0 := by
  let ev : Matrix (Fin d) (Fin d) ℝ →+ ℝ :=
    { toFun := fun D => ⟪u, act D v⟫_ℝ
      map_zero' := by simp [act]
      map_add' := by intro D D'; simp [act, map_add, inner_add_right] }
  have hEval (n : ℕ) : ev (lyapGramTerm A P T lam ε x n) = 0 := by
    have hU : act (bwdIt A T n x * P x) v = 0 := by rw [act_mul, hv, act_zero]
    have hS : act (fwdIt A T n x * (1 - P x)) u = 0 := by
      rw [act_mul, act_sub_left, act_one, hu, sub_self, act_zero]
    have hTerm (w : ℝ) (D : Matrix (Fin d) (Fin d) ℝ) :
        ev (w • (Dᴴ * D)) = w * ⟪act D u, act D v⟫_ℝ := by
      change ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (w • (star D * D)) v⟫_ℝ = _
      rw [map_smul, smul_apply, real_inner_smul_right, map_mul, map_star]
      let F := Matrix.toEuclideanCLM (𝕜 := ℝ) D
      change w * ⟪u, F.adjoint (F v)⟫_ℝ = _
      rw [ContinuousLinearMap.adjoint_inner_right]
    rw [lyapGramTerm, map_add, hTerm, hTerm, hU, hS, inner_zero_right, inner_zero_left, mul_zero,
      mul_zero, add_zero]
  have h := hs.hasSum.map ev (continuous_const.inner (continuous_act_left v))
  rw [show (⇑ev ∘ lyapGramTerm A P T lam ε x) = fun _ => 0 from funext hEval] at h
  change ev (lyapGram A P T lam ε x) = 0
  simpa only [lyapGram, tsum_zero] using h.tsum_eq.symm

end RenormalisationCLT.PesinCharts
