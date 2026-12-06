import RenormalisationCLT.Pesin.Maldonado.Proofs.HigherChartRemainders
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA2
import RenormalisationCLT.Pesin.Unstable.SmoothCutoffHigher

/-! Tempered bounds on the higher derivatives of the clipped Lyapunov remainders. -/

open Bundle Set Filter Function Metric Manifold MeasureTheory
open scoped ContDiff Manifold Topology NNReal

namespace RenormalisationCLT.Pesin.Maldonado

open PesinCore

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

theorem intOrbit_mem_reg_higher {C : LyapunovCharts T μ lam δ du ds}
    {x : M} (hx : x ∈ C.reg) (n : ℤ) : intOrbit T x n ∈ C.reg := by
  cases n with
  | ofNat m =>
    change intOrbit T x (m : ℤ) ∈ C.reg
    have h : intOrbit T x (m : ℤ) = (⇑T)^[m] x := by
      simp [intOrbit, Equiv.Perm.coe_pow]
    rw [h]
    clear h
    induction m with
    | zero => exact hx
    | succ m hm => rw [Function.iterate_succ_apply']; exact (C.apply_mem_reg_iff _).mpr hm
  | negSucc m =>
    change intOrbit T x (-((m + 1 : ℕ) : ℤ)) ∈ C.reg
    have h : intOrbit T x (-((m + 1 : ℕ) : ℤ)) = (⇑T.symm)^[m + 1] x := by
      simp only [intOrbit, zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]
      rfl
    rw [h]
    exact C.symm_iterate_mem_reg hx _

omit [MeasurableSpace M] [BorelSpace M] in
theorem intOrbit_sub_nat_succ (x : M) (n : ℤ) (i : ℕ) :
    intOrbit T x (n - i - 1) = (⇑T.symm)^[i] (intOrbit T x (n - 1)) := by
  unfold intOrbit
  rw [show n - (i : ℤ) - 1 = -(i : ℤ) + (n - 1) by omega, zpow_add]
  simp only [Equiv.Perm.mul_apply, zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow]
  rfl

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- Cutting the local remainders on a fixed fraction of the chart radius
gives globally `C^k` maps with derivative growth at most `(k+1)δ` along
the backward orbit. -/
theorem higherCutoff_remainders_tempered {k : ℕ} (_hk : 2 ≤ k) (hδ : 0 ≤ δ)
    (C : LyapunovCharts T μ lam δ du ds) {x : M} (hx : x ∈ C.reg)
    {a H : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hH : 0 ≤ H)
    (hLocal : ∀ z ∈ C.reg, ∀ p ∈ closedBall (0 : Coord du ds) (2 * (a * C.rad z)),
      ContDiffAt ℝ k (fun v => C.fext z v - C.lin z v) p ∧
        ∀ m : ℕ, 2 ≤ m → m ≤ k →
          ‖iteratedFDeriv ℝ m (fun v => C.fext z v - C.lin z v) p‖ ≤ H * (C.rad z)⁻¹) :
    let rem (n : ℤ) := smoothCutoff (a * C.rad (intOrbit T x n))
      (fun v => C.fext (intOrbit T x n) v - C.lin (intOrbit T x n) v)
    (∀ n, ContDiff ℝ k (rem n)) ∧ (∀ n, fderiv ℝ (rem n) 0 = 0) ∧
      ∀ n : ℤ, ∃ H₀ ≥ (0 : ℝ), ∀ m ≤ k, ∀ i : ℕ, ∀ v : Coord du ds,
        ‖iteratedFDeriv ℝ m (rem (n - i - 1)) v‖ ≤
          H₀ * Real.exp (((k : ℝ) + 1) * δ * i) := by
  let rem (n : ℤ) := smoothCutoff (a * C.rad (intOrbit T x n))
    (fun v => C.fext (intOrbit T x n) v - C.lin (intOrbit T x n) v)
  have hReg (n : ℤ) := intOrbit_mem_reg_higher hx n
  have ha₁ : a ≤ 1 := ha.2.le.trans (by norm_num)
  have hRadius (z : M) (hz : z ∈ C.reg) : a * C.rad z ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos ha.1 (C.rad_pos _ hz), (mul_le_mul ha₁ (C.rad_le_one z) (C.rad_pos _ hz).le
      zero_le_one).trans_eq (one_mul 1)⟩
  refine ⟨fun n => contDiff_smoothCutoff_of_contDiffAt
    (hRadius _ (hReg n)).1 (fun p hp => (hLocal _ (hReg n) p hp).1), ?_, ?_⟩
  · intro n
    let z := intOrbit T x n
    have hNear : rem n =ᶠ[𝓝 (0 : Coord du ds)] fun p => C.fext z p - C.lin z p := by
      filter_upwards [ball_mem_nhds (0 : Coord du ds) (hRadius z (hReg n)).1] with p hp
      exact smoothCutoff_eq (hRadius z (hReg n)).1 (mem_ball_zero_iff.mp hp).le
    have hf : DifferentiableAt ℝ (⇑(C.fext z)) (0 : Coord du ds) :=
      (C.contDiff_fext z).differentiable one_ne_zero 0
    have hLin : DifferentiableAt ℝ (⇑(C.lin z)) (0 : Coord du ds) :=
      (C.lin z).differentiableAt
    rw [hNear.fderiv_eq, fderiv_fun_sub hf hLin, C.fderiv_fext_zero,
      ContinuousLinearMap.fderiv, sub_self]
  · obtain ⟨K, hK, hCut⟩ := exists_iteratedFDeriv_smoothCutoff_bound
      (E := Coord du ds) (F := Coord du ds) k
    let A := max H δ
    have hA : 0 ≤ A := hH.trans (le_max_left _ _)
    have hBound (z : M) (hz : z ∈ C.reg) :
        ∀ m ≤ k, ∀ v ∈ closedBall (0 : Coord du ds) (2 * (a * C.rad z)),
          ‖iteratedFDeriv ℝ m (fun p => C.fext z p - C.lin z p) v‖ ≤ A * (C.rad z)⁻¹ := by
      intro m hm v hv
      have hLip : LipschitzWith δ.toNNReal (fun p => C.fext z p - C.lin z p) := C.lipschitz_pert z hz
      have hδA : δ ≤ A * (C.rad z)⁻¹ :=
        (le_max_right _ _).trans (le_mul_of_one_le_right hA
          ((one_le_inv₀ (C.rad_pos _ hz)).mpr (C.rad_le_one z)))
      cases m with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        have h := hLip.dist_le_mul v 0
        simp only [C.fext_zero, map_zero, sub_zero, dist_zero_right,
          Real.coe_toNNReal _ hδ] at h
        refine h.trans ((mul_le_of_le_one_right hδ ?_).trans hδA)
        have hSmall : 2 * (a * C.rad z) ≤ C.rad z := by
          rw [← mul_assoc]
          exact mul_le_of_le_one_left (C.rad_pos _ hz).le (by linarith [ha.2])
        exact (mem_closedBall_zero_iff.mp hv).trans (hSmall.trans (C.rad_le_one z))
      | succ m =>
        cases m with
        | zero =>
          rw [norm_iteratedFDeriv_one]
          have hD : ‖fderiv ℝ (fun p => C.fext z p - C.lin z p) v‖ ≤ δ := by
            simpa only [Real.coe_toNNReal _ hδ] using (norm_fderiv_le_of_lipschitz ℝ hLip (x₀ := v))
          exact hD.trans hδA
        | succ m =>
          exact ((hLocal z hz v hv).2 _ (by omega) hm).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (C.rad_pos _ hz).le))
    intro n
    let z₀ := intOrbit T x (n - 1)
    let H₀ := K * A * a⁻¹ ^ k * (C.rad z₀)⁻¹ ^ (k + 1)
    have hH₀ : 0 ≤ H₀ := by
      dsimp [H₀]
      exact mul_nonneg (mul_nonneg (mul_nonneg hK hA) (pow_nonneg (inv_nonneg.mpr ha.1.le) _))
        (pow_nonneg (inv_nonneg.mpr (C.rad_pos _ (hReg _)).le) _)
    refine ⟨H₀, hH₀, fun m hm i v => ?_⟩
    let z := intOrbit T x (n - i - 1)
    have hz := hReg (n - i - 1)
    have hLocalBound := hCut (a * C.rad z) (hRadius z hz) (fun p => C.fext z p - C.lin z p)
      (fun p hp => (hLocal z hz p hp).1) (A * (C.rad z)⁻¹)
      (mul_nonneg hA (inv_nonneg.mpr (C.rad_pos _ hz).le)) (hBound z hz) m hm v
    have hInv : (C.rad z)⁻¹ ≤ (C.rad z₀)⁻¹ * Real.exp (δ * i) := by
      have hrad : Real.exp (-δ * i) * C.rad z₀ ≤ C.rad z := by
        dsimp [z, z₀]
        rw [intOrbit_sub_nat_succ]
        exact C.rad_symm_iterate_lower (hReg (n - 1)) i
      have h := inv_anti₀ (mul_pos (Real.exp_pos _) (C.rad_pos _ (hReg _))) hrad
      rw [mul_inv, ← Real.exp_neg, neg_mul, neg_neg, mul_comm (Real.exp _)] at h
      exact h
    calc
      _ ≤ K * (A * (C.rad z)⁻¹) * (a * C.rad z)⁻¹ ^ k := hLocalBound
      _ = K * A * a⁻¹ ^ k * (C.rad z)⁻¹ ^ (k + 1) := by
        rw [mul_inv, mul_pow, pow_succ]
        ring
      _ ≤ K * A * a⁻¹ ^ k * ((C.rad z₀)⁻¹ * Real.exp (δ * i)) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (C.rad_pos _ hz).le) hInv _)
          (mul_nonneg (mul_nonneg hK hA) (pow_nonneg (inv_nonneg.mpr ha.1.le) _))
      _ = _ := by
        dsimp [H₀]
        rw [mul_pow, ← Real.exp_nat_mul]
        have hExp : ((k + 1 : ℕ) : ℝ) * (δ * i) = ((k : ℝ) + 1) * δ * i := by push_cast; ring
        rw [hExp]
        ring

end RenormalisationCLT.Pesin.Maldonado
