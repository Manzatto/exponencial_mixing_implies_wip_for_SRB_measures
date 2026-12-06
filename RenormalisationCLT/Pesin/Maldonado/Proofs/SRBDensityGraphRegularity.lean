import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableAssembly

/-! Tempered slope regularity at the Hölder exponent of the dynamics. -/

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open PesinCore PesinCore.DominatedSystem PesinUnstable

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ β : ℝ} {du ds : ℕ}

omit [MeasurableSpace M] in
private theorem intOrbit_step (x : M) (k : ℤ) :
    T (intOrbit T x (k - 1)) = intOrbit T x k := by
  calc
    _ = ((T.toEquiv ^ (1 : ℤ)) * (T.toEquiv ^ (k - 1))) x := by
      rw [zpow_one, Equiv.Perm.mul_apply]
      rfl
    _ = _ := by rw [← zpow_add, show 1 + (k - 1) = k by omega]; rfl

private theorem intOrbit_mem_reg (C : LyapunovCharts T μ lam δ du ds) {x : M} (hx : x ∈ C.reg)
    (k : ℤ) : intOrbit T x k ∈ C.reg := by
  cases k with
  | ofNat n =>
    change intOrbit T x (n : ℤ) ∈ C.reg
    have hEq : intOrbit T x (n : ℤ) = (⇑T)^[n] x := by simp [intOrbit, Equiv.Perm.coe_pow]
    rw [hEq]
    clear hEq
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (C.apply_mem_reg_iff _).mpr ih
  | negSucc n =>
    have hEq (k : ℕ) : intOrbit T x (-(k : ℤ)) = (⇑T.symm)^[k] x := by
      simp [intOrbit, ← inv_pow, Equiv.Perm.coe_pow]
    change intOrbit T x (-((n + 1 : ℕ) : ℤ)) ∈ C.reg
    rw [hEq (n + 1)]
    exact C.symm_iterate_mem_reg hx _

set_option synthInstance.maxHeartbeats 100000 in
/-- At a chart of radius `rad x`, the unstable slopes are Hölder at the
exponent of the diffeomorphism with constant of order `(rad x)⁻¹`. -/
theorem exists_temperedHolder_chartUnstable (C : LyapunovCharts T μ lam δ du ds)
    (hFull : HasFullHolderCharts C.toLocalLyapunovCharts β) (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hs : Real.exp δ + δ < Real.exp (lam / 2))
    (hu : Real.exp (lam / 2 - (lam - δ)) + δ * Real.exp (-(lam / 2)) < 1)
    (hgap : Real.exp δ + 3 * δ < Real.exp (lam - δ))
    (hbunch : Real.exp δ * (Real.exp δ + 2 * δ) < Real.exp (lam - δ) - δ) :
    ∃ H ≥ 0, ∀ x ∈ C.reg, ∃ η : Eu du → Eu ds,
      C.chartUnstable x = {p | p.2 = η p.1} ∧ η 0 = 0 ∧
      ContDiff ℝ 1 η ∧ LipschitzWith 1 η ∧
      ∀ p q, ‖fderiv ℝ η p - fderiv ℝ η q‖ ≤ H * (C.rad x)⁻¹ * ‖p - q‖ ^ β := by
  obtain ⟨B, hB, hFull⟩ := hFull
  let L := Real.exp (lam - δ) - δ
  let θ := (Real.exp δ + 2 * δ) / L
  have hL : 0 < L := by dsimp [L]; linarith [Real.exp_pos δ]
  have hLone : 1 ≤ L := by dsimp [L]; linarith [Real.one_le_exp hδ]
  have hGeom : Real.exp δ * θ < L ^ β := by
    refine lt_of_lt_of_le ?_ (Real.one_le_rpow hLone hβ)
    dsimp [θ]
    rw [← mul_div_assoc, div_lt_one hL]
    exact hbunch
  let H := (2 * Real.exp δ / (L * (L ^ β - Real.exp δ * θ))) * B
  have hH : 0 ≤ H := mul_nonneg
    (div_nonneg (by positivity) (mul_nonneg hL.le (sub_nonneg.mpr hGeom.le))) hB
  refine ⟨H, hH, ?_⟩
  intro x hx
  obtain ⟨S, ha, hb, hδS, hF, hS⟩ := exists_dominatedSystem_along_orbit C hx
  have hδ' : (S.δ : ℝ) = δ := by rw [hδS, Real.coe_toNNReal _ hδ]
  let r : S.Rate :=
    { γ := lam / 2
      stable := by rw [hb, hδ']; exact hs
      unstable := by rw [ha, hδ']; exact hu }
  have hθ : S.theta < 1 := theta_lt_one r (by rw [ha, hb, hδ']; exact hgap)
  have hLam : S.lam = L := by rw [DominatedSystem.lam, ha, hδ']
  have hTheta : S.theta = θ := by rw [DominatedSystem.theta, hLam, hb, hδ']
  have hC (n : ℤ) : ContDiff ℝ 1 (S.h n) := by
    rw [show S.h n = _ from funext (hS n)]
    exact (C.contDiff_fext _).sub (C.lin _).contDiff
  let A (n : ℤ) := B * (C.rad (intOrbit T x n))⁻¹
  have hReg (n : ℤ) : intOrbit T x n ∈ C.reg := intOrbit_mem_reg C hx n
  have hA (n : ℤ) : 0 ≤ A n := mul_nonneg hB (inv_nonneg.mpr (C.rad_pos _ (hReg n)).le)
  have hStep (n : ℤ) : A (n - 1) ≤ Real.exp δ * A n := by
    have h := C.rad_apply_le _ (hReg (n - 1))
    rw [intOrbit_step] at h
    have h₁ : Real.exp (-δ) * C.rad (intOrbit T x n) ≤ C.rad (intOrbit T x (n - 1)) := by
      have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-δ)).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hh
    have hInv := inv_anti₀ (mul_pos (Real.exp_pos _) (C.rad_pos _ (hReg n))) h₁
    rw [mul_inv, ← Real.exp_neg, neg_neg] at hInv
    dsimp only [A]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hInv hB
  have hDeriv (n : ℤ) (p : Coord du ds) :
      fderiv ℝ (S.h n) p = fderiv ℝ (C.fext (intOrbit T x n)) p - C.lin (intOrbit T x n) := by
    rw [show S.h n = _ from funext (hS n)]
    exact (((C.contDiff_fext _).differentiable one_ne_zero p).hasFDerivAt.sub
      (C.lin _).hasFDerivAt).fderiv
  have hHo (n : ℤ) (p q : Coord du ds) :
      ‖fderiv ℝ (S.h n) p - fderiv ℝ (S.h n) q‖ ≤ A n * ‖p - q‖ ^ β := by
    rw [hDeriv, hDeriv, sub_sub_sub_cancel_right]
    exact hFull _ (hReg n) p q
  refine ⟨graphMap r 0, ?_, graphMap_zero r 0, contDiff_graphMap r hC hθ 0,
    graphMap_lipschitz r 0, ?_⟩
  · have hGraph := chartUnstableAtRate_eq_system (C := C) x hF 0 (lam / 2)
    change C.chartUnstable x = S.unstableSet r.γ 0 at hGraph
    rw [hGraph]
    ext p
    exact S.mem_unstableSet_iff r 0 p
  · intro p q
    have h := holder_fderiv_graphMap_of_tempered r
      (fun j => (hC j).differentiable one_ne_zero) hθ hA hβ (Real.exp_pos _).le hStep hHo
      (by rwa [hTheta, hLam]) 0 p q
    simpa only [hLam, hTheta, A, H, intOrbit, zpow_zero, Equiv.Perm.one_apply, mul_assoc] using h

end RenormalisationCLT.Pesin.Maldonado
