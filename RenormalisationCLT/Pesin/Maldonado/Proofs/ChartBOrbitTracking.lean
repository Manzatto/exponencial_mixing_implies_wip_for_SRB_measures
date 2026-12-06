import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBTracking
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBUnstableDynamics

/-! Finite backward tracking of two plaques in one sequence of Lyapunov charts. -/

open Set Filter Metric MeasureTheory Topology Bundle
open scoped NNReal ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

/-- A radius lower bound on the initial block gives an upper bound on the
inverse radius at every point of its backward orbit. -/
theorem inv_rad_symm_iterate_le {τ : ℝ} (hτ : 0 < τ) {x : M} (hx : x ∈ C.pesinSet τ) (i : ℕ) :
    (C.rad ((⇑T.symm)^[i] x))⁻¹ ≤ τ⁻¹ * Real.exp (δ * i) := by
  have hb : Real.exp (-δ * i) * τ ≤ C.rad ((⇑T.symm)^[i] x) :=
    (mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos _).le).trans (C.rad_symm_iterate_lower hx.1 i)
  refine (inv_anti₀ (mul_pos (Real.exp_pos _) hτ) hb).trans_eq ?_
  rw [mul_inv, mul_comm, ← Real.exp_neg, neg_mul, neg_neg]

/-- Exponential contraction of the source graph preserves a fixed margin
inside all backward chart balls. -/
theorem norm_bwd_le_three_quarters_rad {τ γ : ℝ} (hτ : 0 < τ) (hγ : δ ≤ γ)
    {x : M} (hx : x ∈ C.pesinSet τ) {z : Coord du ds} (hz : ‖z‖ ≤ 5 * τ / 7)
    (hdecay : ∀ i : ℕ, ‖C.bwd x i z‖ ≤ ‖z‖ * Real.exp (-γ * i)) (i : ℕ) :
    ‖C.bwd x i z‖ ≤ 3 / 4 * C.rad ((⇑T.symm)^[i] x) := by
  have hExp : Real.exp (-γ * (i : ℝ)) ≤ Real.exp (-δ * i) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg i))
  calc
    _ ≤ ‖z‖ * Real.exp (-γ * i) := hdecay i
    _ ≤ (5 * τ / 7) * Real.exp (-δ * i) :=
      mul_le_mul hz hExp (Real.exp_pos _).le (by positivity)
    _ = (5 / 7) * (Real.exp (-δ * i) * τ) := by ring
    _ ≤ (3 / 4) * (Real.exp (-δ * i) * C.rad x) :=
      mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos _).le)
        (by positivity) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (C.rad_symm_iterate_lower hx.1 i) (by norm_num)

section Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [hRiem : IsRiemannianManifold I M]

include hRiem in
/-- At a controlled finite horizon, the second backward orbit can be read
in all the charts of the first orbit. The bound includes the increase of
inverse chart radii. -/
theorem nearby_backward_orbit_in_chart {τ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ)
    {x : M} (hx : x ∈ C.pesinSet τ) {w w' : M} {G : ℝ≥0}
    (hG : 1 ≤ G) (hLip : LipschitzWith G T.symm) {p : ℕ → Coord du ds}
    (hp : ∀ i, ‖p i‖ ≤ 3 / 4 * C.rad ((⇑T.symm)^[i] x))
    (hOrbit : ∀ i, C.chart ((⇑T.symm)^[i] x) (p i) = (⇑T.symm)^[i] w)
    {N : ℕ} (hNear : 4 * τ⁻¹ ^ 2 * ((G : ℝ) * Real.exp (2 * δ)) ^ N * dist w w' < 1)
    (i : ℕ) (hi : i ≤ N) :
    ∃ q ∈ ball (0 : Coord du ds) (C.rad ((⇑T.symm)^[i] x)),
      C.chart ((⇑T.symm)^[i] x) q = (⇑T.symm)^[i] w' ∧
      ‖q - p i‖ ≤ τ⁻¹ * ((G : ℝ) * Real.exp δ) ^ i * dist w w' := by
  let xᵢ := (⇑T.symm)^[i] x
  have hxᵢ : xᵢ ∈ C.reg := C.symm_iterate_mem_reg hx.1 i
  have hr := C.rad_pos _ hxᵢ
  have hGi : 1 ≤ (G : ℝ) * Real.exp (2 * δ) := by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hG) (Real.one_le_exp (by positivity))
  have hNearᵢ : 4 * τ⁻¹ ^ 2 * ((G : ℝ) * Real.exp (2 * δ)) ^ i * dist w w' < 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hGi hi) (by positivity))
      dist_nonneg).trans_lt hNear
  have hLipᵢ : dist ((⇑T.symm)^[i] w) ((⇑T.symm)^[i] w') ≤ (G : ℝ) ^ i * dist w w' := by
    simpa only [NNReal.coe_pow] using (hLip.iterate i).dist_le_mul w w'
  have hGap : (G : ℝ) ^ i * dist w w' < (C.rad xᵢ) ^ 2 / 4 := by
    have hR : Real.exp (-δ * i) * τ ≤ C.rad xᵢ :=
      (mul_le_mul_of_nonneg_left hx.2 (Real.exp_pos _).le).trans (C.rad_symm_iterate_lower hx.1 i)
    have hSq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hτ.le) hR 2
    have hExp : Real.exp (2 * δ) ^ i * Real.exp (-δ * i) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul (2 * δ) i, ← Real.exp_nat_mul (-δ * i) 2,
        ← Real.exp_add, ← Real.exp_zero]
      congr 1
      norm_num
      ring
    have hτInv : τ⁻¹ ^ 2 * τ ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hτ.ne', one_pow]
    have hMultiply := mul_lt_mul_of_pos_right hNearᵢ
      (div_pos (sq_pos_of_pos (mul_pos (Real.exp_pos (-δ * (i : ℝ))) hτ)) (by norm_num : (0 : ℝ) < 4))
    refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right hSq (by norm_num))
    have hEq : (4 * τ⁻¹ ^ 2 * ((G : ℝ) * Real.exp (2 * δ)) ^ i * dist w w') *
        ((Real.exp (-δ * i) * τ) ^ 2 / 4) = (G : ℝ) ^ i * dist w w' := by
      simp only [mul_pow]
      calc
        _ = (G : ℝ) ^ i * dist w w' *
            (Real.exp (2 * δ) ^ i * Real.exp (-δ * ↑i) ^ 2) * (τ⁻¹ ^ 2 * τ ^ 2) := by ring
        _ = _ := by rw [hExp, hτInv, mul_one, mul_one]
    rwa [hEq, one_mul] at hMultiply
  have hBall : (⇑T.symm)^[i] w' ∈ ball (C.chart xᵢ (p i)) (C.rad xᵢ ^ 2 / 4) := by
    rw [mem_ball, hOrbit i, dist_comm]
    exact hLipᵢ.trans_lt hGap
  obtain ⟨q, hq, hqE⟩ := ball_subset_chart_image_of_interior (I := I) C hxᵢ (hp i) hBall
  have hpB : p i ∈ ball (0 : Coord du ds) (C.rad xᵢ) :=
    mem_ball_zero_iff.mpr ((hp i).trans_lt (by linarith))
  refine ⟨q, hq, hqE, ?_⟩
  have hdist := C.dist_le_chart _ hxᵢ q hq (p i) hpB
  rw [dist_eq_norm q, hqE, hOrbit i, dist_comm] at hdist
  refine hdist.trans ?_
  calc
    _ ≤ (τ⁻¹ * Real.exp (δ * i)) * ((G : ℝ) ^ i * dist w w') :=
      mul_le_mul (inv_rad_symm_iterate_le C hτ hx i) hLipᵢ dist_nonneg (by positivity)
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul, mul_comm δ (i : ℝ)]; ring

end Riemannian

end RenormalisationCLT.Pesin.Maldonado
