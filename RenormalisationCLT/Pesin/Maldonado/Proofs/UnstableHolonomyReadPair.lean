import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesPlaqueUniqueness

/-! Reading nearby exact backward orbits in the same chart system. -/

open Set Metric MeasureTheory Bundle
open scoped Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T μ lam δ du ds)

include hRiem in
/-- A second orbit with a uniformly faster backward approach can be read
in the same finite chart sequence as the first orbit. -/
theorem read_finite_backward_orbit_near_interior
    {τ σ D : ℝ} (hτ : 0 < τ) (hD : 0 ≤ D) (hDτ : D < τ ^ 2 / 4) (hσ : 2 * δ ≤ σ)
    {w x y : M} (hw : w ∈ C.pesinSet τ) {n : ℕ} (a : ℕ → Coord du ds)
    (ha : ∀ i ≤ n, ‖a i‖ ≤ 3 / 4 * C.rad ((⇑T.symm)^[i] w))
    (hRead : ∀ i ≤ n, C.chart ((⇑T.symm)^[i] w) (a i) = (⇑T.symm)^[i] x)
    (hNear : ∀ i ≤ n, dist ((⇑T.symm)^[i] y) ((⇑T.symm)^[i] x) ≤ D * Real.exp (-σ * i)) :
    ∃ b : ℕ → Coord du ds, ∀ i ≤ n, b i ∈ ball 0 (C.rad ((⇑T.symm)^[i] w)) ∧
      C.chart ((⇑T.symm)^[i] w) (b i) = (⇑T.symm)^[i] y ∧
      ‖b i - a i‖ ≤ (τ⁻¹ * D) * Real.exp (-(σ - δ) * i) := by
  have hExist (i : ℕ) (hi : i ≤ n) : ∃ q : Coord du ds,
      q ∈ ball 0 (C.rad ((⇑T.symm)^[i] w)) ∧
        C.chart ((⇑T.symm)^[i] w) q = (⇑T.symm)^[i] y ∧
        ‖q - a i‖ ≤ (τ⁻¹ * D) * Real.exp (-(σ - δ) * i) := by
    let z := (⇑T.symm)^[i] w
    have hz : z ∈ C.reg := C.symm_iterate_mem_reg hw.1 i
    have hr := C.rad_pos _ hz
    have hrτ : τ * Real.exp (-δ * i) ≤ C.rad z := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left hw.2 (Real.exp_pos _).le).trans (C.rad_symm_iterate_lower hw.1 i)
    have hExp : Real.exp (-σ * (i : ℝ)) ≤ Real.exp (-(2 * δ) * i) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hσ) (Nat.cast_nonneg _))
    have hClose : (⇑T.symm)^[i] y ∈ ball (C.chart z (a i)) (C.rad z ^ 2 / 4) := by
      rw [mem_ball, hRead i hi]
      calc
        _ ≤ D * Real.exp (-σ * i) := hNear i hi
        _ ≤ D * Real.exp (-(2 * δ) * i) := mul_le_mul_of_nonneg_left hExp hD
        _ < (τ ^ 2 / 4) * Real.exp (-(2 * δ) * i) := mul_lt_mul_of_pos_right hDτ (Real.exp_pos _)
        _ = (τ * Real.exp (-δ * i)) ^ 2 / 4 := by
          rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
          have he : -(2 * δ) * (i : ℝ) = -δ * i + -δ * i := by ring
          rw [he]
          ring
        _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrτ _) (by norm_num)
    obtain ⟨q, hq, heq⟩ := ball_subset_chart_image_of_interior (I := I) C hz (ha i hi) hClose
    have ha' : a i ∈ ball 0 (C.rad z) := mem_ball_zero_iff.mpr ((ha i hi).trans_lt (by linarith))
    refine ⟨q, hq, heq, ?_⟩
    have hd := C.dist_le_chart _ hz q hq (a i) ha'
    rw [dist_eq_norm q, heq, hRead i hi] at hd
    calc
      _ ≤ (C.rad z)⁻¹ * dist ((⇑T.symm)^[i] y) ((⇑T.symm)^[i] x) := hd
      _ ≤ (τ⁻¹ * Real.exp (δ * i)) * (D * Real.exp (-σ * i)) :=
        mul_le_mul (inv_rad_symm_iterate_le C hτ hw i) (hNear i hi) dist_nonneg (by positivity)
      _ = _ := by
        rw [show (τ⁻¹ * Real.exp (δ * i)) * (D * Real.exp (-σ * i)) =
          (τ⁻¹ * D) * (Real.exp (δ * i) * Real.exp (-σ * i)) by ring, ← Real.exp_add]
        congr 2
        ring
  classical
  let b (i : ℕ) : Coord du ds := if hi : i ≤ n then (hExist i hi).choose else 0
  refine ⟨b, fun i hi => ?_⟩
  simpa only [b, dite_eq_left hi] using (hExist i hi).choose_spec

/-- Finite compatible reads are iterates of the model backward chart maps. -/
theorem bwd_eq_of_finite_read_in_ball {w y : M} (hw : w ∈ C.reg) {n : ℕ} {b : ℕ → Coord du ds}
    (hBall : ∀ i ≤ n, b i ∈ ball 0 (C.rad ((⇑T.symm)^[i] w)))
    (hRead : ∀ i ≤ n, C.chart ((⇑T.symm)^[i] w) (b i) = (⇑T.symm)^[i] y) :
    ∀ i ≤ n, C.bwd w i (b 0) = b i := by
  intro i
  have hStep (k : ℕ) (z : M) : T ((⇑T.symm)^[k + 1] z) = (⇑T.symm)^[k] z := by
    rw [Function.iterate_succ_apply', T.apply_symm_apply]
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hIn := hBall (i + 1) hi
    have hib := (Nat.le_succ i).trans hi
    have h := C.chart_fext _ (C.symm_iterate_mem_reg hw (i + 1)) _ hIn
    rw [hStep i w, hRead (i + 1) hi, hStep i y] at h
    have he := (C.chart ((⇑T.symm)^[i] w)).injOn h.1
      (C.ball_subset_source _ (C.symm_iterate_mem_reg hw i) (hBall i hib)) (h.2.trans (hRead i hib).symm)
    apply (C.fext ((⇑T.symm)^[i + 1] w)).injective
    rw [fext_bwd_succ, ih hib, he]

end RenormalisationCLT.Pesin.Maldonado
