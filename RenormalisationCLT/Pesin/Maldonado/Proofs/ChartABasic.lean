import RenormalisationCLT.Pesin.Maldonado.Basic

/-!
# Common helpers for the chart-level proofs (a6)–(a9)
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

namespace ChartA

theorem exp_le_one_add_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  rcases h0.eq_or_lt with rfl | hpos
  · simp
  have h := Real.exp_bound_div_one_sub_of_interval' hpos (by linarith)
  refine h.le.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

variable {du ds : ℕ}

theorem norm_coord (p : Coord du ds) : ‖p‖ = max ‖p.1‖ ‖p.2‖ := Prod.norm_def p


@[simp] theorem norm_inl (a : Eu du) : ‖((a, 0) : Coord du ds)‖ = ‖a‖ := by
  simp

@[simp] theorem norm_inr (b : Eu ds) : ‖((0, b) : Coord du ds)‖ = ‖b‖ := by
  simp

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
variable {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} (C : LyapunovCharts T μ lam δ du ds)

theorem lin_apply (x : M) (p : Coord du ds) :
    C.lin x p = ((C.lin x (p.1, 0)).1, (C.lin x (0, p.2)).2) := by
  have hp : p = (p.1, 0) + (0, p.2) := by simp
  conv_lhs => rw [hp, map_add]
  ext <;> simp [C.lin_inl_snd, C.lin_inr_fst]

theorem lin_fst (x : M) (p : Coord du ds) : (C.lin x p).1 = (C.lin x (p.1, 0)).1 := by
  rw [lin_apply C x p]

theorem lin_snd (x : M) (p : Coord du ds) : (C.lin x p).2 = (C.lin x (0, p.2)).2 := by
  rw [lin_apply C x p]

/-- The perturbation estimate `Lip(f̃_x - D₀f̃_x) ≤ δ`. -/
theorem pert_le (hδ : 0 ≤ δ) {x : M} (hx : x ∈ C.reg) (z₁ z₂ : Coord du ds) :
    ‖(C.fext x z₁ - C.fext x z₂) - C.lin x (z₁ - z₂)‖ ≤ δ * ‖z₁ - z₂‖ := by
  have h := (C.lipschitz_pert x hx).dist_le_mul z₁ z₂
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hδ] at h
  convert h using 2
  rw [map_sub]; abel

theorem fderiv_sub_lin_le_one (hδ : 0 ≤ δ) {x : M} (hx : x ∈ C.reg) (z : Coord du ds) :
    ‖fderiv ℝ (C.fext x) z - C.lin x‖ ≤ δ := by
  have hd : DifferentiableAt ℝ (C.fext x) z :=
    ((C.contDiff_fext x).differentiable one_ne_zero) z
  have h1 : fderiv ℝ (fun p => C.fext x p - C.lin x p) z = fderiv ℝ (C.fext x) z - C.lin x := by
    exact ((hd.hasFDerivAt).sub (C.lin x).hasFDerivAt).fderiv
  rw [← h1]
  have := norm_fderiv_le_of_lipschitz ℝ (C.lipschitz_pert x hx) (x₀ := z)
  rwa [Real.coe_toNNReal _ hδ] at this

theorem fderiv_sub_lin_le (hδ : 0 ≤ δ) {x : M} (hx : x ∈ C.reg) (z : Coord du ds) :
    ‖fderiv ℝ (C.fext x) z - C.lin x‖ ≤ δ * min 1 (‖z‖ ^ C.α₂) := by
  rcases le_total 1 (‖z‖ ^ C.α₂) with h | h
  · rw [min_eq_left h, mul_one]; exact fderiv_sub_lin_le_one C hδ hx z
  · rw [min_eq_right h]
    have := C.holder_fderiv x hx z 0
    rwa [C.fderiv_fext_zero, sub_zero] at this

theorem fderiv_sub_fderiv_le {x : M} (hx : x ∈ C.reg) (z₁ z₂ : Coord du ds) :
    ‖fderiv ℝ (C.fext x) z₁ - fderiv ℝ (C.fext x) z₂‖ ≤ δ * ‖z₁ - z₂‖ ^ C.α₂ :=
  C.holder_fderiv x hx z₁ z₂

end ChartA

end RenormalisationCLT.Pesin.Maldonado
