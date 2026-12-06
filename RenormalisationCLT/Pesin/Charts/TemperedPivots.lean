import RenormalisationCLT.Pesin.Charts.PivotBounds
import RenormalisationCLT.Pesin.Charts.PivotSelection
import RenormalisationCLT.Pesin.Charts.TemperedClearance

/-! Tempered stability of the selected pivot for the invariant splitting. -/

open Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {X : Type*} [MeasurableSpace X] {d : ℕ} {μ : Measure X} [IsFiniteMeasure μ]
  {P : X → Matrix (Fin d) (Fin d) ℝ}

private theorem measurable_splitColumns_det (hP : Measurable P) (b : Fin d → Bool) :
    Measurable (fun x => |(splitColumns (P x) b).det|) := by
  apply continuous_abs.measurable.comp
  apply continuous_id.matrix_det.measurable.comp
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun x => splitColumns (P x) b i j)
  rw [show (fun x => splitColumns (P x) b i j) =
    (fun x => if b j then P x i j else (1 - P x) i j) from funext (fun x => splitColumns_apply _ _ _ _)]
  by_cases hb : b j = true
  · rw [show (fun x => if b j then P x i j else (1 - P x) i j) = fun x => P x i j from
      funext (fun x => ite_eq_left hb)]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hP)
  · rw [show (fun x => if b j then P x i j else (1 - P x) i j) = fun x => (1 - P x) i j from
      funext (fun x => ite_eq_right hb)]
    exact measurable_const.sub ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hP))

/-- There is a choice of a uniformly nonsingular pivot at each point. On an
invariant conull set, the allowed perturbation in the score has a tempered
reciprocal. -/
theorem exists_tempered_pivot_selection (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ)
    (hP : Measurable P) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (pick : X → Fin d → Bool) (R : Set X) (K : X → ℝ),
      (∀ x, (1 / 2 : ℝ) ^ d / 4 < |(splitColumns (P x) (pick x)).det|) ∧
      MeasurableSet R ∧ μ Rᶜ = 0 ∧ (∀ x, T x ∈ R ↔ x ∈ R) ∧ Measurable K ∧
      (∀ x, 1 ≤ K x) ∧ (∀ x, K (T x) ≤ Real.exp σ * K x) ∧
      (∀ x, K (T.symm x) ≤ Real.exp σ * K x) ∧
      ∀ x ∈ R, ∀ y, ∀ L ≥ (0 : ℝ), ‖P x‖ ≤ L → ‖P y‖ ≤ L →
        (d.factorial * d * (1 + L) ^ d) * ‖P y - P x‖ < (K x)⁻¹ → pick y = pick x := by
  classical
  let n := Fintype.card (Fin d → Bool)
  let e : (Fin d → Bool) ≃ Fin n := Fintype.equivFin _
  have : Nonempty (Fin n) := ⟨e (fun _ => false)⟩
  let w (j : Fin n) (x : X) := |(splitColumns (P x) (e.symm j)).det|
  let b := (1 / 2 : ℝ) ^ d
  have hb : 0 < b := by positivity
  have hcover (x : X) : ∃ j : Fin n, b / 2 ≤ w j x := by
    obtain ⟨v, hv⟩ := exists_det_splitColumns_ge (P x)
    refine ⟨e v, ?_⟩
    change b ≤ _ at hv
    dsimp only [w]
    rw [e.symm_apply_apply]
    exact (show b / 2 ≤ b by linarith).trans hv
  obtain ⟨r, p, q, C, hr, _, hp, hq, hC, hTail, hStable⟩ :=
    exists_pivot_selection μ w (fun j => measurable_splitColumns_det hP _) (by linarith) hcover
      (a := b / 4)
  obtain ⟨R, K, hR, hμR, hRT, hKm, hK, hKT, hKS, hInv⟩ :=
    exists_tempered_clearance T hT hq hC hσ hTail
  refine ⟨fun x => e.symm (p x), R, K, fun x => (hr (p x)).1.trans (hp x), hR, hμR,
    hRT, hKm, hK, hKT, hKS, ?_⟩
  intro x hx y L hL hxL hyL hDist
  apply congrArg e.symm (hStable x y ?_)
  intro j
  exact ((abs_abs_sub_abs_le_abs_sub _ _).trans
    (abs_det_splitColumns_sub_le (P y) (P x) (e.symm j) hL hyL hxL)).trans_lt
      (hDist.trans_le (hInv x hx))

end RenormalisationCLT.PesinCharts
