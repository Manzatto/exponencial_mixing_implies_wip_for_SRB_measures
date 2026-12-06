import RenormalisationCLT.Pesin.Charts.LinearData

/-! Changing the regular carrier, comparison function, or adapted basis. -/

open Set MeasureTheory

noncomputable section

namespace RenormalisationCLT.PesinCharts.LyapunovLinearData

variable {X : Type*} [MeasurableSpace X] {d du ds : ℕ} {T : X ≃ᵐ X} {μ : Measure X}
  {A : X → Matrix (Fin d) (Fin d) ℝ} {lam ε : ℝ} (D : LyapunovLinearData T μ A lam ε du ds)

private abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- A smaller invariant conull set and a larger tempered comparison preserve
the adapted linear data. -/
def restrict (R : Set X) (hR : R ⊆ D.reg) (hRm : MeasurableSet R) (hμR : μ Rᶜ = 0)
    (hRT : ∀ x, T x ∈ R ↔ x ∈ R) (K : X → ℝ) (hKm : Measurable K) (hK : ∀ x, D.K x ≤ K x)
    (hKT : ∀ x, K (T x) ≤ Real.exp ε * K x)
    (hKS : ∀ x, K (T.symm x) ≤ Real.exp ε * K x) : LyapunovLinearData T μ A lam ε du ds :=
  let lift (x : R) : D.reg := ⟨x, hR x.property⟩
  { reg := R
    measurableSet_reg := hRm
    measure_reg_compl := hμR
    apply_mem_reg_iff := hRT
    K := K
    measurable_K := hKm
    one_le_K := fun x => (D.one_le_K x).trans (hK x)
    K_apply_le := hKT
    K_symm_apply_le := hKS
    projection := D.projection
    measurable_projection := D.measurable_projection
    projection_idem := fun x hx => D.projection_idem x (hR hx)
    projection_comm := fun x hx => D.projection_comm x (hR hx)
    lyapEstimates := fun x hx => (D.lyapEstimates x (hR hx)).mono (hK x)
    finerLyapEstimates := fun x hx => (D.finerLyapEstimates x (hR hx)).mono (hK x)
    frame := fun x => D.frame (lift x)
    frame_eq_of_unstable := fun x => D.frame_eq_of_unstable (lift x)
    frame_zero_of_cs := fun x => D.frame_zero_of_cs (lift x)
    frame_lyapNorm := fun x => D.frame_lyapNorm (lift x)
    norm_frame_le := fun x => D.norm_frame_le (lift x)
    norm_frame_symm_le := fun x => (D.norm_frame_symm_le (lift x)).trans (hK x)
    step := fun x => D.step (lift x)
    step_eq := fun x => D.step_eq (lift x)
    step_expand := fun x => D.step_expand (lift x)
    step_contract := fun x => D.step_contract (lift x)
    norm_step_le := fun x => D.norm_step_le (lift x)
    norm_step_symm_le := fun x => D.norm_step_symm_le (lift x) }

/-- An orthonormal basis of the same Lyapunov norm on the two summands can
replace the original frame, with the same operator bounds on the steps. -/
def withFrame (hA : ∀ x, (A x).det ≠ 0)
    (Q : D.reg → (Eu du × Eu ds) ≃L[ℝ] Eu d)
    (hU : ∀ (x : D.reg) u, act (D.projection x) (Q x (u, 0)) = Q x (u, 0))
    (hS : ∀ (x : D.reg) s, act (D.projection x) (Q x (0, s)) = 0)
    (hQ : ∀ (x : D.reg) z, lyapNorm A D.projection T (lam - ε) ε x (Q x z) =
      Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) : LyapunovLinearData T μ A lam ε du ds := by
  classical
  let next (x : D.reg) : D.reg := ⟨T x, (D.apply_mem_reg_iff x).mpr x.property⟩
  have hSteps (x : D.reg) := exists_adapted_step (Q x) (Q (next x)) (hA x)
    (D.projection_comm x x.property) (D.lyapEstimates x x.property).1
    (D.lyapEstimates (next x) (next x).property).1
    (hU x) (hS x) (hU (next x)) (hS (next x)) (hQ x) (hQ (next x))
  choose L hL hExpand hContract hNorm hNormInv using hSteps
  have hQNorm (x : D.reg) := norm_adapted_frame_le (Q x) (hQ x)
    (D.lyapEstimates x x.property).2.1 (D.lyapEstimates x x.property).2.2.1 (zero_le_one.trans (D.one_le_K x))
  exact { D with
    frame := Q
    frame_eq_of_unstable := hU
    frame_zero_of_cs := hS
    frame_lyapNorm := hQ
    norm_frame_le := fun x => (hQNorm x).1
    norm_frame_symm_le := fun x => (hQNorm x).2
    step := L
    step_eq := hL
    step_expand := hExpand
    step_contract := hContract
    norm_step_le := hNorm
    norm_step_symm_le := hNormInv }

end RenormalisationCLT.PesinCharts.LyapunovLinearData
