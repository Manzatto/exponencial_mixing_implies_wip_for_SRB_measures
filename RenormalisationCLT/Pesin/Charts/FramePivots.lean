import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform pivot bound for choosing bases of two complementary summands. -/

open Matrix Finset

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {d : ℕ}

private def partialSplitColumns (P : Matrix (Fin d) (Fin d) ℝ) (s : Finset (Fin d))
    (b : Fin d → Bool) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => if j ∈ s then (if b j then P i j else (1 - P) i j) else (1 : Matrix _ _ ℝ) i j

/-- In each column, choose the projection onto one of the two complementary summands. -/
def splitColumns (P : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → Bool) :
    Matrix (Fin d) (Fin d) ℝ := partialSplitColumns P Finset.univ b

@[simp]
theorem splitColumns_apply (P : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → Bool) (i j : Fin d) :
    splitColumns P b i j = if b j then P i j else (1 - P) i j := by
  simp [splitColumns, partialSplitColumns]

private theorem partialSplitColumns_insert (P : Matrix (Fin d) (Fin d) ℝ) {s : Finset (Fin d)}
    {j : Fin d} (_hj : j ∉ s) (b : Fin d → Bool) (v : Bool) :
    partialSplitColumns P (insert j s) (Function.update b j v) =
      (partialSplitColumns P s b).updateCol j (fun i => if v then P i j else (1 - P) i j) := by
  ext i p
  by_cases hp : p = j
  · subst p
    simp [partialSplitColumns, updateCol]
  · simp [partialSplitColumns, updateCol, hp]

/-- There is a choice of columns with determinant bounded away from zero.
At each step the old determinant is the sum of the two possible new ones. -/
theorem exists_det_splitColumns_ge (P : Matrix (Fin d) (Fin d) ℝ) :
    ∃ b : Fin d → Bool, (1 / 2 : ℝ) ^ d ≤ |(splitColumns P b).det| := by
  classical
  have h : ∀ s : Finset (Fin d), ∃ b : Fin d → Bool,
      (1 / 2 : ℝ) ^ s.card ≤ |(partialSplitColumns P s b).det| := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => false, ?_⟩
      rw [show partialSplitColumns P ∅ (fun _ => false) = 1 by ext; simp [partialSplitColumns]]
      simp
    | @insert j s hj ih =>
      obtain ⟨b, hb⟩ := ih
      let A := partialSplitColumns P s b
      let f : Fin d → ℝ := fun i => P i j
      let g : Fin d → ℝ := fun i => (1 - P) i j
      have hfg : A.updateCol j (f + g) = A := by
        ext i p
        by_cases hp : p = j
        · subst p
          simp [f, g, A, updateCol, partialSplitColumns, hj]
        · simp [updateCol, hp]
      have hdet : A.det = (A.updateCol j f).det + (A.updateCol j g).det := by
        rw [← Matrix.det_updateCol_add, hfg]
      have hcard : (1 / 2 : ℝ) ^ (insert j s).card = (1 / 2 : ℝ) ^ s.card / 2 := by
        rw [Finset.card_insert_of_notMem hj, pow_succ]
        simp only [div_eq_mul_inv, one_mul]
      have hsum := abs_add_le (A.updateCol j f).det (A.updateCol j g).det
      rw [← hdet] at hsum
      by_cases hF : (1 / 2 : ℝ) ^ s.card / 2 ≤ |(A.updateCol j f).det|
      · refine ⟨Function.update b j true, ?_⟩
        rw [hcard, partialSplitColumns_insert P hj b true]
        exact hF
      · refine ⟨Function.update b j false, ?_⟩
        rw [hcard, partialSplitColumns_insert P hj b false]
        change (1 / 2 : ℝ) ^ s.card / 2 ≤ |(A.updateCol j g).det|
        change (1 / 2 : ℝ) ^ s.card ≤ |A.det| at hb
        linarith [lt_of_not_ge hF]
  simpa only [Finset.card_univ, Fintype.card_fin, splitColumns] using h Finset.univ

end RenormalisationCLT.PesinCharts
