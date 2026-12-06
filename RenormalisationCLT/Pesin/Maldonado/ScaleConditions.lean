import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Numerical scale conditions for the two good-box constructions. -/

open Filter
open scoped Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

/-- Maldonado's `a_n ≪ b_n`: `a_n / b_n → 0`. -/
def SmallO (a b : ℕ → ℝ) : Prop :=
  Tendsto (fun n => a n / b n) atTop (𝓝 0)

/-- The scale conditions `ξ_n^{1+γ} ≪ l_n ≪ r_n ≪ ξ_n`, with positive sequences. -/
def BoxScales (γ : ℝ) (l r ξ : ℕ → ℝ) : Prop :=
  (∀ n, 0 < l n ∧ 0 < r n ∧ 0 < ξ n) ∧ Tendsto ξ atTop (𝓝 0) ∧
    SmallO (fun n => ξ n ^ (1 + γ)) l ∧ SmallO l r ∧ SmallO r ξ

/-- The exponent `100^{100}` of `δ = ε^{100^{100}}`. -/
def bigN : ℕ := 100 ^ 100

theorem bigN_pos : 0 < bigN := by unfold bigN; positivity

/-- Maldonado's precision `δ = ε^{100^{100}}`. -/
def deltaOf (ε : ℝ) : ℝ := ε ^ bigN

/-- The scale conditions for two families of boxes and the intervening
fake centre-stable foliation. -/
def FakeCSScales (β₀ γ δ : ℝ) (d : ℕ) (l r ξ lb rb ξb : ℕ → ℝ) : Prop :=
  BoxScales γ l r ξ ∧ BoxScales γ lb rb ξb ∧
  SmallO (fun n => Real.exp (-(β₀ * n))) (fun n => r n ^ (4 * d) * l n ^ 2) ∧
  SmallO (fun n => r n ^ (4 * d) * l n ^ 2) (fun n => ξ n ^ (1 + γ)) ∧
  SmallO ξ (fun n => Real.exp (2 * Real.sqrt δ * n) * ξ n) ∧
  SmallO (fun n => Real.exp (2 * Real.sqrt δ * n) * ξ n) (fun n => ξb n ^ (1 + γ)) ∧
  SmallO ξb (fun n => Real.exp (-(δ * n)))

end RenormalisationCLT.Pesin.Maldonado
