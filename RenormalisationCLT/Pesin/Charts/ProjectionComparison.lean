import Mathlib.Analysis.Normed.Operator.Basic

/-! Comparing invariant projections using forward and backward orbit segments. -/

namespace RenormalisationCLT.PesinCharts

open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bounds on forward and backward iterates restricted to the two subspaces
give a comparison of the projections through the differences of the full iterates. -/
theorem norm_sub_projection_le (P Q F₁ F₂ B₁ B₂ : V →L[ℝ] V)
    (hQ : ∀ v, Q (Q v) = Q v) {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf₁ : ∀ v, ‖P v‖ ≤ a * ‖F₁ v‖)
    (hf₂ : ∀ v, Q v = 0 → ‖F₂ v‖ ≤ b * ‖v‖)
    (hb₁ : ∀ v, ‖v - P v‖ ≤ c * ‖B₁ v‖)
    (hb₂ : ∀ v, Q v = v → ‖B₂ v‖ ≤ d * ‖v‖) :
    ‖P - Q‖ ≤ a * (‖F₁ - F₂‖ + b) * ‖ContinuousLinearMap.id ℝ V - Q‖ +
      c * (‖B₁ - B₂‖ + d) * ‖Q‖ := by
  apply (P - Q).opNorm_le_bound (by positivity)
  intro v
  let w := v - Q v
  let u := Q v
  have hw : Q w = 0 := by dsimp [w]; rw [map_sub, hQ, sub_self]
  have hu : Q u = u := hQ _
  have hFw : ‖F₁ w‖ ≤ (‖F₁ - F₂‖ + b) * ‖w‖ := by
    calc
      ‖F₁ w‖ = ‖(F₁ - F₂) w + F₂ w‖ := by rw [sub_apply, sub_add_cancel]
      _ ≤ ‖(F₁ - F₂) w‖ + ‖F₂ w‖ := norm_add_le _ _
      _ ≤ ‖F₁ - F₂‖ * ‖w‖ + b * ‖w‖ := add_le_add ((F₁ - F₂).le_opNorm w) (hf₂ w hw)
      _ = _ := by rw [add_mul]
  have hBu : ‖B₁ u‖ ≤ (‖B₁ - B₂‖ + d) * ‖u‖ := by
    calc
      ‖B₁ u‖ = ‖(B₁ - B₂) u + B₂ u‖ := by rw [sub_apply, sub_add_cancel]
      _ ≤ ‖(B₁ - B₂) u‖ + ‖B₂ u‖ := norm_add_le _ _
      _ ≤ ‖B₁ - B₂‖ * ‖u‖ + d * ‖u‖ := add_le_add ((B₁ - B₂).le_opNorm u) (hb₂ u hu)
      _ = _ := by rw [add_mul]
  have hsplit : (P - Q) v = P w - (u - P u) := by
    dsimp [w, u]
    rw [sub_apply, map_sub]
    abel
  have hwv : ‖w‖ ≤ ‖ContinuousLinearMap.id ℝ V - Q‖ * ‖v‖ :=
    ((ContinuousLinearMap.id ℝ V) - Q).le_opNorm _
  have huv : ‖u‖ ≤ ‖Q‖ * ‖v‖ := Q.le_opNorm _
  have ha' : 0 ≤ a * (‖F₁ - F₂‖ + b) := by positivity
  have hc' : 0 ≤ c * (‖B₁ - B₂‖ + d) := by positivity
  calc
    ‖(P - Q) v‖ = ‖P w - (u - P u)‖ := by rw [hsplit]
    _ ≤ ‖P w‖ + ‖u - P u‖ := norm_sub_le _ _
    _ ≤ a * ((‖F₁ - F₂‖ + b) * ‖w‖) + c * ((‖B₁ - B₂‖ + d) * ‖u‖) :=
      add_le_add ((hf₁ w).trans (mul_le_mul_of_nonneg_left hFw ha))
        ((hb₁ u).trans (mul_le_mul_of_nonneg_left hBu hc))
    _ ≤ a * (‖F₁ - F₂‖ + b) * (‖ContinuousLinearMap.id ℝ V - Q‖ * ‖v‖) +
        c * (‖B₁ - B₂‖ + d) * (‖Q‖ * ‖v‖) := by
      rw [← mul_assoc, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hwv ha') (mul_le_mul_of_nonneg_left huv hc')
    _ = _ := by ring

end RenormalisationCLT.PesinCharts
