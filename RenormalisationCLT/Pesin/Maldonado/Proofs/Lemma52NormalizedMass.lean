import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Mass
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesProduct

/-! Compare the mass of a refined cell with the conditional mass of its complete crossings. -/

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

private theorem approxMul_ofReal {x y : ℝ≥0∞} {u : ℝ}
    (hu : 0 ≤ u) (hx : x ≠ ∞) (hy : y ≠ ∞)
    (h : x.toReal ≤ u * y.toReal ∧ y.toReal ≤ u * x.toReal) :
    ApproxMul u x y := by
  constructor
  · simpa only [ENNReal.ofReal_toReal hx, ENNReal.ofReal_mul hu, ENNReal.ofReal_toReal hy] using
      ENNReal.ofReal_le_ofReal h.1
  · simpa only [ENNReal.ofReal_toReal hy, ENNReal.ofReal_mul hu, ENNReal.ofReal_toReal hx] using
      ENNReal.ofReal_le_ofReal h.2

/-- The coarse mass comparison and the conditional product estimate imply
the required comparison on a fine cell. Small individual cell masses do
not affect the factors. -/
theorem lemma52_normalized_mass_comparison
    {p t a b : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) (ht : t ≤ 1 / 128)
    (ha : 0 ≤ a) (hat : a ≤ t) (hb : 0 ≤ b)
    {x y P V : ℝ≥0∞} (_hx : x ≠ ∞) (hy : y ≠ ∞) (hP₀ : P ≠ 0)
    (hPtop : P ≠ ∞) (hV : V ≠ ∞)
    (hP : (1 - a) * b ≤ P.toReal ∧ P.toReal ≤ b)
    (hCoarse : ((1 + p)⁻¹ - t) * b ≤ V.toReal ∧ V.toReal ≤ (1 + p) * b)
    (hFine : ApproxMul (1 + a) x ((y / P) * V)) :
    ApproxMul (1 + 8 * t) x y := by
  have ht₀ : 0 ≤ t := ha.trans hat
  have hR := ENNReal.toReal_pos hP₀ hPtop
  have hp₁ : 0 < 1 + p := by positivity
  have hinv : 1 - p ≤ (1 + p)⁻¹ := by
    rw [← one_div, le_div_iff₀ hp₁]
    nlinarith only [sq_nonneg p]
  have hL : (1 - 2 * t) * b ≤ V.toReal := by
    exact (mul_le_mul_of_nonneg_right (by linarith only [hinv, hpt]) hb).trans hCoarse.1
  have hU : V.toReal ≤ (1 + t) * b :=
    hCoarse.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hpt]) hb)
  have h1 : (1 + t) ≤ (1 + 4 * t) * (1 - a) := by
    have hs : t ^ 2 ≤ t / 128 := by nlinarith only [mul_le_mul_of_nonneg_left ht ht₀]
    have hIn : (1 + 4 * t) * (1 - t) ≤ (1 + 4 * t) * (1 - a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hat 1) (by positivity)
    exact (show 1 + t ≤ (1 + 4 * t) * (1 - t) by nlinarith only [hs, ht₀]).trans hIn
  have h2 : 1 ≤ (1 + 4 * t) * (1 - 2 * t) := by
    nlinarith only [mul_le_mul_of_nonneg_left ht ht₀, ht₀]
  have hVU : V.toReal ≤ (1 + 4 * t) * P.toReal := calc
    _ ≤ (1 + t) * b := hU
    _ ≤ ((1 + 4 * t) * (1 - a)) * b := mul_le_mul_of_nonneg_right h1 hb
    _ = (1 + 4 * t) * ((1 - a) * b) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hP.1 (by positivity)
  have hVL : P.toReal ≤ (1 + 4 * t) * V.toReal := calc
    _ ≤ b := hP.2
    _ = 1 * b := (one_mul _).symm
    _ ≤ ((1 + 4 * t) * (1 - 2 * t)) * b := mul_le_mul_of_nonneg_right h2 hb
    _ = (1 + 4 * t) * ((1 - 2 * t) * b) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
  have hPos : 0 ≤ 1 + 4 * t := by positivity
  have hY' : (y / P) * V ≠ ∞ := ENNReal.mul_ne_top (ENNReal.div_ne_top hy hP₀) hV
  have hNormalized : ApproxMul (1 + 4 * t) ((y / P) * V) y := by
    refine approxMul_ofReal hPos hY' hy ⟨?_, ?_⟩ <;>
      simp only [ENNReal.toReal_mul, ENNReal.toReal_div]
    · rw [div_mul_eq_mul_div, div_le_iff₀ hR]
      calc
        _ ≤ y.toReal * ((1 + 4 * t) * P.toReal) := mul_le_mul_of_nonneg_left hVU ENNReal.toReal_nonneg
        _ = _ := by ring
    · rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hR]
      calc
        _ ≤ y.toReal * ((1 + 4 * t) * V.toReal) := mul_le_mul_of_nonneg_left hVL ENNReal.toReal_nonneg
        _ = _ := by ring
  have hTrans := hFine.trans_factor (by positivity : 0 ≤ 1 + a) hPos hNormalized
  have hFactor : (1 + a) * (1 + 4 * t) ≤ 1 + 8 * t := by
    have hAt := mul_le_mul_of_nonneg_right (add_le_add_left hat 1) hPos
    nlinarith only [hAt, mul_le_mul_of_nonneg_left ht ht₀, ht₀]
  have hFactor' := ENNReal.ofReal_le_ofReal hFactor
  exact ⟨hTrans.1.trans (mul_le_mul_left hFactor' _), hTrans.2.trans (mul_le_mul_left hFactor' _)⟩

end RenormalisationCLT.Pesin.Maldonado
