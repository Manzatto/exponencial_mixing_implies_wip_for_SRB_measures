import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Precision
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52E1FromFoliation

/-! Error budgets for the two box selections and the final refinement. -/

open Set

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

set_option maxRecDepth 4096 in
private theorem lemma52_final_error_budget_aux {k : ℕ} (hk : 12 ≤ k) {ε : ℝ} (hε : ε ∈ Ioo 0 (1 / 128 : ℝ)) :
    let p := ε ^ 8
    let e := p / 128
    let t := ε ^ 2 / 128
    let θ := t / 64
    let a := e ^ k
    let s := e ^ (k + k)
    let η := s / 32
    0 < p ∧ p ≤ ε ∧ p ≤ t ∧ p ≤ t ^ 2 ∧
      θ ∈ Ioc 0 1 ∧ 0 < s ∧ s ≤ a ∧ 8 * s < a ∧ a ≤ t ∧ a < 1 ∧ s < 1 / 2 ∧
      a + e ^ 2 + (1 + a) ^ 2 * (1 + η) ^ 2 * θ ≤ t ∧
      e ^ 80 ≤ p ∧ a ≤ 1 / 10 ∧ 10 * a ≤ e ^ 10 := by
  let p := ε ^ 8
  let e := p / 128
  let t := ε ^ 2 / 128
  let θ := t / 64
  let a := e ^ k
  let s := e ^ (k + k)
  let η := s / 32
  have hε₁ : ε ≤ 1 := hε.2.le.trans (by norm_num)
  have hp : 0 < p := pow_pos hε.1 _
  have hpε : p ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.1.le hε₁ (by decide : 1 ≤ 8)
  have ht : 0 < t := by dsimp [t]; positivity [hε.1]
  have ht₁ : t ≤ 1 / 128 := by
    dsimp [t]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hε.1.le hε₁) (by norm_num)
  have hp₂ : p ≤ t ^ 2 := by
    have hε₄ : ε ^ 4 ≤ (1 / 128 : ℝ) ^ 2 :=
      (pow_le_pow_left₀ hε.1.le hε.2.le 4).trans (by norm_num)
    calc
      p = ε ^ 4 * ε ^ 4 := by dsimp [p]; ring
      _ ≤ ε ^ 4 * (1 / 128) ^ 2 := mul_le_mul_of_nonneg_left hε₄ (pow_nonneg hε.1.le _)
      _ = t ^ 2 := by dsimp [t]; ring
  have htOne : 0 ≤ 1 - t := by linarith only [ht₁]
  have hpt : p ≤ t := hp₂.trans (by nlinarith only [mul_nonneg ht.le htOne])
  have he : 0 < e := div_pos hp (by norm_num)
  have het : e ≤ t / 128 := div_le_div_of_nonneg_right hpt (by norm_num)
  have he₁ : e ≤ 1 := by linarith only [het, ht₁]
  have he' : e ≤ 1 / 8 := by linarith only [het, ht₁]
  have ha : 0 < a := pow_pos he k
  have hs : 0 < s := pow_pos he (k + k)
  have hsa : s ≤ a := pow_le_pow_of_le_one he.le he₁ (show k ≤ k + k by omega)
  have he2 : e ^ 2 ≤ e := by
    simpa only [pow_one] using pow_le_pow_of_le_one he.le he₁ (by decide : 1 ≤ 2)
  have hae : a ≤ e := by
    simpa only [pow_one] using pow_le_pow_of_le_one he.le he₁ (show 1 ≤ k by omega)
  have h8 : 8 * s < a := by
    have hEq : s = a * a := by
      dsimp [s, a]
      rw [pow_add]
    rw [hEq, ← mul_assoc]
    have heSmall : 8 * e < 1 := by linarith only [het, ht₁]
    have haSmall : 8 * a < 1 := (mul_le_mul_of_nonneg_left hae (by norm_num)).trans_lt heSmall
    exact (mul_lt_mul_of_pos_right haSmall ha).trans_eq (one_mul a)
  have ha₁ : a ≤ 1 := hae.trans he₁
  have hη₀ : 0 ≤ η := div_nonneg hs.le (by norm_num)
  have hη₁ : η ≤ 1 := (div_le_self hs.le (by norm_num)).trans (hsa.trans ha₁)
  have hθ : θ ∈ Ioc 0 1 := ⟨div_pos ht (by norm_num), by dsimp [θ]; linarith only [ht₁]⟩
  have ha₂ : 1 + a ≤ 2 := by
    simpa only [one_add_one_eq_two] using add_le_add (le_refl (1 : ℝ)) ha₁
  have hη₂ : 1 + η ≤ 2 := by
    simpa only [one_add_one_eq_two] using add_le_add (le_refl (1 : ℝ)) hη₁
  have hLt : (1 + a) ^ 2 * (1 + η) ^ 2 ≤ 16 := by
    calc
      _ ≤ (2 : ℝ) ^ 2 * 2 ^ 2 := mul_le_mul
        (pow_le_pow_left₀ (by positivity) ha₂ _)
        (pow_le_pow_left₀ (by positivity) hη₂ _) (by positivity) (by positivity)
      _ = _ := by norm_num
  have hL := mul_le_mul_of_nonneg_right hLt hθ.1.le
  have hMix : 10 * a ≤ e ^ 10 := by
    calc
      _ ≤ 10 * e ^ 12 := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one he.le he₁ hk) (by norm_num)
      _ = (10 * e ^ 2) * e ^ 10 := by rw [show (12 : ℕ) = 2 + 10 by decide, pow_add]; ring
      _ ≤ 1 * e ^ 10 := mul_le_mul_of_nonneg_right (by nlinarith only [pow_le_pow_left₀ he.le he' 2])
        (pow_nonneg he.le _)
      _ = _ := one_mul _
  have ha₁₀ : a ≤ 1 / 10 := hae.trans (by linarith only [het, ht₁])
  have hsHalf : s < 1 / 2 := hsa.trans_lt (ha₁₀.trans_lt (by norm_num))
  have hat : a ≤ t := hae.trans (het.trans (div_le_self ht.le (by norm_num)))
  refine ⟨hp, hpε, hpt, hp₂, hθ, hs, hsa, h8, hat,
    ha₁₀.trans_lt (by norm_num), hsHalf, ?_, ?_, ha₁₀, hMix⟩
  · change a + e ^ 2 + (1 + a) ^ 2 * (1 + η) ^ 2 * θ ≤ t
    have hθEq : θ = t / 64 := rfl
    generalize a = A at hae hL ⊢
    generalize η = H at hL ⊢
    linarith only [hae, he2, het, hL, ht, hθEq]
  · have he_le : e ≤ p := by dsimp [e]; linarith only [hp]
    have hePow : e ^ 80 ≤ e := by
      simpa only [pow_one] using pow_le_pow_of_le_one he.le he₁ (by decide : 1 ≤ 80)
    exact hePow.trans he_le

/-- The internal accuracies leave room for both selections by mass and for
all three losses inside a refined box. -/
theorem lemma52_final_error_budget {ε : ℝ} (hε : ε ∈ Ioo 0 (1 / 128 : ℝ)) :
    let p := ε ^ 8
    let e := p / 128
    let t := ε ^ 2 / 128
    let θ := t / 64
    let a := e ^ 1000
    let s := e ^ 2000
    let η := s / 32
    0 < p ∧ p ≤ ε ∧ p ≤ t ∧ p ≤ t ^ 2 ∧
      θ ∈ Ioc 0 1 ∧ 0 < s ∧ s ≤ a ∧ 8 * s < a ∧ a ≤ t ∧ a < 1 ∧ s < 1 / 2 ∧
      a + e ^ 2 + (1 + a) ^ 2 * (1 + η) ^ 2 * θ ≤ t ∧
      e ^ 80 ≤ p ∧ a ≤ 1 / 10 ∧ 10 * a ≤ e ^ 10 :=
  lemma52_final_error_budget_aux (k := 1000) (by decide) hε

end RenormalisationCLT.Pesin.Maldonado
