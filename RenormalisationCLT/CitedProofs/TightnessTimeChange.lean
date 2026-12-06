import RenormalisationCLT.Basic

/-! A nondecreasing clock can be dominated by a strictly increasing
time change, including when the original clock has flat intervals. -/

open Set Topology
open scoped unitInterval

noncomputable section

namespace RenormalisationCLT.CitedProofs

theorem exists_tightness_timeChange (F : I → ℝ) (hF : Continuous F) (hMo : Monotone F) :
    ∃ (e : I ≃ₜ I) (L : ℝ), 0 < L ∧ e 0 = 0 ∧ e 1 = 1 ∧
      ∀ x y : I, |F y - F x| ≤ L * |(e y : ℝ) - (e x : ℝ)| := by
  let L := F 1 - F 0 + 1
  have hL : 0 < L := by
    have hm := hMo (show (0 : I) ≤ 1 from zero_le_one)
    dsimp [L]
    linarith
  let t (x : I) : ℝ := ((F x - F 0) + (x : ℝ)) / L
  have htMono : StrictMono t := by
    intro x y hxy
    have hFxy := hMo hxy.le
    have hxy' : (x : ℝ) < (y : ℝ) := hxy
    exact div_lt_div_of_pos_right (by linarith only [hFxy, hxy']) hL
  have ht₀ : t 0 = 0 := by simp [t]
  have ht₁ : t 1 = 1 := by change L / L = 1; exact div_self hL.ne'
  let s (x : I) : I := ⟨t x, by
    exact ⟨ht₀ ▸ htMono.monotone (show (0 : I) ≤ x from x.2.1),
      ht₁ ▸ htMono.monotone (show x ≤ (1 : I) from x.2.2)⟩⟩
  have hs₀ : s 0 = 0 := Subtype.ext ht₀
  have hs₁ : s 1 = 1 := Subtype.ext ht₁
  have hsC : Continuous s :=
    ((hF.sub continuous_const).add continuous_subtype_val |>.div_const L).subtype_mk _
  have hsS : Function.Surjective s := by
    intro x
    apply intermediate_value_univ (0 : I) (1 : I) hsC
    rw [hs₀, hs₁]
    exact ⟨x.2.1, x.2.2⟩
  let j := Equiv.ofBijective s ⟨(show StrictMono s from htMono).injective, hsS⟩
  have hj : Continuous j := hsC
  let e := hj.homeoOfEquivCompactToT2
  refine ⟨e, L, hL, hs₀, hs₁, ?_⟩
  have hInc (x y : I) (hxy : x ≤ y) : |F y - F x| ≤ L * |(e y : ℝ) - (e x : ℝ)| := by
    have hFxy := hMo hxy
    have hxy' : (x : ℝ) ≤ (y : ℝ) := hxy
    change |F y - F x| ≤ L * |t y - t x|
    rw [abs_of_nonneg (sub_nonneg.mpr hFxy), abs_of_nonneg (sub_nonneg.mpr (htMono.monotone hxy))]
    dsimp only [t]
    rw [← sub_div, ← mul_div_assoc, mul_div_cancel_left₀ _ hL.ne']
    linarith only [hxy']
  intro x y
  rcases le_total x y with h | h
  · exact hInc x y h
  · rw [abs_sub_comm (F y), abs_sub_comm ((e y : I) : ℝ)]
    exact hInc y x h

end RenormalisationCLT.CitedProofs
