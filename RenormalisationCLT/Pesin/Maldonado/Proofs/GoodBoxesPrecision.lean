import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesP8

/-! Pass from more accurate source boxes to the precision used in the selection. -/

open Set MeasureTheory
open scoped ENNReal

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds}
  {τ ε ε' D γ l r ξ : ℝ}

/-- A family meeting the good-box estimates at a smaller tolerance also
meets them at a larger tolerance. -/
theorem IsGoodBoxFamily.of_le_precision (hB : IsGoodBoxFamily C τ ε D γ l r ξ B)
    (hε : ε ≤ ε') : IsGoodBoxFamily C τ ε' D γ l r ξ B := by
  have h : ENNReal.ofReal ε ≤ ENNReal.ofReal ε' := ENNReal.ofReal_le_ofReal hε
  refine { hB with
    cover := (ENNReal.ofReal_le_ofReal (sub_le_sub_left hε 1)).trans_lt hB.cover
    boundary := fun i => (hB.boundary i).trans (mul_le_mul_left h _)
    pesin := fun i => (hB.pesin i).trans (mul_le_mul_left h _)
    plaques_cover := fun i => (hB.plaques_cover i).trans (mul_le_mul_left h _) }

/-- A conditional product estimate can be weakened in its output tolerance
with the same holonomy hypothesis. -/
theorem BoxFamily.P8On.of_le_precision [BorelSpace M] {P : BoxFamily.PlaqueDisintegration C B ξ r l τ}
    {A η : ℝ} {d : ℕ} (hP : BoxFamily.P8On P γ A η ε d)
    (hε : ε ≤ ε') : BoxFamily.P8On P γ A η ε' d := by
  intro i 𝓛 hLeaves hDisj hHol S hSBox hS hSat
  have h := hP i 𝓛 hLeaves hDisj hHol S hSBox hS hSat
  have hCoef := ENNReal.ofReal_le_ofReal (add_le_add (le_refl (1 : ℝ)) hε)
  have hWeaken {x y : ℝ≥0∞} (h : ApproxMul (1 + ε) x y) : ApproxMul (1 + ε') x y :=
    ⟨h.1.trans (mul_le_mul_left hCoef y), h.2.trans (mul_le_mul_left hCoef x)⟩
  filter_upwards [h] with w hw hwi
  obtain ⟨hSRB, hVol⟩ := hw hwi
  exact ⟨hWeaken hSRB, hWeaken hVol⟩

end RenormalisationCLT.Pesin.Maldonado
