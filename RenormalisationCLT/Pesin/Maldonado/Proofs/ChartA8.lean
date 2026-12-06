import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartABasic

/-!
# (a8) `subexp_chart`

The statement `subexp_chart` is **false as formalised**: `δ₁` is chosen before the chart system,
hence before `C.K`, but the second inequality needs `C.K · 3δ/(1-e^{-λ+√δ}) ≲ 1`.
Counterexample: `fext x = lin x = diag(K·id_u, id_cs)` (linear, so `lipschitz_pert` and
`holder_fderiv` hold trivially; `M = Coord`, `T = lin`, `chart x = (· + x)`, `rad = 1`); for
`z₁ - z₂ = (c w, w)`, `c = 3δ/(1-e^{-λ+√δ})`, `‖w‖ = 1`, we get `‖f̃z₁ - f̃z₂‖ = K c` while
`‖z₁ - z₂‖ = 1`, which is `> e^{√δ}` as soon as `K > e^{√δ}/c`.

We prove (i) the first inequality as stated (`subexp_chart_part1`), and (ii) the corrected
statement `subexp_chart_proof'`, where `δ₁` may also depend on an upper bound `K₀` of `C.K`
(in the source `K = 2 max(‖Df‖, ‖Df⁻¹‖)` is fixed before `δ`).
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

namespace ChartA

variable {du ds : ℕ} {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
  (C : LyapunovCharts T μ lam δ du ds)

theorem norm_lin_fst_le {x : M} (hx : x ∈ C.reg) (a : Eu du) :
    ‖(C.lin x (a, 0)).1‖ ≤ C.K * ‖a‖ := by
  calc ‖(C.lin x (a, 0)).1‖ ≤ ‖C.lin x (a, 0)‖ := norm_fst_le _
    _ ≤ ‖C.lin x‖ * ‖((a, 0) : Coord du ds)‖ := (C.lin x).le_opNorm _
    _ ≤ C.K * ‖a‖ := by
      rw [norm_inl]; exact mul_le_mul_of_nonneg_right (C.norm_lin_le x hx) (norm_nonneg _)

/-- `‖f̃z₁ - f̃z₂‖ ≤ max (K|Δu|) (e^δ|Δcs|) + δ|Δ|`. -/
theorem fext_sub_le (hδ : 0 ≤ δ) {x : M} (hx : x ∈ C.reg) (z₁ z₂ : Coord du ds) :
    ‖C.fext x z₁ - C.fext x z₂‖ ≤
      max (C.K * ‖z₁.1 - z₂.1‖) (Real.exp δ * ‖z₁.2 - z₂.2‖) + δ * ‖z₁ - z₂‖ := by
  have hp := pert_le C hδ hx z₁ z₂
  have hlin : ‖C.lin x (z₁ - z₂)‖ ≤
      max (C.K * ‖z₁.1 - z₂.1‖) (Real.exp δ * ‖z₁.2 - z₂.2‖) := by
    rw [norm_coord, lin_fst C, lin_snd C]
    exact max_le_max (by simpa using norm_lin_fst_le C hx (z₁ - z₂).1)
      (by simpa using C.lin_contract x hx (z₁ - z₂).2)
  calc ‖C.fext x z₁ - C.fext x z₂‖
      = ‖((C.fext x z₁ - C.fext x z₂) - C.lin x (z₁ - z₂)) + C.lin x (z₁ - z₂)‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖(C.fext x z₁ - C.fext x z₂) - C.lin x (z₁ - z₂)‖ + ‖C.lin x (z₁ - z₂)‖ :=
        norm_add_le _ _
    _ ≤ _ := by linarith

end ChartA

open ChartA

/-- First half of (a8), as stated (no smallness condition on `δ` besides `δ ≤ 1`). -/
theorem subexp_chart_part1 :
    ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ (T : M ≃ₜ M) (μ : Measure M) (lam : ℝ) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ x ∈ C.reg, ∀ z₁ z₂ : Coord du ds,
      ‖C.fext x z₁ - C.fext x z₂‖ ≤ 2 * C.K * ‖z₁.1 - z₂.1‖ + Real.exp (2 * δ) * ‖z₁.2 - z₂.2‖ := by
  intro δ hδ T μ lam du ds C x hx z₁ z₂
  have h := fext_sub_le C hδ.1.le hx z₁ z₂
  set a := ‖z₁.1 - z₂.1‖
  set b := ‖z₁.2 - z₂.2‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hn : ‖z₁ - z₂‖ ≤ a + b := by
    rw [norm_coord]; exact max_le (by simp [a]; linarith) (by simp [b]; linarith)
  have hK := C.one_le_K
  have he : Real.exp δ + δ ≤ Real.exp (2 * δ) := by
    rw [two_mul, Real.exp_add]
    have := Real.add_one_le_exp δ
    have h1 : 1 ≤ Real.exp δ := Real.one_le_exp hδ.1.le
    nlinarith
  have hmax : max (C.K * a) (Real.exp δ * b) ≤ C.K * a + Real.exp δ * b :=
    max_le (by nlinarith [Real.exp_pos δ]) (by nlinarith)
  have : δ * ‖z₁ - z₂‖ ≤ δ * a + δ * b := by nlinarith [hδ.1]
  nlinarith [hδ.2]

/-- **Corrected (a8)**: `δ₁` depends on an upper bound `K₀` of `C.K`. -/
theorem subexp_chart_proof' (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ → ∀ x ∈ C.reg, ∀ z₁ z₂ : Coord du ds,
      ‖C.fext x z₁ - C.fext x z₂‖ ≤ 2 * C.K * ‖z₁.1 - z₂.1‖ + Real.exp (2 * δ) * ‖z₁.2 - z₂.2‖ ∧
      (‖z₁.1 - z₂.1‖ ≤ 3 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) * ‖z₁.2 - z₂.2‖ →
        ‖C.fext x z₁ - C.fext x z₂‖ ≤ Real.exp (Real.sqrt δ) * ‖z₁ - z₂‖) := by
  set g := 1 - Real.exp (-(lam / 2)) with hg
  have hg0 : 0 < g := by
    rw [hg, sub_pos]; exact Real.exp_lt_one_iff.mpr (by linarith)
  set K' := max K₀ 1
  have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min (1 / 9) (min ((lam / 2) ^ 2) (g / (3 * K'))), by positivity, ?_⟩
  intro δ hδ T μ du ds C hCK x hx z₁ z₂
  have hδ0 : 0 < δ := hδ.1
  have hδ9 : δ < 1 / 9 := hδ.2.trans_le (min_le_left _ _)
  have hδl : δ < (lam / 2) ^ 2 := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδg : δ < g / (3 * K') := hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨subexp_chart_part1 δ ⟨hδ0, by linarith⟩ T μ lam du ds C x hx z₁ z₂, fun hcone => ?_⟩
  set s := Real.sqrt δ with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hδ0
  have hss : s * s = δ := Real.mul_self_sqrt hδ0.le
  have hs3 : s < 1 / 3 := by
    rw [hs, show (1 / 3 : ℝ) = Real.sqrt (1 / 9) by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt hδ0.le hδ9
  have hsl : s < lam / 2 := by
    rw [hs]; calc Real.sqrt δ < Real.sqrt ((lam / 2) ^ 2) := Real.sqrt_lt_sqrt hδ0.le hδl
      _ = lam / 2 := Real.sqrt_sq (by linarith)
  -- the cone constant
  set c := 3 * δ / (1 - Real.exp (-lam + s)) with hc
  have hθ : Real.exp (-lam + s) ≤ Real.exp (-(lam / 2)) := Real.exp_le_exp.mpr (by linarith)
  have hden : g ≤ 1 - Real.exp (-lam + s) := by rw [hg]; linarith
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  have hKc : C.K * c ≤ 1 := by
    have h1 : c ≤ 3 * δ / g := div_le_div_of_nonneg_left (by linarith) hg0 hden
    have h2 : C.K ≤ K' := hCK.trans (le_max_left _ _)
    have h3 : 3 * δ / g * K' < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hg0]
      rw [lt_div_iff₀ (by positivity)] at hδg; linarith
    calc C.K * c ≤ K' * (3 * δ / g) := mul_le_mul h2 h1 hc0 hK'.le
      _ ≤ 1 := by linarith
  have h := fext_sub_le C hδ0.le hx z₁ z₂
  set a := ‖z₁.1 - z₂.1‖
  set b := ‖z₁.2 - z₂.2‖
  set n := ‖z₁ - z₂‖
  have hbn : b ≤ n := by simp only [b, n]; rw [← Prod.snd_sub]; exact norm_snd_le _
  have hb : 0 ≤ b := norm_nonneg _
  have hexp : Real.exp δ ≤ 1 + 2 * δ := exp_le_one_add_two_mul hδ0.le (by linarith)
  have hes : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hmax : max (C.K * a) (Real.exp δ * b) ≤ (1 + 2 * δ) * n := by
    apply max_le
    · calc C.K * a ≤ C.K * (c * b) := mul_le_mul_of_nonneg_left hcone (by linarith [C.one_le_K])
        _ = (C.K * c) * b := by ring
        _ ≤ 1 * b := mul_le_mul_of_nonneg_right hKc hb
        _ ≤ (1 + 2 * δ) * n := by nlinarith
    · nlinarith [Real.exp_pos δ]
  have : (1 + 2 * δ) * n + δ * n ≤ Real.exp s * n := by
    have hn0 : 0 ≤ n := norm_nonneg _
    have : 1 + 3 * δ ≤ 1 + s := by nlinarith
    nlinarith
  linarith

end RenormalisationCLT.Pesin.Maldonado
