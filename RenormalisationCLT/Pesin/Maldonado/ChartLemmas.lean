import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA1
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA2
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA5
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA6
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA7
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA8
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA9
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA10
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBUnstableGraph

/-!
# (a) Chart-level Pesin theory of Maldonado, Section 2

Most statements use an abstract system `C : LyapunovCharts T μ lam δ du ds` on a metric space.
The unstable graph theorem uses coherent Lyapunov charts on a compact Riemannian manifold.
See `BLUEPRINT.md` for the dependency graph.

Labels refer to the LaTeX source of Maldonado (arXiv:2504.04044v2); `[ExpMix]` is
Dolgopyat–Kanigowski–Rodriguez Hertz, *Exponential mixing implies Bernoulli*.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- `μ(𝒫_τ) → 1` as `τ → 0` (stated after equation `pesinset`). -/
theorem tendsto_measure_pesinSet {T : M ≃ₜ M} {μ : Measure M} [IsProbabilityMeasure μ]
    {lam δ : ℝ} {du ds : ℕ} (C : LyapunovCharts T μ lam δ du ds) :
    Tendsto (fun τ => μ (C.pesinSet τ)) (𝓝[>] 0) (𝓝 1) := by
  exact tendsto_measure_pesinSet_proof C

/-- **Theorem `unstable`** (Unstable manifold theorem in charts, [ExpMix, Lemma 2.8]).
For `δ` small, `W̃^u(x)` is the graph of a `C^{1+α₄}` map `η^u_x : ℝ^u → ℝ^{cs}` with
`η^u_x(0) = 0`, `D₀η^u_x = 0`, `‖η^u_x‖_{C^{1+α₄}} ≤ C₀`, and `f̃^{(-n)}_x` contracts it at rate
`e^{(-λ+√δ)n}`. -/
theorem unstable_manifold_theorem (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∃ C₀ α₄ : ℝ, 0 < α₄ ∧ ∀ x ∈ C.reg,
      ∃ η : Eu du → Eu ds, C.chartUnstable x = {p | p.2 = η p.1} ∧ η 0 = 0 ∧
        fderiv ℝ η 0 = 0 ∧ LipschitzWith 1 η ∧ IsC1Hol α₄ C₀ η ∧
        ∀ z₁ ∈ C.chartUnstable x, ∀ z₂ ∈ C.chartUnstable x, ∀ n : ℕ,
          ‖C.bwd x n z₁ - C.bwd x n z₂‖ ≤ Real.exp ((-lam + Real.sqrt δ) * n) * ‖z₁ - z₂‖ := by
  exact unstable_manifold_theorem_proof lam hlam

/-- Equation `UnstableContraction` on the discs contained in adjacent chart domains.
The chart Lipschitz bounds at the initial and final points contribute the prefactor. -/
theorem unstable_contraction (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ x ∈ C.reg,
      ∀ y ∈ C.localUnstable x (Real.exp (-δ) * C.rad x),
      ∀ n : ℕ, dist ((⇑T.symm)^[n] x) ((⇑T.symm)^[n] y) ≤
        (C.rad x)⁻¹ ^ 2 * Real.exp (-(lam / 2) * n) * dist x y := by
  exact unstable_contraction_small lam hlam

/-- **Lemma `unstablegraph`.** For nearby centers in `𝒫_τ`, the local unstable plaque
is a graph over `𝒩^u_{τ/2}(0)` in their common Lyapunov chart. Its derivative
has a uniform Hölder bound along and across plaques. -/
alias unstable_graph_in_chart := unstable_graph_in_chart_proof

/-- **Lemma `lemmaA5`** ([ExpMix, Lemma A.5]): the inverse graph transform of `D_z f̃_x` on
linear maps `L : ℝ^{cs} → ℝ^u` with `‖L‖ ≤ 1` contracts by `e^{-λ+√δ}`, up to `2δ`. -/
theorem graph_transform_cs (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ x ∈ C.reg,
      ∃ Γ : Coord du ds → (Eu ds →L[ℝ] Eu du) → (Eu ds →L[ℝ] Eu du),
        (∀ z L, ‖L‖ ≤ 1 →
          fderiv ℝ (C.fext x) z ⁻¹' graphCS L = graphCS (Γ z L) ∧
          ‖Γ z L‖ ≤ Real.exp (-lam + Real.sqrt δ) * ‖L‖ + 2 * δ * min 1 (‖z‖ ^ C.α₂)) ∧
        ∀ z₁ z₂ L₁ L₂, ‖L₁‖ ≤ 1 → ‖L₂‖ ≤ 1 →
          ‖Γ z₁ L₁ - Γ z₂ L₂‖ ≤
            Real.exp (-lam + Real.sqrt δ) * ‖L₁ - L₂‖ + 6 * δ * ‖z₁ - z₂‖ ^ C.α₂ := by
  exact graph_transform_cs_proof lam hlam

/-- **Lemma `fakecs`** ([ExpMix, Lemma 2.6]): the leaves of the fake cs-foliation
`W̃^{cs,n}_{𝓕,x}` are graphs over `ℝ^{cs}` with slope
`≤ 2δ/(1-e^{-λ+√δ}) + e^{(-λ+√δ)n} ‖Dφ^𝓕‖`. -/
theorem fakeLeaf_graph (lam : ℝ) (hlam : 0 < lam) :
    ∃ α₃ δf : ℝ, 0 < α₃ ∧ 0 < δf ∧ ∀ δ ∈ Ioo 0 δf, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ x ∈ C.reg, ∀ n : ℕ, ∀ F : CSGraphFoliation du ds,
      ∀ κ : ℝ, κ ≤ 1 → (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ ≤ κ) → ∀ y : Coord du ds,
        ∃ η : Eu ds → Eu du, ContDiff ℝ 1 η ∧ C.fakeLeaf x n F y = {p | p.1 = η p.2} ∧
          ∀ b, ‖fderiv ℝ η b‖ ≤ 2 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) +
            Real.exp ((-lam + Real.sqrt δ) * n) * κ := by
  exact fakeLeaf_graph_proof lam hlam

/-- **Lemma `subexpchart`** ([ExpMix, Lemma A.6]):
`|f̃_x z₁ - f̃_x z₂| ≤ 2K|z₁^u - z₂^u| + e^{2δ}|z₁^{cs} - z₂^{cs}|`, and `≤ e^{√δ}|z₁ - z₂|` when
`|z₁^u - z₂^u| ≤ 3δ/(1-e^{-λ+√δ}) |z₁^{cs} - z₂^{cs}|`. The allowed range of `δ`
depends on the bound `K₀` for the chart expansion. -/
theorem subexp_chart (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ → ∀ x ∈ C.reg, ∀ z₁ z₂ : Coord du ds,
      ‖C.fext x z₁ - C.fext x z₂‖ ≤ 2 * C.K * ‖z₁.1 - z₂.1‖ + Real.exp (2 * δ) * ‖z₁.2 - z₂.2‖ ∧
      (‖z₁.1 - z₂.1‖ ≤ 3 * δ / (1 - Real.exp (-lam + Real.sqrt δ)) * ‖z₁.2 - z₂.2‖ →
        ‖C.fext x z₁ - C.fext x z₂‖ ≤ Real.exp (Real.sqrt δ) * ‖z₁ - z₂‖) := by
  exact subexp_chart_proof' lam hlam K₀

/-- **Lemma `subexpM`.**  Points of one fake cs-leaf through a point of `W̃^u(x)`, with
`cs`-coordinates `< r_n ≪ e^{-n(δ+√δ)}` and `|f̃^{(n)}_x z̄| < ξ_n ≪ e^{-δn}`, stay in the chart
domains up to time `n` (equation `fcommute`) and separate at most like `τ⁻² e^{2√δ k}`
(equation `subexpM2`, the source of (F3)). -/
theorem subexp_fakeLeaf (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ → ∀ τ > 0, ∀ r ξ : ℕ → ℝ,
      SmallO r (fun n => Real.exp (-(n * (δ + Real.sqrt δ)))) →
      SmallO ξ (fun n => Real.exp (-(δ * n))) →
      ∃ n₀ : ℕ, ∀ n > n₀, ∀ x ∈ C.pesinSet τ, ∀ F : CSGraphFoliation du ds,
        (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ <
          δ / (Real.exp (-lam + Real.sqrt δ) * (1 - Real.exp (-lam + Real.sqrt δ)))) →
        ∀ z ∈ C.chartUnstable x, ‖C.fwd x n z‖ < ξ n →
        ∀ z₁ ∈ C.fakeLeaf x n F z, ∀ z₂ ∈ C.fakeLeaf x n F z, ‖z₁.2‖ < r n → ‖z₂.2‖ < r n →
        ∀ k ≤ n,
          C.chart ((⇑T)^[k] x) (C.fwd x k z₁) = (⇑T)^[k] (C.chart x z₁) ∧
          C.chart ((⇑T)^[k] x) (C.fwd x k z₂) = (⇑T)^[k] (C.chart x z₂) ∧
          dist ((⇑T)^[k] (C.chart x z₁)) ((⇑T)^[k] (C.chart x z₂)) ≤
            τ⁻¹ ^ 2 * Real.exp (2 * Real.sqrt δ * k) * dist (C.chart x z₁) (C.chart x z₂) := by
  exact subexp_fakeLeaf_proof lam hlam K₀

/-- Logarithmic distortion of the projected unstable Jacobian on two orbit segments.
The dimension appears explicitly, and the slope error uses the earlier derivative evaluations. -/
theorem useful_jac (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ x ∈ C.reg, ∀ (z z' : Coord du ds) (n : ℕ)
      (L L' : Eu du →L[ℝ] Eu ds), ‖L‖ ≤ 1 → ‖L'‖ ≤ 1 →
        let A := Real.exp (lam - δ) - δ
        let θ := (Real.exp δ + 2 * δ) / A
        let d := fun j : ℕ => ‖C.fwd x j z - C.fwd x j z'‖ ^ C.α₂
        θ < 1 ∧ |Real.log (projJac (fderiv ℝ (C.fwd x n) z) L) -
            Real.log (projJac (fderiv ℝ (C.fwd x n) z') L')| ≤
          du / A * ∑ j ∈ Finset.range n,
            (δ * d j + δ * (θ ^ j * ‖L - L'‖ +
              (2 * δ / A) * ∑ i ∈ Finset.range j, θ ^ (j - 1 - i) * d i)) :=
  useful_jac_proof lam hlam

/-- **Lemma `AppendixLemma`** (measure theory).  For a disintegration `(ν, κ)` of `μ` on the
pieces of a partition of `B` (`μ B > 1 - ε_B`), and `μ A < ε_A`, the pieces with
`κ_w(A) ≤ ε` cover measure `≥ 1 - ε_B - ε_A/ε`.  Stated with a measurable index set `G` of
pieces. -/
theorem appendix_lemma {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure M) [IsProbabilityMeasure μ]
    (ν : Measure Ξ) (κ : ProbabilityTheory.Kernel Ξ M) [ProbabilityTheory.IsMarkovKernel κ]
    (B : Set M)
    (hdis : ∀ E, MeasurableSet E → μ (E ∩ B) = ∫⁻ w, κ w E ∂ν)
    (A : Set M) (hA : MeasurableSet A) (εA εB ε : ℝ) (hε : 0 < ε)
    (hμA : μ A < ENNReal.ofReal εA) (hμB : ENNReal.ofReal (1 - εB) < μ B) :
    ENNReal.ofReal (1 - εB - εA / ε) ≤ ν {w | κ w A ≤ ENNReal.ofReal ε} := by
  exact appendix_lemma_proof' μ ν κ B hdis A hA εA εB ε hε hμA hμB

end RenormalisationCLT.Pesin.Maldonado
