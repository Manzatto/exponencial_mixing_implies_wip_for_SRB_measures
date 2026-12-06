import RenormalisationCLT.Pesin.Maldonado.GoodBoxesData

/-! Pullback components and fake centre-stable leaves for Proposition 4.1. -/

open Set Filter Topology Manifold MeasureTheory ProbabilityTheory Bundle Metric
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}

namespace BoxFamily

variable {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} (C : LyapunovCharts T μ lam δ du ds)

/-- `C_j ∩ f^{-n}(⋃_{i ∈ I} C̄_i)`, whose connected components are the `G_l`. -/
def pullbackSet (B Bb : BoxFamily M du ds) (ξ r ξb rb : ℝ) (n : ℕ) (j : Fin B.N)
    (Ij : Finset (Fin Bb.N)) : Set M :=
  B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' ⋃ i ∈ Ij, Bb.box C ξb rb i

/-- The fake cs-leaf `𝓕^{cs,n}_j(x) = f^{-n}(𝓕̄^{cs}_i(f^n x)) ∩ G_l(x)`. -/
def fakeCSLeaf (B Bb : BoxFamily M du ds) (ξ r ξb rb : ℝ) (n : ℕ) (j : Fin B.N)
    (Ij : Finset (Fin Bb.N)) (x : M) : Set M :=
  connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x ∩
    (⇑T)^[n] ⁻¹' ⋃ i ∈ Ij, Bb.vertLeaf C ξb rb i ((⇑T)^[n] x)

end BoxFamily

end RenormalisationCLT.Pesin.Maldonado
