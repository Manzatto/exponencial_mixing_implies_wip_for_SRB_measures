import RenormalisationCLT.Pesin.UnstableHolonomyTransversalExtension
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartConstruction
import RenormalisationCLT.Pesin.Unstable.AffineChartSmooth

/-! Global smooth parameters for the backward images of a local vertical transversal. -/

open Set Metric MeasureTheory Manifold Bundle
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open PesinUnstable.Charts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  {T : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  (C : LyapunovCharts T.toHomeomorph μ lam δ du ds)

/-- Extend the parameter of the reference transversal before pulling it
back. The extension permits using length distance on the whole parameter
space and agrees with the true transversal on its designated core. -/
theorem exists_smooth_backward_transversal_parameter
    (hAffine : HasAffineCharts (I := I) C) {z : M} (hz : z ∈ C.reg)
    (a : Eu du) (b : Eu ds) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hSrc : ∀ v ∈ ball b R, (a, v) ∈ (C.chart z).source) :
    ∀ n : ℕ, ∃ f : Eu ds → M, ContMDiff 𝓘(ℝ, Eu ds) I 1 f ∧
      EqOn f (fun v => (⇑T.symm)^[n] (C.chart z (a, v))) (closedBall b r) := by
  obtain ⟨e, hE, hRange, hCore⟩ := exists_smooth_transversalExtension b hr hR
  obtain ⟨c, L, hEq⟩ := hAffine z hz
  let u (v : Eu ds) := (a, e v)
  have hu : ContMDiff 𝓘(ℝ, Eu ds) 𝓘(ℝ, Coord du ds) 1 u :=
    (contDiff_const.prodMk (hE.of_le (by simp))).contMDiff
  have hSmooth : ContMDiff 𝓘(ℝ, Eu ds) I 1 (C.chart z ∘ u) := by
    intro v
    have hPt : u v ∈ (affineChart I c z L).source := by
      rw [← hEq]
      exact hSrc _ (hRange v)
    rw [hEq]
    exact ((contMDiffAt_affineChart hPt).of_le (by simp)).comp v hu.contMDiffAt
  intro n
  refine ⟨(⇑T.symm)^[n] ∘ (C.chart z ∘ u), (T.symm.contMDiff.iterate n).comp hSmooth, ?_⟩
  intro v hv
  simp only [Function.comp_apply, u, hCore hv, id_eq]

end RenormalisationCLT.Pesin.Maldonado
