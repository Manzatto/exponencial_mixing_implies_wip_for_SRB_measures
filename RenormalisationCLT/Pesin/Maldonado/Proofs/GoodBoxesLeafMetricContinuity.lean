import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRiemannianArea

/-! Relative metric comparison for an immersion over a compact set of coordinates. -/

open Set Metric Topology Manifold Bundle
open scoped Manifold ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open SRBDensityAux

variable {P E H M : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem continuousOn_norm_plaqueTangentMap {f : P → M} {U : Set P} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, P) I 1 f U) :
    ContinuousOn (fun p : P × P => ‖plaqueTangentMap I f p.1 p.2‖) (U ×ˢ univ) := by
  let S := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, P)).symm
  let v (p : P × P) := (plaqueTangentMap I f p.1 p.2 : TangentBundle I M)
  have hv : ContinuousOn v (U ×ˢ univ) := by
    intro p hp
    have h := (hf.contMDiffAt (hU.mem_nhds hp.1)).continuousAt_tangentMap (x₀ := S p) le_rfl
    exact h.comp_continuousWithinAt S.continuous.continuousAt.continuousWithinAt
  have hG := hv.inner_bundle hv
  convert Real.continuous_sqrt.comp_continuousOn hG using 1
  ext p
  exact (Real.sqrt_sq (norm_nonneg (plaqueTangentMap I f p.1 p.2))).symm.trans
    (congrArg Real.sqrt (real_inner_self_eq_norm_sq _).symm)

/-- In a compact subset of a chart for an immersion, the lengths of the same
parameter vector at nearby points are uniformly close in ratio. -/
theorem exists_uniform_norm_plaqueTangentMap_comparison {f : P → M} {U K : Set P}
    (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, P) I 1 f U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hInj : ∀ p ∈ K, Function.Injective (plaqueTangentMap I f p))
    {s : ℝ} (hs : 0 < s) :
    ∃ ρ > 0, ∀ p ∈ K, ∀ q ∈ K, dist p q < ρ → ∀ w : P,
      ‖plaqueTangentMap I f p w‖ ≤ (1 + s) * ‖plaqueTangentMap I f q w‖ := by
  let B := K ×ˢ sphere (0 : P) 1
  let F (p : P × P) := ‖plaqueTangentMap I f p.1 p.2‖
  have hB : IsCompact B := hK.prod (isCompact_sphere _ _)
  have hF : ContinuousOn F B := (continuousOn_norm_plaqueTangentMap hU hf).mono
    (Set.prod_mono hKU (subset_univ _))
  have hUnit : ∃ ρ > 0, ∀ p ∈ K, ∀ q ∈ K, dist p q < ρ → ∀ w : P, ‖w‖ = 1 →
      F (p, w) ≤ (1 + s) * F (q, w) := by
    by_cases hN : B.Nonempty
    · obtain ⟨z, hz, hMin⟩ := hB.exists_isMinOn hN hF
      have hm : 0 < F z := by
        apply norm_pos_iff.mpr
        intro hz0
        have hh : z.2 = 0 := hInj z.1 hz.1 (hz0.trans (map_zero _).symm)
        have hUnit := hz.2
        change dist z.2 0 = 1 at hUnit
        rw [hh, dist_self] at hUnit
        norm_num at hUnit
      obtain ⟨ρ, hρ, hClose⟩ := Metric.uniformContinuousOn_iff.mp
        (hB.uniformContinuousOn_of_continuous hF) (s * F z) (mul_pos hs hm)
      refine ⟨ρ, hρ, fun p hp q hq hpq w hw => ?_⟩
      have hW : w ∈ sphere (0 : P) 1 := by simpa [mem_sphere, dist_zero_right] using hw
      have hClose' := hClose (x := (p, w)) ⟨hp, hW⟩ (y := (q, w)) ⟨hq, hW⟩
        (by simpa [Prod.dist_eq, max_eq_left (dist_nonneg (x := p) (y := q))] using hpq)
      have hMin' := hMin (show (q, w) ∈ B from ⟨hq, hW⟩)
      rw [Real.dist_eq] at hClose'
      have hDist := (le_abs_self _).trans hClose'.le
      have hOrder := mul_le_mul_of_nonneg_left hMin' hs.le
      linarith only [hDist, hOrder, show (1 + s) * F (q, w) = F (q, w) + s * F (q, w) by ring]
    · refine ⟨1, zero_lt_one, fun p hp q hq hpq w hw => ?_⟩
      exact False.elim (hN ⟨(p, w), hp, by simpa [mem_sphere, dist_zero_right] using hw⟩)
  obtain ⟨ρ, hρ, hBound⟩ := hUnit
  refine ⟨ρ, hρ, fun p hp q hq hpq w => ?_⟩
  by_cases hw : w = 0
  · simp [hw]
  have hwPos := norm_pos_iff.mpr hw
  have hNorm : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwPos.le), inv_mul_cancel₀ hwPos.ne']
  have h := hBound p hp q hq hpq (‖w‖⁻¹ • w) hNorm
  simp only [F, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwPos.le)] at h
  rw [← mul_left_comm] at h
  exact le_of_mul_le_mul_left h (inv_pos.mpr hwPos)

end RenormalisationCLT.Pesin.Maldonado
