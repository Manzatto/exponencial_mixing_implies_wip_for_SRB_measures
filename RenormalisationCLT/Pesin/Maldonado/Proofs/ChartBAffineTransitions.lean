import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartConstruction
import RenormalisationCLT.Pesin.Maldonado.Proofs.UnstableOrbits

/-! Global affine extensions of transitions between nearby charts in a Pesin block. -/

open Bundle Set Metric MeasureTheory
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Passing between two recentered affine charts based on the same ordinary
chart preserves the ordinary coordinate and hence the whole domain. -/
theorem affineChart_transition_eq {c x y : M} (Lx Ly : V ≃L[ℝ] E) (z : V)
    (hz : z ∈ (affineChart I c y Ly).source) :
    let A := Ly.trans Lx.symm
    let b := Lx.symm (extChartAt I c y - extChartAt I c x)
    A z + b ∈ (affineChart I c x Lx).source ∧
    affineChart I c x Lx (A z + b) = affineChart I c y Ly z ∧
    (affineChart I c x Lx).symm (affineChart I c y Ly z) = A z + b := by
  dsimp only
  let w := (Ly.trans Lx.symm) z + Lx.symm (extChartAt I c y - extChartAt I c x)
  have hW : Lx w + extChartAt I c x = Ly z + extChartAt I c y := by
    dsimp [w]
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    abel
  have hw : w ∈ (affineChart I c x Lx).source := by
    rw [mem_affineChart_source, hW]
    exact (mem_affineChart_source I).mp hz
  have hEq : affineChart I c x Lx w = affineChart I c y Ly z := by
    rw [affineChart_apply, hW, ← affineChart_apply]
  exact ⟨hw, hEq, (congrArg (affineChart I c x Lx).symm hEq.symm).trans
    ((affineChart I c x Lx).left_inv hw)⟩

end RenormalisationCLT.PesinUnstable.Charts

namespace RenormalisationCLT.Pesin.Maldonado

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [MeasurableSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [hRiem : IsRiemannianManifold I M]
  {T' : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}

include hRiem in
set_option synthInstance.maxHeartbeats 120000 in
/-- Nearby points on a Pesin block have a common ordinary atlas chart.
The affine transition is valid on the full source, has a small translation,
and its derivative obeys the comparison at the chart centre. -/
theorem exists_affine_transitions_of_coherent {C : LyapunovCharts T'.toHomeomorph μ lam δ du ds}
    (hC : HasCoherentAffineCharts (I := I) C) :
    ∃ τ₀ > 0, ∀ τ ∈ Ioo 0 τ₀, ∃ ε > 0, ∃ B ≥ (0 : ℝ), ∀ x ∈ C.pesinSet τ,
      ∀ y ∈ C.pesinSet τ, dist x y < ε →
      ∃ (A : Coord du ds ≃L[ℝ] Coord du ds) (b : Coord du ds),
        ‖(A : Coord du ds →L[ℝ] Coord du ds) - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤
          B * dist x y ^ C.α₂ ∧
        ‖b‖ ≤ τ⁻¹ * dist x y ∧
        ∀ z ∈ (C.chart y).source,
          A z + b ∈ (C.chart x).source ∧ C.chart x (A z + b) = C.chart y z ∧
          (C.chart x).symm (C.chart y z) = A z + b := by
  obtain ⟨c, L, heq, t₁, ht₁, hclose⟩ := hC
  obtain ⟨t₂, ht₂, hchange⟩ := C.changeCoord
  refine ⟨min t₁ t₂, lt_min ht₁ ht₂, ?_⟩
  intro τ hτ
  obtain ⟨B, hB⟩ := hchange τ ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
  let ε := min τ (τ ^ 2)
  refine ⟨ε, lt_min hτ.1 (sq_pos_of_pos hτ.1), max B 0, le_max_right _ _, ?_⟩
  intro x hx y hy hxy
  let x' : C.reg := ⟨x, hx.1⟩
  let y' : C.reg := ⟨y, hy.1⟩
  have hxyτ : dist x y < τ := hxy.trans_le (min_le_left _ _)
  have hc : c y' = c x' :=
    (hclose τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩ x' y' hx.2 hy.2 hxyτ).symm
  have hxC : C.chart x = affineChart I (c x') x (L x') := heq x'
  have hyC : C.chart y = affineChart I (c x') y (L y') := by rw [← hc]; exact heq y'
  let A := (L y').trans (L x').symm
  let b := (L x').symm (extChartAt I (c x') y - extChartAt I (c x') x)
  have h0s : (0 : Coord du ds) ∈ (C.chart y).source :=
    C.ball_subset_source y hy.1 (mem_ball_self (C.rad_pos y hy.1))
  have hAffine (v : Coord du ds) (hv : v ∈ (C.chart y).source) :
      A v + b ∈ (C.chart x).source ∧ C.chart x (A v + b) = C.chart y v ∧
      (C.chart x).symm (C.chart y v) = A v + b := by
    rw [hyC] at hv
    rw [hxC, hyC]
    exact affineChart_transition_eq I (L x') (L y') v hv
  have hDeriv : fderiv ℝ ((C.chart x).symm ∘ C.chart y) 0 =
      (A : Coord du ds →L[ℝ] Coord du ds) := by
    rw [hyC] at h0s
    rw [hxC, hyC]
    exact (hasFDerivAt_affineChart_transition I (Ly := L x') (y := x) h0s).fderiv
  have hAb := hB y hy.1 x hx.1 hy.2 hx.2 (by rwa [dist_comm]) 0 (mem_ball_self hτ.1)
  rw [hDeriv, norm_zero, add_zero, dist_comm] at hAb
  have hbEq : (C.chart x).symm y = b := by
    simpa only [C.chart_zero y hy.1, map_zero, zero_add] using (hAffine 0
      (C.ball_subset_source y hy.1 (mem_ball_self (C.rad_pos y hy.1)))).2.2
  have hxyR : y ∈ ball x (C.rad x ^ 2) := by
    rw [mem_ball, dist_comm]
    exact (hxy.trans_le (min_le_right _ _)).trans_le (pow_le_pow_left₀ hτ.1.le hx.2 2)
  obtain ⟨p, hp, hpEq⟩ := ball_rad_sq_subset_chart_image (I := I) C hx.1 hxyR
  have hpB : p = b := by rw [← hbEq, ← hpEq, (C.chart x).left_inv (C.ball_subset_source x hx.1 hp)]
  have hbNorm := C.dist_le_chart x hx.1 p hp 0 (mem_ball_self (C.rad_pos x hx.1))
  rw [dist_zero_right, hpEq, C.chart_zero x hx.1, dist_comm, hpB] at hbNorm
  refine ⟨A, b, hAb.trans ?_, hbNorm.trans ?_, hAffine⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _)
  · exact mul_le_mul_of_nonneg_right (inv_anti₀ hτ.1 hx.2) dist_nonneg

end RenormalisationCLT.Pesin.Maldonado
