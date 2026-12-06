import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBUnstablePlaques

/-! Coordinate parametrizations of the unstable plaques in coherent charts. -/

open Set Filter Metric MeasureTheory Topology Bundle
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M]
  {T' : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T'.toHomeomorph μ lam δ du ds}
  {x y : M} {τ : ℝ} {g : Eu du → Eu ds}

namespace UnstablePlaqueInChart

variable (W : UnstablePlaqueInChart C x y τ g)

/-- A point on the common graph read in the plaque's own chart. -/
def sourceParam (a : Eu du) : Coord du ds := (W.e.symm a, W.η (W.e.symm a))

theorem sourceParam_mem (a : Eu du) : W.sourceParam a ∈ C.chartUnstable y := by
  rw [W.source_graph]
  rfl

theorem norm_sourceParam (a : Eu du) : ‖W.sourceParam a‖ = ‖W.e.symm a‖ := by
  rw [sourceParam, Prod.norm_def]
  exact max_eq_left (by simpa [W.η_zero] using W.η_lipschitz.dist_le_mul (W.e.symm a) 0)

theorem sourceParam_norm_lt {a : Eu du} (ha : ‖a‖ < τ / 2) :
    ‖W.sourceParam a‖ < 5 * τ / 7 := (W.norm_sourceParam a).trans_lt (W.inverse_small a ha)

theorem sourceParam_contDiff : ContDiff ℝ 1 W.sourceParam :=
  (contDiff_id.prodMk W.η_smooth).comp W.inverse_smooth

theorem sourceParam_lipschitz : LipschitzWith 2 W.sourceParam := by
  have hG : LipschitzWith 1 (fun a => (a, W.η a)) := by
    simpa using LipschitzWith.id.prodMk W.η_lipschitz
  change LipschitzWith 2 ((fun a => (a, W.η a)) ∘ W.e.symm)
  simpa only [one_mul] using hG.comp W.inverse_lipschitz

theorem affine_sourceParam (a : Eu du) : W.A (W.sourceParam a) + W.b = (a, g a) := by
  simpa only [sourceParam, W.e.apply_symm_apply] using W.graph_eq (W.e.symm a)

theorem sourceParam_in_ball (hτ : 0 < τ) (hy : y ∈ C.pesinSet τ) {a : Eu du}
    (ha : ‖a‖ < τ / 2) : W.sourceParam a ∈ ball 0 (C.rad y) :=
  mem_ball_zero_iff.mpr ((W.sourceParam_norm_lt ha).trans_le (by linarith [hy.2]))

theorem chart_sourceParam (hτ : 0 < τ) (hy : y ∈ C.pesinSet τ) {a : Eu du}
    (ha : ‖a‖ < τ / 2) : C.chart y (W.sourceParam a) = C.chart x (a, g a) := by
  have h := (W.chart_eq _ (C.ball_subset_source _ hy.1 (W.sourceParam_in_ball hτ hy ha))).2.symm
  rwa [W.affine_sourceParam] at h

include W in
theorem mem_localUnstable (hτ : 0 < τ) (hy : y ∈ C.pesinSet τ) {a : Eu du}
    (ha : ‖a‖ < τ / 2) : C.chart x (a, g a) ∈ C.localUnstable y τ := by
  refine ⟨W.sourceParam a, ⟨W.sourceParam_mem a, ?_⟩, W.chart_sourceParam hτ hy ha⟩
  exact ((norm_fst_le _).trans_lt (W.sourceParam_norm_lt ha)).trans (by linarith)

theorem opNorm_linear_le : ‖(W.A : Coord du ds →L[ℝ] Coord du ds)‖ ≤ 2 := by
  let A := (W.A : Coord du ds →L[ℝ] Coord du ds)
  calc
    ‖A‖ = ‖(A - ContinuousLinearMap.id ℝ (Coord du ds)) +
        ContinuousLinearMap.id ℝ (Coord du ds)‖ := by rw [sub_add_cancel]
    _ ≤ 1 / 8 + 1 :=
      (norm_add_le _ _).trans (add_le_add W.linear_small ContinuousLinearMap.norm_id_le)
    _ ≤ 2 := by norm_num

end UnstablePlaqueInChart

end RenormalisationCLT.Pesin.Maldonado
