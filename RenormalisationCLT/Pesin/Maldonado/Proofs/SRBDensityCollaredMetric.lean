import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityGramComparison
import RenormalisationCLT.Pesin.Charts.AtlasBounds

/-! The inverse charts of one finite atlas have a common metric
comparison constant on their collars. -/

open Bundle Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin

open Maldonado.SRBDensityAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] {μ : Measure M}

namespace CollaredTangentAtlas

variable (A : CollaredTangentAtlas I μ)

/-- The inverse chart derivative is the inverse of ordinary tangent
trivialization, with the same norm and conorm bounds. -/
theorem inverseChart_tangent_bounds (i : Fin A.N) {p : E}
    (hp : p ∈ extChartAt I (A.centre i) '' closedBall (A.centre i) (A.outer i)) (v : E) :
    A.coordinates.bound⁻¹ * ‖v‖ ≤ ‖plaqueTangentMap I (extChartAt I (A.centre i)).symm p v‖ ∧
    ‖plaqueTangentMap I (extChartAt I (A.centre i)).symm p v‖ ≤ A.coordinates.bound * ‖v‖ := by
  obtain ⟨x, hx, rfl⟩ := hp
  let c := A.centre i
  let e := extChartAt I c
  let F := trivializationAt E (TangentSpace I) c
  have hxsrc : x ∈ e.source := A.closedBall_subset_source i hx
  have hxchart : x ∈ (chartAt H c).source := by rwa [← extChartAt_source (I := I)]
  have hxF : x ∈ F.baseSet := by rwa [TangentBundle.trivializationAt_baseSet (I := I)]
  have hEq : plaqueTangentMap I e.symm (e x) v = F.symmL ℝ x v := by
    unfold plaqueTangentMap
    rw [← mfderivWithin_univ, ← I.range_eq_univ, ← TangentBundle.symmL_trivializationAt hxchart]
    rfl
  change A.coordinates.bound⁻¹ * ‖v‖ ≤ ‖plaqueTangentMap I e.symm (e x) v‖ ∧
    ‖plaqueTangentMap I e.symm (e x) v‖ ≤ A.coordinates.bound * ‖v‖
  rw [hEq, e.left_inv hxsrc]
  obtain ⟨hNorm, hInv⟩ := A.norm_trivialization_le i x hx
  have hLow : ‖v‖ ≤ A.coordinates.bound * ‖F.symmL ℝ x v‖ := by
    calc
      ‖v‖ = ‖F.continuousLinearMapAt ℝ x (F.symmL ℝ x v)‖ := by
        rw [F.continuousLinearMapAt_symmL hxF]
      _ ≤ _ := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))
  have hUpper : ‖F.symmL ℝ x v‖ ≤ A.coordinates.bound * ‖v‖ :=
    ((F.symmL ℝ x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hInv (norm_nonneg _))
  refine ⟨?_, hUpper⟩
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ A.coordinates.bound_pos).2 (by simpa only [mul_comm] using hLow)

/-- On the collar of every ordinary chart, the two norms of the same
coordinate vector differ by a relative factor linear in coordinate distance. -/
theorem exists_inverseChart_relative_norm :
    ∃ L ≥ (0 : ℝ), ∀ i : Fin A.N,
      let e := extChartAt I (A.centre i)
      let K := e '' closedBall (A.centre i) (A.outer i)
      ∀ p ∈ K, ∀ q ∈ K, ∀ v : E,
      ‖plaqueTangentMap I e.symm p v‖ ≤ (1 + L * dist p q) * ‖plaqueTangentMap I e.symm q v‖ := by
  classical
  let e (i : Fin A.N) := extChartAt I (A.centre i)
  let K (i : Fin A.N) := e i '' closedBall (A.centre i) (A.outer i)
  have hK (i : Fin A.N) : IsCompact (K i) :=
    isClosed_closedBall.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt _).mono (A.closedBall_subset_source i))
  have hSub (i : Fin A.N) : K i ⊆ (e i).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (e i).map_source (A.closedBall_subset_source i hx)
  have hSmooth (i : Fin A.N) : ContMDiffOn 𝓘(ℝ, E) I 2 (e i).symm (e i).target :=
    contMDiffOn_extChartAt_symm (A.centre i)
  choose L hL hGram using fun i =>
    exists_gram_norm_sq_dist_bound (isOpen_extChartAt_target (A.centre i)) (hSmooth i) (hK i) (hSub i)
  let C := ∑ i, L i
  let m := A.coordinates.bound⁻¹
  have hm : 0 < m := inv_pos.mpr A.coordinates.bound_pos
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ => hL i
  refine ⟨C / m ^ 2, div_nonneg hC (sq_nonneg _), ?_⟩
  change ∀ i : Fin A.N, ∀ p ∈ K i, ∀ q ∈ K i, ∀ v : E,
    ‖plaqueTangentMap I (e i).symm p v‖ ≤
      (1 + C / m ^ 2 * dist p q) * ‖plaqueTangentMap I (e i).symm q v‖
  intro i p hp q hq v
  have hCi : L i ≤ C :=
    Finset.single_le_sum (fun j _ => hL j) (Finset.mem_univ i)
  have h := norm_le_mul_norm_of_norm_sq_sub_le
    (plaqueTangentMap I (e i).symm p) (plaqueTangentMap I (e i).symm q)
    hm (mul_nonneg (hL i) (dist_nonneg : 0 ≤ dist p q))
    (A.inverseChart_tangent_bounds i hq v).1 (hGram i p hp q hq v)
  refine h.trans (mul_le_mul_of_nonneg_right (add_le_add_right ?_ 1) (norm_nonneg _))
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hCi (sq_nonneg _)) dist_nonneg

end CollaredTangentAtlas

end RenormalisationCLT.Pesin
