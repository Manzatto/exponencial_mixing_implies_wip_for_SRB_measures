import RenormalisationCLT.Pesin.Charts.AtlasBounds
import RenormalisationCLT.Pesin.Oseledets.DerivativeCocycle

/-! Hölder estimates for matrix generators on fixed pairs of selected charts. -/

open Bundle Set Metric Manifold
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.Pesin.CollaredTangentAtlas

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] [MeasurableSpace M]
  {μ : MeasureTheory.Measure M} (C : CollaredTangentAtlas I μ) {d : ℕ}

/-- The derivative cocycle in the selected coordinates is Hölder between points
whose input and output chart labels coincide. -/
theorem exists_matrixDerivative_holder {β : ℝ} {T : M → M}
    (hT : IsC1PlusHolder I I β T) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    ∃ B ≥ (0 : ℝ), ∀ x y, C.pick y = C.pick x → C.pick (T y) = C.pick (T x) →
      ‖C.coordinates.matrixDerivative J T x - C.coordinates.matrixDerivative J T y‖ ≤
        B * dist x y ^ β := by
  classical
  have hCollars (i : Fin C.N) := C.exists_lipschitzOn_collar i (C.inner_lt_outer i)
  choose L hLone hL using hCollars
  have hLocal (i j : Fin C.N) := C.exists_chartRep_bounds hT hβ hβ1 i j
  choose r hr A hA hBounds using hLocal
  let AH := ∑ p : Fin C.N × Fin C.N, A p.1 p.2
  let LH := 1 + ∑ i, L i
  have hA0 : 0 ≤ AH := Finset.sum_nonneg fun p _ => hA p.1 p.2
  have hAi (i j : Fin C.N) : A i j ≤ AH :=
    Finset.single_le_sum (f := fun p : Fin C.N × Fin C.N => A p.1 p.2)
      (fun p _ => hA p.1 p.2) (Finset.mem_univ (i, j))
  have hLi (i : Fin C.N) : L i ≤ LH := (Finset.single_le_sum (f := L)
    (fun i _ => zero_le_one.trans (hLone i)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hLH : 0 ≤ LH := add_nonneg zero_le_one
    (Finset.sum_nonneg fun i _ => zero_le_one.trans (hLone i))
  let U := ‖(J : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖
  let V := ‖(J.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖
  refine ⟨U * (AH * LH ^ β) * V, by positivity, ?_⟩
  intro x y hxy hTxy
  let i := C.pick x
  let j := C.pick (T x)
  let φ := extChartAt I (C.centre i)
  let f := chartRep I T (C.centre i) (C.centre j)
  let S := closedBall (C.centre i) (C.outer i) ∩ T ⁻¹' closedBall (C.centre j) (C.outer j)
  have hin (z : M) : z ∈ closedBall (C.centre (C.pick z)) (C.inner (C.pick z)) :=
    ball_subset_closedBall (C.pick_mem z)
  have hout (z : M) : z ∈ closedBall (C.centre (C.pick z)) (C.outer (C.pick z)) :=
    closedBall_subset_closedBall (C.inner_lt_outer (C.pick z)).le (hin z)
  have hxS : x ∈ S := ⟨hout x, hout (T x)⟩
  have hyS : y ∈ S := by
    refine ⟨by simpa only [hxy] using hout y, ?_⟩
    change T y ∈ closedBall (C.centre j) (C.outer j)
    simpa only [hTxy] using hout (T y)
  have hxU : φ x ∈ cthickening (r i j) (φ '' S) :=
    self_subset_cthickening _ (mem_image_of_mem φ hxS)
  have hyU : φ y ∈ cthickening (r i j) (φ '' S) :=
    self_subset_cthickening _ (mem_image_of_mem φ hyS)
  have hD : ‖fderiv ℝ f (φ x) - fderiv ℝ f (φ y)‖ ≤
      A i j * ‖φ x - φ y‖ ^ β :=
    (hBounds i j).2.2 _ hxU _ hyU
  have hdist : ‖φ x - φ y‖ ≤ LH * dist x y := by
    rw [← dist_eq_norm]
    have hyi : y ∈ closedBall (C.centre i) (C.inner i) := by simpa only [hxy] using hin y
    exact (hL i y hyi x (hin x)).trans (mul_le_mul_of_nonneg_right (hLi i) dist_nonneg)
  have hrpow := Real.rpow_le_rpow (norm_nonneg _) hdist hβ.le
  rw [Real.mul_rpow hLH dist_nonneg] at hrpow
  have hderiv : ‖C.coordinates.derivative T x - C.coordinates.derivative T y‖ ≤
      AH * (LH ^ β * dist x y ^ β) := by
    rw [C.derivative_eq_fderiv_chartRep hT.contMDiff x,
      C.derivative_eq_fderiv_chartRep hT.contMDiff y, hxy, hTxy]
    exact hD.trans (mul_le_mul (hAi i j) hrpow (Real.rpow_nonneg (norm_nonneg _) _) hA0)
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_sub]
  dsimp only [BorelTangentCoordinates.matrixDerivative]
  rw [StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply,
    ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
  calc
    _ ≤ U * ‖(C.coordinates.derivative T x - C.coordinates.derivative T y).comp
        (J.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ U * ((AH * (LH ^ β * dist x y ^ β)) * V) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hderiv (norm_nonneg _))
    _ = _ := by ring

end RenormalisationCLT.Pesin.CollaredTangentAtlas
