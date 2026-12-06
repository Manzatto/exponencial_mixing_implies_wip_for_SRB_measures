import RenormalisationCLT.Pesin.Charts.FramePivotVectors
import RenormalisationCLT.Pesin.Charts.GramSchmidtOrthogonality
import RenormalisationCLT.Pesin.Unstable.ChartsHolder

/-! Smooth dependence of the normalized pivot vectors on the projection and form. -/

open Set Metric
open scoped ContDiff Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace RenormalisationCLT.PesinCharts

open PesinUnstable.Charts

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The Euclidean action as a continuous linear map of the matrix parameter. -/
def matrixCLM : Mat d →L[ℝ] (Eu d →L[ℝ] Eu d) :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toAlgEquiv.toLinearMap.toContinuousLinearMap

theorem matrixCLM_apply (M : Mat d) : matrixCLM M = Matrix.toEuclideanCLM (𝕜 := ℝ) M := rfl

/-- One vector of the adapted frame, computed from a fixed pivot. -/
def pivotFrameVector (b : Fin d → Bool) (i : Fin d) (z : Mat d × Mat d) : Eu d :=
  gramSchmidtNormedWith (matrixCLM z.2) (splitPivotVector z.1 b) i

private theorem gramScalar_matrixCLM_symm (M : Mat d) (hM : star M = M) (u v : Eu d) :
    gramScalar (matrixCLM M) u v = gramScalar (matrixCLM M) v u := by
  have hAdj : (matrixCLM M).adjoint = matrixCLM M := by
    rw [matrixCLM_apply]
    change star (Matrix.toEuclideanCLM (𝕜 := ℝ) M) = _
    rw [← map_star, hM]
  change ⟪u, matrixCLM M v⟫_ℝ = ⟪v, matrixCLM M u⟫_ℝ
  calc
    _ = ⟪u, (matrixCLM M).adjoint v⟫_ℝ := by rw [hAdj]
    _ = _ := by rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- The frame formula is smooth at each nonsingular pivot for a positive
self-adjoint form. -/
theorem contDiffAt_pivotFrameVector (b : Fin d → Bool) (i : Fin d) {z : Mat d × Mat d}
    (hDet : (splitColumns z.1 b).det ≠ 0) (hSymm : star z.2 = z.2)
    (hPos : ∀ v ≠ 0, 0 < gramScalar (matrixCLM z.2) v v) :
    ContDiffAt ℝ ∞ (pivotFrameVector b i) z := by
  have hG : ContDiffAt ℝ ∞ (fun w : Mat d × Mat d => matrixCLM w.2) z :=
    matrixCLM.contDiff.contDiffAt.comp z contDiff_snd.contDiffAt
  have hV (j : Fin d) : ContDiffAt ℝ ∞ (fun w : Mat d × Mat d => splitPivotVector w.1 b j) z := by
    let v := EuclideanSpace.single j (1 : ℝ)
    have hEval : ContDiff ℝ ∞ (fun w : Mat d => matrixCLM w v) :=
      matrixCLM.contDiff.clm_apply contDiff_const
    have heq : (fun w : Mat d × Mat d => splitPivotVector w.1 b j) =
        fun w => matrixCLM (if b j then w.1 else 1 - w.1) v :=
      funext fun w => by rw [matrixCLM_apply]; exact splitPivotVector_eq w.1 b j
    rw [heq]
    by_cases hb : b j = true
    · simp only [hb, ite_true]
      exact hEval.contDiffAt.comp z contDiff_fst.contDiffAt
    · simp only [ite_eq_right hb]
      exact hEval.contDiffAt.comp z (contDiff_const.sub contDiff_fst).contDiffAt
  exact contDiffAt_gramSchmidtNormedWith hG hV
    (gramSchmidtNormedWith_spec _ _ (gramScalar_matrixCLM_symm _ hSymm) hPos
      (splitPivotVector_independent hDet)).1 i

/-- The parameter set where the form is uniformly positive and the given
pivot is bounded away from singularity. -/
def pivotParameterSet (b : Fin d → Bool) (L a : ℝ) : Set (Mat d × Mat d) :=
  {z | ‖z‖ ≤ L ∧ a ≤ |(splitColumns z.1 b).det| ∧ star z.2 = z.2 ∧
    ∀ v, ‖v‖ ^ 2 / 2 ≤ gramScalar (matrixCLM z.2) v v}

/-- The pivot vectors are Lipschitz as functions of their parameters on
bounded sets of projections and forms with uniform nondegeneracy. -/
theorem exists_pivotFrameVector_lipschitz (b : Fin d → Bool) (i : Fin d) (L : ℝ)
    {a : ℝ} (ha : 0 < a) :
    ∃ B ≥ (0 : ℝ), HolderOn (pivotFrameVector b i) (pivotParameterSet b L a) B 1 := by
  let K := pivotParameterSet b L a
  have hSplit : Continuous fun P : Mat d => splitColumns P b := by
    apply continuous_matrix
    intro i j
    rw [show (fun P : Mat d => splitColumns P b i j) =
      (fun P => if b j then P i j else (1 - P) i j) from funext (fun P => splitColumns_apply P b i j)]
    by_cases hb : b j = true
    · simp only [hb, ite_true]
      exact continuous_id.matrix_elem i j
    · simp only [ite_eq_right hb]
      exact (continuous_const.sub continuous_id).matrix_elem i j
  have hDet : Continuous fun z : Mat d × Mat d => |(splitColumns z.1 b).det| :=
    (hSplit.comp continuous_fst).matrix_det.abs
  have hClosed : IsClosed K := by
    rw [show K = closedBall (0 : Mat d × Mat d) L ∩
        ({z | a ≤ |(splitColumns z.1 b).det|} ∩ ({z | star z.2 = z.2} ∩
          ⋂ v : Eu d, {z | ‖v‖ ^ 2 / 2 ≤ gramScalar (matrixCLM z.2) v v})) by
      ext z
      simp only [K, pivotParameterSet, Set.mem_ofPred_eq, mem_inter_iff, mem_closedBall_zero_iff, mem_iInter]]
    refine isClosed_closedBall.inter ((isClosed_le continuous_const hDet).inter
      ((isClosed_eq (continuous_star.comp continuous_snd) continuous_snd).inter
        (isClosed_iInter fun v : Eu d => ?_)))
    exact isClosed_le continuous_const
      (continuous_const.inner (((matrixCLM.continuous.comp continuous_snd).clm_apply continuous_const)))
  have hK : IsCompact K := (isCompact_closedBall (0 : Mat d × Mat d) L).of_isClosed_subset hClosed
    (fun _ hz => mem_closedBall_zero_iff.mpr hz.1)
  have hSm (z : Mat d × Mat d) (hz : z ∈ K) : ContDiffAt ℝ 1 (pivotFrameVector b i) z := by
    have hD : (splitColumns z.1 b).det ≠ 0 := abs_pos.mp (ha.trans_le hz.2.1)
    have hPos (v : Eu d) (hv : v ≠ 0) : 0 < gramScalar (matrixCLM z.2) v v :=
      (div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)) (by norm_num)).trans_le (hz.2.2.2 v)
    exact (contDiffAt_pivotFrameVector b i hD hz.2.2.1 hPos).of_le (by simp)
  have hCont : ContinuousOn (pivotFrameVector b i) K :=
    fun z hz => (hSm z hz).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.bddAbove_image hCont.norm
  exact exists_holderOn_of_isCompact one_pos hK
    (fun z hz => LocHolderAt.of_contDiffAt (hSm z hz) le_rfl) (fun z hz => hB (mem_image_of_mem _ hz))

end RenormalisationCLT.PesinCharts
