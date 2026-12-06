import RenormalisationCLT.Pesin.Charts.FramePivots
import RenormalisationCLT.Pesin.Charts.LinearData

/-! Bases of the two invariant summands obtained from a pivot with nonzero determinant. -/

open Set Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.PesinCharts

private abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The column of the pivot matrix, regarded as a vector in the Euclidean model. -/
def splitPivotVector (P : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → Bool) (i : Fin d) : Eu d :=
  act (splitColumns P b) (EuclideanSpace.single i 1)

theorem splitPivotVector_eq (P : Matrix (Fin d) (Fin d) ℝ) (b : Fin d → Bool) (i : Fin d) :
    splitPivotVector P b i = act (if b i then P else 1 - P) (EuclideanSpace.single i 1) := by
  apply WithLp.ofLp_injective
  rw [splitPivotVector]
  have h₁ := Matrix.toEuclideanCLM_toLp (splitColumns P b) (Pi.single i (1 : ℝ))
  have h₂ := Matrix.toEuclideanCLM_toLp (if b i then P else 1 - P) (Pi.single i (1 : ℝ))
  change act (splitColumns P b) (EuclideanSpace.single i 1) = _ at h₁
  change act (if b i then P else 1 - P) (EuclideanSpace.single i 1) = _ at h₂
  rw [h₁, h₂]
  funext j
  simp only [mulVec_single_one]
  change splitColumns P b j i = (if b i then P else 1 - P) j i
  rw [splitColumns_apply]
  split_ifs <;> rfl

theorem splitPivotVector_independent {P : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → Bool}
    (h : (splitColumns P b).det ≠ 0) : LinearIndependent ℝ (splitPivotVector P b) := by
  let A := splitColumns P b
  have hLeft : Function.LeftInverse (act A⁻¹) (act A) := act_inv_act h
  have hInd := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.linearIndependent.map'
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).toLinearMap (LinearMap.ker_eq_bot.mpr hLeft.injective)
  convert hInd using 1
  funext i
  change act A (EuclideanSpace.single i 1) = act A ((EuclideanSpace.basisFun (Fin d) ℝ) i)
  rw [EuclideanSpace.basisFun_apply]

theorem act_projection_splitPivotVector {P : Matrix (Fin d) (Fin d) ℝ} {b : Fin d → Bool}
    (hP : P * P = P) (i : Fin d) :
    act P (splitPivotVector P b i) = if b i then splitPivotVector P b i else 0 := by
  rw [splitPivotVector_eq]
  split_ifs with hi
  · rw [← act_mul, hP]
  · rw [← act_mul, mul_sub, mul_one, hP, sub_self]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix (Fin d) (Fin d) ℝ)
      (EuclideanSpace.single i 1) = 0
    rw [map_zero]
    rfl

variable {X : Type*} [MeasurableSpace X] {du ds : ℕ} {T : X ≃ᵐ X} {μ : MeasureTheory.Measure X}
    {A : X → Matrix (Fin d) (Fin d) ℝ} {lam ε : ℝ}
    (D : LyapunovLinearData T μ A lam ε du ds)

private theorem act_projection_frame (x : D.reg) (z : Eu du × Eu ds) :
    act (D.projection x) (D.frame x z) = D.frame x (z.1, 0) := by
  have heq : z = (z.1, 0) + (0, z.2) := by ext <;> simp
  conv_lhs => rw [heq]
  rw [(D.frame x).map_add]
  have hAdd (u v : Eu d) : act (D.projection x) (u + v) =
      act (D.projection x) u + act (D.projection x) v := (Matrix.toEuclideanCLM (𝕜 := ℝ) (D.projection x)).map_add u v
  rw [hAdd, D.frame_eq_of_unstable, D.frame_zero_of_cs, add_zero]

/-- The Boolean split has exactly the unstable dimension many true indices,
and the centre-stable dimension many false indices. -/
theorem splitPivotVector_card {b : Fin d → Bool} (x : D.reg)
    (hd : du + ds = d) (hb : (splitColumns (D.projection x) b).det ≠ 0) :
    Fintype.card {i : Fin d // b i = true} = du ∧
      Fintype.card {i : Fin d // ¬ b i = true} = ds := by
  let U := {i : Fin d // b i = true}
  let S := {i : Fin d // ¬ b i = true}
  let w := splitPivotVector (D.projection x) b
  let Q := D.frame x
  have hU (i : U) : (Q.symm (w i)).2 = 0 := by
    have h := act_projection_frame D x (Q.symm (w i))
    change act (D.projection x) (Q (Q.symm (w i))) = Q ((Q.symm (w i)).1, 0) at h
    rw [Q.apply_symm_apply, act_projection_splitPivotVector (D.projection_idem x x.property),
      ite_eq_left i.property] at h
    have h' := Q.injective ((Q.apply_symm_apply (w i)).trans h)
    exact congrArg Prod.snd h'
  have hS (i : S) : (Q.symm (w i)).1 = 0 := by
    have h := act_projection_frame D x (Q.symm (w i))
    change act (D.projection x) (Q (Q.symm (w i))) = Q ((Q.symm (w i)).1, 0) at h
    rw [Q.apply_symm_apply, act_projection_splitPivotVector (D.projection_idem x x.property),
      ite_eq_right i.property] at h
    have h' := Q.injective (h.symm.trans Q.map_zero.symm)
    exact congrArg Prod.fst h'
  have hUind : LinearIndependent ℝ (fun i : U => (Q.symm (w i)).1) := by
    have hInd : LinearIndependent ℝ (w ∘ (Subtype.val : U → Fin d)) :=
      (splitPivotVector_independent hb).comp _ Subtype.val_injective
    let L := Q.toLinearEquiv.toLinearMap.comp (LinearMap.inl ℝ (Eu du) (Eu ds))
    have heq : (L ∘ (fun i : U => (Q.symm (w i)).1)) = w ∘ Subtype.val := by
      funext i
      change Q ((Q.symm (w i)).1, 0) = w i
      rw [← hU i, Prod.eta, Q.apply_symm_apply]
    rw [← heq] at hInd
    exact hInd.of_comp L
  have hSind : LinearIndependent ℝ (fun i : S => (Q.symm (w i)).2) := by
    have hInd : LinearIndependent ℝ (w ∘ (Subtype.val : S → Fin d)) :=
      (splitPivotVector_independent hb).comp _ Subtype.val_injective
    let L := Q.toLinearEquiv.toLinearMap.comp (LinearMap.inr ℝ (Eu du) (Eu ds))
    have heq : (L ∘ (fun i : S => (Q.symm (w i)).2)) = w ∘ Subtype.val := by
      funext i
      change Q (0, (Q.symm (w i)).2) = w i
      rw [← hS i, Prod.eta, Q.apply_symm_apply]
    rw [← heq] at hInd
    exact hInd.of_comp L
  have hUD : Fintype.card U ≤ du := hUind.fintype_card_le_finrank.trans_eq finrank_euclideanSpace_fin
  have hSD : Fintype.card S ≤ ds := hSind.fintype_card_le_finrank.trans_eq finrank_euclideanSpace_fin
  have hSum : Fintype.card U + Fintype.card S = d := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl (fun i : Fin d => b i = true)),
      Fintype.card_fin]
  change Fintype.card U = du ∧ Fintype.card S = ds
  omega

end RenormalisationCLT.PesinCharts
