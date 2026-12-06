import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Gram–Schmidt with a varying positive quadratic form. -/

open Set Finset
open scoped ContDiff InnerProductSpace

noncomputable section

namespace RenormalisationCLT.PesinCharts

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

/-- The scalar product given by a matrix in a fixed Euclidean space. -/
def gramScalar (G : V →L[ℝ] V) (u v : V) : ℝ := ⟪u, G v⟫_ℝ

/-- Gram–Schmidt for the scalar product specified by `G`. The formula is used
only where the input vectors are independent and the form is positive definite. -/
def gramSchmidtWith (G : V →L[ℝ] V) (f : Fin k → V) (i : Fin k) : V :=
  f i - ∑ j : Set.Iio i,
    (gramScalar G (gramSchmidtWith G f j) (f i) /
      gramScalar G (gramSchmidtWith G f j) (gramSchmidtWith G f j)) • gramSchmidtWith G f j
termination_by i.val
decreasing_by exact j.property

/-- Normalize the vectors obtained by Gram–Schmidt in the specified scalar product. -/
def gramSchmidtNormedWith (G : V →L[ℝ] V) (f : Fin k → V) (i : Fin k) : V :=
  let g := gramSchmidtWith G f i
  (Real.sqrt (gramScalar G g g))⁻¹ • g

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {G : X → (V →L[ℝ] V)} {f : X → Fin k → V} {x : X} {n : WithTop ℕ∞}

private theorem contDiffAt_gramScalar {u v : X → V}
    (hG : ContDiffAt ℝ n G x) (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y => gramScalar (G y) (u y) (v y)) x := by
  exact hu.inner ℝ (hG.clm_apply hv)

/-- The unnormalized vectors depend smoothly on the form and the input vectors
where the denominators in the Gram–Schmidt recursion are nonzero. -/
theorem contDiffAt_gramSchmidtWith (hG : ContDiffAt ℝ n G x)
    (hf : ∀ i, ContDiffAt ℝ n (fun y => f y i) x)
    (hnz : ∀ i, gramScalar (G x) (gramSchmidtWith (G x) (f x) i)
      (gramSchmidtWith (G x) (f x) i) ≠ 0) (i : Fin k) :
    ContDiffAt ℝ n (fun y => gramSchmidtWith (G y) (f y) i) x := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hdef :
        (fun y => gramSchmidtWith (G y) (f y) i) = fun y => f y i - ∑ j : Set.Iio i,
          (gramScalar (G y) (gramSchmidtWith (G y) (f y) j) (f y i) /
            gramScalar (G y) (gramSchmidtWith (G y) (f y) j)
              (gramSchmidtWith (G y) (f y) j)) • gramSchmidtWith (G y) (f y) j :=
      funext fun y => gramSchmidtWith.eq_1 _ _ _
    rw [hdef]
    refine (hf i).sub (ContDiffAt.sum fun j _ => ?_)
    have hj := ih j j.property
    exact ((contDiffAt_gramScalar hG hj (hf i)).div
      (contDiffAt_gramScalar hG hj hj) (hnz j)).smul hj

/-- The normalized vectors depend smoothly on the form and the input vectors
where the Gram–Schmidt squared lengths are all positive. -/
theorem contDiffAt_gramSchmidtNormedWith (hG : ContDiffAt ℝ n G x)
    (hf : ∀ i, ContDiffAt ℝ n (fun y => f y i) x)
    (hpos : ∀ i, 0 < gramScalar (G x) (gramSchmidtWith (G x) (f x) i)
      (gramSchmidtWith (G x) (f x) i)) (i : Fin k) :
    ContDiffAt ℝ n (fun y => gramSchmidtNormedWith (G y) (f y) i) x := by
  have hg := contDiffAt_gramSchmidtWith hG hf (fun i => (hpos i).ne') i
  have hsq := contDiffAt_gramScalar hG hg hg
  exact ((hsq.sqrt (hpos i).ne').inv (Real.sqrt_pos.2 (hpos i)).ne').smul hg

end RenormalisationCLT.PesinCharts
