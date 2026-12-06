import RenormalisationCLT.Pesin.Core.DominatedUnstable
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The linear graph transform (fibre contraction on tangent planes)

For a `DominatedSystem` and a linear map `D : U × S →L U × S` with `‖D‖ ≤ δ` (think:
`D = D h n (p)`), the linearised map `T = J n + D`, `J n (x, y) = (A n x, B n y)`, sends the
graph of any `L : U →L S` with `‖L‖ ≤ 1` onto the graph of a new linear map
`graphTransform n D L` with norm `≤ 1`.  We prove the basic estimates:

* `err_graphTransform`: for any vector `d`,
  `‖(T d).2 - Γ(L) (T d).1‖ ≤ (e^b + 2δ) ‖d.2 - L d.1‖`;
* `norm_graphTransform_sub`: `‖Γ_D(L) - Γ_{D'}(L')‖ ≤ (2/λ)‖D - D'‖ + θ ‖L - L'‖`, with
  `λ = e^a - δ`, `θ = (e^b + 2δ)/λ`.

Here `U` is assumed finite dimensional (used to invert `x ↦ (T (x, L x)).1`).
-/

noncomputable section
namespace RenormalisationCLT.PesinCore
open scoped NNReal
open Filter Topology Metric

namespace DominatedSystem

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] (sys : DominatedSystem U S)

/-- The linear part `J n (x, y) = (A n x, B n y)`. -/
def J (n : ℤ) : U × S →L[ℝ] U × S :=
  ((sys.A n : U →L[ℝ] U).comp (ContinuousLinearMap.fst ℝ U S)).prod
    ((sys.B n).comp (ContinuousLinearMap.snd ℝ U S))

@[simp] theorem J_apply (n : ℤ) (p : U × S) : sys.J n p = (sys.A n p.1, sys.B n p.2) := rfl

/-- `x ↦ (T (x, L x)).1`. -/
def blockM (n : ℤ) (D : U × S →L[ℝ] U × S) (L : U →L[ℝ] S) : U →L[ℝ] U :=
  (ContinuousLinearMap.fst ℝ U S).comp
    ((sys.J n + D).comp ((ContinuousLinearMap.id ℝ U).prod L))

/-- `x ↦ (T (x, L x)).2`. -/
def blockN (n : ℤ) (D : U × S →L[ℝ] U × S) (L : U →L[ℝ] S) : U →L[ℝ] S :=
  (ContinuousLinearMap.snd ℝ U S).comp
    ((sys.J n + D).comp ((ContinuousLinearMap.id ℝ U).prod L))

theorem blockM_apply (n : ℤ) (D : U × S →L[ℝ] U × S) (L : U →L[ℝ] S) (x : U) :
    sys.blockM n D L x = ((sys.J n + D) (x, L x)).1 := rfl

theorem blockN_apply (n : ℤ) (D : U × S →L[ℝ] U × S) (L : U →L[ℝ] S) (x : U) :
    sys.blockN n D L x = ((sys.J n + D) (x, L x)).2 := rfl

/-- The graph transform: `T (graph L) = graph (graphTransform n D L)`. -/
def graphTransform (n : ℤ) (D : U × S →L[ℝ] U × S) (L : U →L[ℝ] S) : U →L[ℝ] S :=
  (sys.blockN n D L).comp (ContinuousLinearMap.inverse (sys.blockM n D L))

/-- `λ = e^a - δ`. -/
def lam : ℝ := Real.exp sys.a - sys.δ

/-- `θ = (e^b + 2δ) / (e^a - δ)`, the contraction rate of the graph transform. -/
def theta : ℝ := (Real.exp sys.b + 2 * sys.δ) / sys.lam

variable {sys}

theorem norm_graph_vec_le {L : U →L[ℝ] S} (hL : ‖L‖ ≤ 1) (x : U) : ‖((x, L x) : U × S)‖ ≤ ‖x‖ := by
  rw [Prod.norm_def]
  refine max_le le_rfl ?_
  calc ‖L x‖ ≤ ‖L‖ * ‖x‖ := L.le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = ‖x‖ := one_mul _

theorem norm_graph_vec {L : U →L[ℝ] S} (hL : ‖L‖ ≤ 1) (x : U) : ‖((x, L x) : U × S)‖ = ‖x‖ :=
  le_antisymm (norm_graph_vec_le hL x) (by rw [Prod.norm_def]; exact le_max_left _ _)

variable {n : ℤ} {D D' : U × S →L[ℝ] U × S} {L L' : U →L[ℝ] S}

theorem blockM_lower (hD : ‖D‖ ≤ sys.δ) (hL : ‖L‖ ≤ 1) (x : U) :
    sys.lam * ‖x‖ ≤ ‖sys.blockM n D L x‖ := by
  have e : sys.blockM n D L x = sys.A n x + (D (x, L x)).1 := by
    simp [blockM_apply]
  rw [e, lam]
  have h1 := sys.norm_A_ge n x
  have h2 : ‖(D (x, L x)).1‖ ≤ sys.δ * ‖x‖ :=
    calc ‖(D (x, L x)).1‖ ≤ ‖D (x, L x)‖ := norm_fst_le _
      _ ≤ ‖D‖ * ‖((x, L x) : U × S)‖ := D.le_opNorm _
      _ ≤ sys.δ * ‖x‖ := mul_le_mul hD (norm_graph_vec_le hL x) (norm_nonneg _)
          sys.δ.coe_nonneg
  have h3 := norm_sub_norm_le (sys.A n x) (-(D (x, L x)).1)
  rw [sub_neg_eq_add, norm_neg] at h3
  nlinarith

theorem norm_blockN_le (hD : ‖D‖ ≤ sys.δ) (hL : ‖L‖ ≤ 1) (x : U) :
    ‖sys.blockN n D L x‖ ≤ (Real.exp sys.b + sys.δ) * ‖x‖ := by
  have e : sys.blockN n D L x = sys.B n (L x) + (D (x, L x)).2 := by
    simp [blockN_apply]
  rw [e]
  have h1 : ‖sys.B n (L x)‖ ≤ Real.exp sys.b * ‖x‖ :=
    (sys.norm_B_le n _).trans (mul_le_mul_of_nonneg_left
      ((L.le_opNorm x).trans (by nlinarith [norm_nonneg x])) (Real.exp_pos _).le)
  have h2 : ‖(D (x, L x)).2‖ ≤ sys.δ * ‖x‖ :=
    calc ‖(D (x, L x)).2‖ ≤ ‖D (x, L x)‖ := norm_snd_le _
      _ ≤ ‖D‖ * ‖((x, L x) : U × S)‖ := D.le_opNorm _
      _ ≤ sys.δ * ‖x‖ := mul_le_mul hD (norm_graph_vec_le hL x) (norm_nonneg _)
          sys.δ.coe_nonneg
  calc _ ≤ ‖sys.B n (L x)‖ + ‖(D (x, L x)).2‖ := norm_add_le _ _
    _ ≤ _ := by linarith

variable [FiniteDimensional ℝ U]

theorem exists_equiv_blockM (r : sys.Rate) (hD : ‖D‖ ≤ sys.δ) (hL : ‖L‖ ≤ 1) :
    ∃ e : U ≃L[ℝ] U, (e : U →L[ℝ] U) = sys.blockM n D L := by
  have hpos : 0 < sys.lam := r.pos
  have inj : Function.Injective (sys.blockM n D L : U →ₗ[ℝ] U) := by
    intro x y hxy
    have h := blockM_lower (n := n) hD hL (x - y)
    simp only [ContinuousLinearMap.coe_coe] at hxy
    rw [map_sub, hxy, sub_self, norm_zero] at h
    have : ‖x - y‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x - y)]) (norm_nonneg _)
    exact sub_eq_zero.1 (norm_eq_zero.1 this)
  refine ⟨(LinearEquiv.ofInjectiveEndo _ inj).toContinuousLinearEquiv, ?_⟩
  ext x
  simp [LinearEquiv.coe_ofInjectiveEndo]

theorem blockM_inverse (r : sys.Rate) (hD : ‖D‖ ≤ sys.δ) (hL : ‖L‖ ≤ 1) (X : U) :
    sys.blockM n D L (ContinuousLinearMap.inverse (sys.blockM n D L) X) = X := by
  obtain ⟨e, he⟩ := exists_equiv_blockM (n := n) r hD hL
  rw [← he, ContinuousLinearMap.inverse_equiv]
  simp

theorem inverse_blockM (r : sys.Rate) (hD : ‖D‖ ≤ sys.δ) (hL : ‖L‖ ≤ 1) (x : U) :
    ContinuousLinearMap.inverse (sys.blockM n D L) (sys.blockM n D L x) = x := by
  obtain ⟨e, he⟩ := exists_equiv_blockM (n := n) r hD hL
  rw [← he, ContinuousLinearMap.inverse_equiv]
  simp

theorem norm_inverse_blockM (r : sys.Rate) (hD : ‖D‖ ≤ sys.δ) (hL : ‖L‖ ≤ 1) (X : U) :
    sys.lam * ‖ContinuousLinearMap.inverse (sys.blockM n D L) X‖ ≤ ‖X‖ := by
  have := blockM_lower (n := n) hD hL (ContinuousLinearMap.inverse (sys.blockM n D L) X)
  rwa [blockM_inverse r hD hL] at this

theorem graphTransform_blockM (r : sys.Rate) (hD : ‖D‖ ≤ sys.δ) (hL : ‖L‖ ≤ 1) (x : U) :
    sys.graphTransform n D L (sys.blockM n D L x) = sys.blockN n D L x := by
  simp only [graphTransform, ContinuousLinearMap.comp_apply, inverse_blockM r hD hL]

/-- The graph of `L` is mapped into the graph of `graphTransform n D L`. -/
theorem graphTransform_graph (r : sys.Rate) (hD : ‖D‖ ≤ sys.δ) (hL : ‖L‖ ≤ 1) (x : U) :
    ((sys.J n + D) (x, L x)).2 = sys.graphTransform n D L ((sys.J n + D) (x, L x)).1 := by
  rw [← blockM_apply, graphTransform_blockM r hD hL, blockN_apply]

theorem norm_graphTransform_le (r : sys.Rate) (hD : ‖D‖ ≤ sys.δ) (hL : ‖L‖ ≤ 1) :
    ‖sys.graphTransform n D L‖ ≤ 1 := by
  have hpos : 0 < sys.lam := r.pos
  have hgap : Real.exp sys.b + sys.δ ≤ sys.lam := by rw [lam]; linarith [r.gap']
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => ?_
  set x := ContinuousLinearMap.inverse (sys.blockM n D L) X
  have hX : X = sys.blockM n D L x := (blockM_inverse r hD hL X).symm
  have h1 := norm_inverse_blockM (n := n) r hD hL X
  rw [hX, graphTransform_blockM r hD hL, ← hX, one_mul]
  have h2 := norm_blockN_le (n := n) hD hL x
  have h3 : (Real.exp sys.b + sys.δ) * ‖x‖ ≤ sys.lam * ‖x‖ :=
    mul_le_mul_of_nonneg_right hgap (norm_nonneg _)
  linarith

/-- **Error propagation.** -/
theorem err_graphTransform (r : sys.Rate) (hD : ‖D‖ ≤ sys.δ) (hL : ‖L‖ ≤ 1) (d : U × S) :
    ‖((sys.J n + D) d).2 - sys.graphTransform n D L ((sys.J n + D) d).1‖ ≤
      (Real.exp sys.b + 2 * sys.δ) * ‖d.2 - L d.1‖ := by
  set e := d.2 - L d.1
  have hd : d = (d.1, L d.1) + (0, e) := by ext <;> simp [e]
  have hΓ := graphTransform_graph (n := n) r hD hL d.1
  have key : ((sys.J n + D) d).2 - sys.graphTransform n D L ((sys.J n + D) d).1 =
      (sys.B n e + (D (0, e)).2) - sys.graphTransform n D L (D (0, e)).1 := by
    conv_lhs => rw [hd, map_add, Prod.snd_add, Prod.fst_add, map_add, ← hΓ]
    simp only [add_apply, J_apply, map_zero, Prod.fst_add, Prod.snd_add,
      zero_add]
    abel
  rw [key]
  have hΓn := norm_graphTransform_le (n := n) r hD hL
  have hDe : ‖D (0, e)‖ ≤ sys.δ * ‖e‖ := by
    calc ‖D (0, e)‖ ≤ ‖D‖ * ‖((0, e) : U × S)‖ := D.le_opNorm _
      _ = ‖D‖ * ‖e‖ := by rw [Prod.norm_def]; simp
      _ ≤ sys.δ * ‖e‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  have h1 := sys.norm_B_le n e
  have h2 : ‖(D (0, e)).2‖ ≤ sys.δ * ‖e‖ := (norm_snd_le _).trans hDe
  have h3 : ‖sys.graphTransform n D L (D (0, e)).1‖ ≤ sys.δ * ‖e‖ :=
    calc _ ≤ ‖sys.graphTransform n D L‖ * ‖(D (0, e)).1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖(D (0, e)).1‖ := mul_le_mul_of_nonneg_right hΓn (norm_nonneg _)
      _ ≤ sys.δ * ‖e‖ := by rw [one_mul]; exact (norm_fst_le _).trans hDe
  calc _ ≤ ‖sys.B n e + (D (0, e)).2‖ + ‖sys.graphTransform n D L (D (0, e)).1‖ :=
        norm_sub_le _ _
    _ ≤ ‖sys.B n e‖ + ‖(D (0, e)).2‖ + ‖sys.graphTransform n D L (D (0, e)).1‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ _ := by linarith

/-- Contraction in the plane variable. -/
theorem norm_graphTransform_sub_L (r : sys.Rate) (hD : ‖D‖ ≤ sys.δ) (hL : ‖L‖ ≤ 1)
    (hL' : ‖L'‖ ≤ 1) :
    ‖sys.graphTransform n D L - sys.graphTransform n D L'‖ ≤ sys.theta * ‖L - L'‖ := by
  have hpos : 0 < sys.lam := r.pos
  have hc : 0 ≤ Real.exp sys.b + 2 * sys.δ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by rw [theta]; positivity) fun X => ?_
  set x := ContinuousLinearMap.inverse (sys.blockM n D L) X
  have hX : X = ((sys.J n + D) (x, L x)).1 := (blockM_inverse r hD hL X).symm
  have hY : sys.graphTransform n D L X = ((sys.J n + D) (x, L x)).2 := by
    rw [hX]; exact (graphTransform_graph r hD hL x).symm
  have h1 := norm_inverse_blockM (n := n) r hD hL X
  have herr := err_graphTransform (n := n) r hD hL' ((x, L x) : U × S)
  rw [← hX, ← hY] at herr
  have h2 : ‖L x - L' x‖ ≤ ‖L - L'‖ * ‖x‖ := by
    rw [← sub_apply]; exact ContinuousLinearMap.le_opNorm _ _
  have h3 : ‖x‖ ≤ ‖X‖ / sys.lam := by rw [le_div_iff₀ hpos]; linarith
  rw [sub_apply, theta]
  calc _ ≤ (Real.exp sys.b + 2 * sys.δ) * ‖L x - L' x‖ := herr
    _ ≤ (Real.exp sys.b + 2 * sys.δ) * (‖L - L'‖ * (‖X‖ / sys.lam)) := by
        gcongr; exact h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    _ = _ := by ring

/-- Lipschitz dependence on the linearisation. -/
theorem norm_graphTransform_sub_D (r : sys.Rate) (hD : ‖D‖ ≤ sys.δ) (hD' : ‖D'‖ ≤ sys.δ)
    (hL : ‖L‖ ≤ 1) :
    ‖sys.graphTransform n D L - sys.graphTransform n D' L‖ ≤ 2 / sys.lam * ‖D - D'‖ := by
  have hpos : 0 < sys.lam := r.pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  set x := ContinuousLinearMap.inverse (sys.blockM n D' L) X
  have hX : X = ((sys.J n + D') (x, L x)).1 := (blockM_inverse r hD' hL X).symm
  have hY : sys.graphTransform n D' L X = ((sys.J n + D') (x, L x)).2 := by
    rw [hX]; exact (graphTransform_graph r hD' hL x).symm
  have h1 := norm_inverse_blockM (n := n) r hD' hL X
  set w := (D - D') (x, L x)
  have hsplit : (sys.J n + D) (x, L x) = (sys.J n + D') (x, L x) + w := by
    simp only [w, add_apply, sub_apply]; abel
  have hG := graphTransform_graph (n := n) r hD hL x
  rw [hsplit, Prod.snd_add, Prod.fst_add, ← hX, ← hY, map_add] at hG
  have key : sys.graphTransform n D L X - sys.graphTransform n D' L X =
      w.2 - sys.graphTransform n D L w.1 := by
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_comm w.2, hG]
  rw [sub_apply, key]
  have hw : ‖w‖ ≤ ‖D - D'‖ * ‖x‖ := by
    calc ‖w‖ ≤ ‖D - D'‖ * ‖((x, L x) : U × S)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖D - D'‖ * ‖x‖ := by rw [norm_graph_vec hL]
  have hΓn := norm_graphTransform_le (n := n) r hD hL
  have h3 : ‖sys.graphTransform n D L w.1‖ ≤ ‖w‖ :=
    calc _ ≤ ‖sys.graphTransform n D L‖ * ‖w.1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖w‖ := mul_le_mul hΓn (norm_fst_le _) (norm_nonneg _) zero_le_one
      _ = ‖w‖ := one_mul _
  have h4 : ‖x‖ ≤ ‖X‖ / sys.lam := by rw [le_div_iff₀ hpos]; linarith
  calc ‖w.2 - sys.graphTransform n D L w.1‖ ≤ ‖w.2‖ + ‖sys.graphTransform n D L w.1‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ‖w‖ := by linarith [norm_snd_le w]
    _ ≤ 2 * (‖D - D'‖ * (‖X‖ / sys.lam)) := by
        gcongr; exact hw.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _))
    _ = 2 / sys.lam * ‖D - D'‖ * ‖X‖ := by ring

theorem norm_graphTransform_sub (r : sys.Rate) (hD : ‖D‖ ≤ sys.δ) (hD' : ‖D'‖ ≤ sys.δ)
    (hL : ‖L‖ ≤ 1) (hL' : ‖L'‖ ≤ 1) :
    ‖sys.graphTransform n D L - sys.graphTransform n D' L'‖ ≤
      2 / sys.lam * ‖D - D'‖ + sys.theta * ‖L - L'‖ := by
  have e : sys.graphTransform n D L - sys.graphTransform n D' L' =
      (sys.graphTransform n D L - sys.graphTransform n D' L) +
        (sys.graphTransform n D' L - sys.graphTransform n D' L') := by abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_graphTransform_sub_D r hD hD' hL)
    (norm_graphTransform_sub_L r hD' hL hL'))

end DominatedSystem
end RenormalisationCLT.PesinCore
