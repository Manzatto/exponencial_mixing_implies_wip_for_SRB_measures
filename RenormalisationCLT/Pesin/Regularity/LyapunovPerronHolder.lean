import RenormalisationCLT.Pesin.Regularity.BoundedSequenceHolder
import RenormalisationCLT.Pesin.Regularity.HigherHolderInverse
import RenormalisationCLT.Pesin.Regularity.LyapunovPerronRegularity

/-! The existing Lyapunov–Perron orbit preserves the fractional order
of regularity of the operator on bounded sequences. -/

open Set Function BoundedContinuousFunction
open scoped BoundedContinuousFunction ContDiff NNReal

noncomputable section

namespace RenormalisationCLT.PesinCore

open PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exists_contDiffLocHolder_inverse_id_sub {f : E → E} {q : ℝ≥0} {k : ℕ} {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hLip : LipschitzWith q f) (hq : q < 1)
    (hf : ∀ x, ContDiffLocHolderAt (k + 1) α f x) :
    ∃ e : E ≃ₜ E, (∀ x, e x = x - f x) ∧
      ∀ y, ContDiffLocHolderAt (k + 1) α e.symm y := by
  have hOne : (1 : ℕ∞ω) ≤ (↑(k + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast Nat.succ_pos k
  obtain ⟨e, he, _⟩ := exists_contDiff_inverse_id_sub hLip hq hOne (contDiff_iff_contDiffAt.mpr fun x => (hf x).contDiffAt)
  refine ⟨e, he, fun y => ?_⟩
  let x := e.symm y
  let negL := -(ContinuousLinearMap.id ℝ E)
  have hid : ContDiffLocHolderAt (k + 1) α (id : E → E) x :=
    ContDiffLocHolderAt.from_contDiffAt_succ hα.2 contDiff_id.contDiffAt
  have hneg : ContDiffLocHolderAt (k + 1) α negL (f x) :=
    ContDiffLocHolderAt.from_contDiffAt_succ hα.2 negL.contDiff.contDiffAt
  have hnegf := ContDiffLocHolderAt.comp hα hneg (hf x) (Or.inl negL.contDiff.contDiffAt)
  have heq : (e : E → E) = id + (⇑negL ∘ f) := by
    funext z
    rw [he]
    simp [negL, Function.comp_apply, sub_eq_add_neg]
  have heHolder : ContDiffLocHolderAt (k + 1) α e x := (hid.add hnegf).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z => congrFun heq z)
  let A := fderiv ℝ f x
  have hA : ‖A‖ < 1 :=
    (norm_fderiv_le_of_lipschitz ℝ hLip).trans_lt (by exact_mod_cast hq)
  let D := ContinuousLinearEquiv.ofUnit (Units.oneSub A hA)
  have hD : HasFDerivAt e (D : E →L[ℝ] E) x := by
    rw [show (e : E → E) = (fun v => v - f v) from funext he]
    change HasFDerivAt (fun v => v - f v) (1 - fderiv ℝ f x) x
    exact (hasFDerivAt_id x).sub
      (((hf x).contDiffAt.of_le hOne).differentiableAt_one.hasFDerivAt)
  simpa only [x, e.apply_symm_apply] using ContDiffLocHolderAt.symm e hα heHolder hD

namespace HyperbolicBackwardGraph.Data

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]

local notation "Z" => ℕ →ᵇ (U × S)

theorem contDiffLocHolderAt_orbit {k : ℕ} {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (d : Data U S)
    {N : Z → Z} (hN : ∀ z, ContDiffLocHolderAt (k + 1) α N z)
    (hNeval : ∀ z n, N z n = d.nonlinear n (z n)) (u : U) :
    ContDiffLocHolderAt (k + 1) α d.orbit u := by
  obtain ⟨P, L, M, R, hTransform⟩ := d.exists_transform_CLM_decomposition hNeval
  let K (z : Z) := L z + M (N (R z))
  have hK (z : Z) : ContDiffLocHolderAt (k + 1) α K z := by
    have hL : ContDiffLocHolderAt (k + 1) α L z :=
      ContDiffLocHolderAt.from_contDiffAt_succ hα.2 L.contDiff.contDiffAt
    have hR : ContDiffLocHolderAt (k + 1) α R z :=
      ContDiffLocHolderAt.from_contDiffAt_succ hα.2 R.contDiff.contDiffAt
    have hM : ContDiffLocHolderAt (k + 1) α M (N (R z)) :=
      ContDiffLocHolderAt.from_contDiffAt_succ hα.2 M.contDiff.contDiffAt
    have hNR := ContDiffLocHolderAt.comp hα (hN (R z)) hR (Or.inr R.contDiff.contDiffAt)
    exact hL.add (ContDiffLocHolderAt.comp hα hM hNR (Or.inl M.contDiff.contDiffAt))
  have hKzero : d.transform 0 = K := by
    funext z
    simpa only [map_zero, zero_add] using hTransform 0 z
  have hLip : LipschitzWith (d.k + d.δ) K := hKzero ▸ (d.transform_contracting 0).2
  obtain ⟨e, he, hInv⟩ := exists_contDiffLocHolder_inverse_id_sub hα hLip d.small hK
  have hOrb (w : U) : d.orbit w = e.symm (P w) := by
    have hFixed := (d.transform_contracting w).fixedPoint_isFixedPt
    change d.transform w (d.orbit w) = d.orbit w at hFixed
    rw [hTransform] at hFixed
    have hEq : e (d.orbit w) = P w := by
      rw [he]
      exact (eq_sub_of_add_eq hFixed).symm
    rw [← hEq, e.symm_apply_apply]
  rw [show d.orbit = ⇑e.symm ∘ ⇑P from funext hOrb]
  exact ContDiffLocHolderAt.comp hα (hInv (P u))
    (ContDiffLocHolderAt.from_contDiffAt_succ hα.2 P.contDiff.contDiffAt)
    (Or.inr P.contDiff.contDiffAt)

/-- The graph has the same integer and fractional regularity as the
superposition operator. -/
theorem contDiffLocHolderAt_graph_of_coordinatewise {k : ℕ} {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (d : Data U S) {N : Z → Z}
    (hN : ∀ z, ContDiffLocHolderAt (k + 1) α N z)
    (hNeval : ∀ z n, N z n = d.nonlinear n (z n)) (u : U) :
    ContDiffLocHolderAt (k + 1) α d.graph u := by
  let L := (ContinuousLinearMap.snd ℝ U S).comp (evalCLM (β := U × S) ℝ 0)
  change ContDiffLocHolderAt (k + 1) α (⇑L ∘ d.orbit) u
  exact ContDiffLocHolderAt.comp hα
    (ContDiffLocHolderAt.from_contDiffAt_succ hα.2 L.contDiff.contDiffAt)
    (d.contDiffLocHolderAt_orbit hα hN hNeval u) (Or.inl L.contDiff.contDiffAt)

end HyperbolicBackwardGraph.Data

end RenormalisationCLT.PesinCore
