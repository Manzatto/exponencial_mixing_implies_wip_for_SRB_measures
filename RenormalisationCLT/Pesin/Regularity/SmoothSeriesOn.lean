import Mathlib.Analysis.Calculus.SmoothSeries

/-! Differentiating series of maps with derivative bounds on open sets. -/

open Function Set
open scoped ContDiff

namespace RenormalisationCLT.PesinCore

variable {A E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- On an open preconnected set, summable uniform bounds on the
derivatives through order `k` give the Taylor coefficients of a series
by summing the coefficients of the terms. -/
theorem hasFTaylorSeriesUpToOn_tsum {f : A → E → F} {k : ℕ} {s : Set E}
    (hs : IsOpen s) (hc : IsPreconnected s) (hf : ∀ i, ContDiff ℝ k (f i))
    (b : ℕ → A → ℝ) (hb : ∀ j ≤ k, Summable (b j))
    (hbound : ∀ j ≤ k, ∀ i, ∀ x ∈ s, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ b j i) :
    HasFTaylorSeriesUpToOn k (fun x => ∑' i, f i x)
      (fun x j => ∑' i, iteratedFDeriv ℝ j (f i) x) s := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    let e := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv
    change e (∑' i, iteratedFDeriv ℝ 0 (f i) x) = _
    rw [e.map_tsum]
    simp only [iteratedFDeriv_zero_eq_comp, comp_apply, e]
    rfl
  · intro j hj x hx
    have hj' : j < k := by exact_mod_cast hj
    have hsum : Summable (fun i => iteratedFDeriv ℝ j (f i) x) :=
      Summable.of_norm_bounded (hb j hj'.le) fun i => hbound j hj'.le i x hx
    have hDeriv (i : A) (y : E) (_ : y ∈ s) :
        HasFDerivAt (iteratedFDeriv ℝ j (f i))
          ((iteratedFDeriv ℝ (j + 1) (f i) y).curryLeft) y := by
      have h := (hf i).differentiable_iteratedFDeriv (m := j) (by exact_mod_cast hj') y
      change HasFDerivAt (fun w => iteratedFDeriv ℝ j (f i) w)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F)
          (iteratedFDeriv ℝ (j + 1) (f i) y)) y
      simpa only [fderiv_iteratedFDeriv, comp_apply] using h.hasFDerivAt
    have hSeries := hasFDerivAt_tsum_of_isPreconnected (hb (j + 1) (Nat.succ_le_of_lt hj'))
      hs hc hDeriv (fun i y hy => by
        rw [ContinuousMultilinearMap.curryLeft_norm]
        exact hbound (j + 1) (Nat.succ_le_of_lt hj') i y hy) hx hsum hx
    have hCurry : (∑' i, (iteratedFDeriv ℝ (j + 1) (f i) x).curryLeft) =
        (∑' i, iteratedFDeriv ℝ (j + 1) (f i) x).curryLeft :=
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => E) F).toContinuousLinearEquiv.map_tsum.symm
    exact (hCurry ▸ hSeries).hasFDerivWithinAt
  · intro j hj
    have hj' : j ≤ k := by exact_mod_cast hj
    exact continuousOn_tsum (fun i => (hf i).continuous_iteratedFDeriv (by exact_mod_cast hj')
      |>.continuousOn) (hb j hj') (fun i x hx => hbound j hj' i x hx)

end RenormalisationCLT.PesinCore
