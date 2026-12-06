import RenormalisationCLT.Pesin.Charts.LinearData
import RenormalisationCLT.Pesin.Oseledets.Spectrum

/-! Adapted linear data for the derivative of a compact Riemannian dynamical system. -/

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Matrix.Norms.L2Operator Topology

noncomputable section

namespace RenormalisationCLT.PesinCharts

open Pesin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- The adapted linear data of the derivative cocycle, with a uniform bound on the
original one-step matrices in both directions. -/
theorem exists_manifold_lyapunov_linearData (e : BorelTangentCoordinates I (M := M))
    (T : M ≃ₘ^1⟮I, I⟯ M) (μ : Measure M)
    [IsProbabilityMeasure μ] (hT : Ergodic T μ) {lam : ℝ}
    (hlam : IsSmallestPositiveExponent I T μ lam) :
    ∃ (J : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (C : ℝ),
      1 ≤ C ∧ (∀ x, ‖e.matrixDerivative J T x‖ ≤ C ∧ ‖(e.matrixDerivative J T x)⁻¹‖ ≤ C) ∧
      ∃ du ds : ℕ, 0 < du ∧ du + ds = Module.finrank ℝ E ∧ ∀ ε > 0,
        Nonempty (LyapunovLinearData T.toHomeomorph.toMeasurableEquiv μ (e.matrixDerivative J T) lam ε du ds) := by
  classical
  let d := Module.finrank ℝ E
  let J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let S := T.toHomeomorph.toMeasurableEquiv
  let A := e.matrixDerivative J T
  have hS : Ergodic S μ := hT
  have hAm : Measurable A := by
    rw [BorelSpace.measurable_eq (α := M)]
    exact e.measurable_matrixDerivative J T.contMDiff
  have hiA : ErgodicTheory.IntegrableLogNorm A μ :=
    e.integrableLogNorm_matrixDerivative J μ T.contMDiff
  have hiAi : ErgodicTheory.IntegrableLogNorm (fun x => (A x)⁻¹) μ := by
    change Integrable (fun x => Real.posLog ‖(A x)⁻¹‖) μ
    have hi := hT.toMeasurePreserving.integrable_comp_of_integrable
      (e.integrableLogNorm_matrixDerivative J μ T.symm.contMDiff)
    change Integrable (fun x => Real.posLog ‖e.matrixDerivative J T.symm (T x)‖) μ at hi
    simpa only [A, e.matrixDerivative_inv J] using hi
  obtain ⟨F, _, hF⟩ := Manifold.exists_norm_mfderiv_le T T.contMDiff
  obtain ⟨G, _, hG⟩ := Manifold.exists_norm_mfderiv_le T.symm T.symm.contMDiff
  let C := 1 + ‖(J : E →L[ℝ] EuclideanSpace ℝ (Fin d))‖ *
    (e.bound * max (F : ℝ) G * e.bound) * ‖(J.symm : EuclideanSpace ℝ (Fin d) →L[ℝ] E)‖
  have hC : 1 ≤ C := le_add_of_nonneg_right (by have := e.bound_pos; positivity)
  have hnorm (f : M → M) (x : M) (hbound : ‖mfderiv I I f x‖ ≤ max (F : ℝ) G) :
      ‖e.matrixDerivative J f x‖ ≤ C := by
    refine (e.norm_matrixDerivative_le J f x).trans ?_
    have hmid := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbound e.bound_pos.le) e.bound_pos.le
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmid (norm_nonneg _)) (norm_nonneg _)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hABound (x : M) : ‖A x‖ ≤ C ∧ ‖(A x)⁻¹‖ ≤ C := by
    refine ⟨hnorm T x ((hF x).trans (le_max_left _ _)), ?_⟩
    rw [show A = e.matrixDerivative J T by rfl, e.matrixDerivative_inv J]
    exact hnorm T.symm (T x) ((hG (T x)).trans (le_max_right _ _))
  refine ⟨J, C, hC, hABound, ?_⟩
  apply exists_lyapunov_linearData hS A hAm (e.matrixDerivative_det_ne_zero J T) hiA hiAi hlam.1
  filter_upwards [hlam.2] with x ⟨⟨v, hv, hvLam⟩, hmin⟩
  refine ⟨⟨e.euclideanCoordinates J x v, (e.hasLyapunovExp_iff_matrix J T x v hv lam).mp hvLam⟩, ?_⟩
  intro w c hc hlim
  let Q := e.euclideanCoordinates J x
  have hw : w ≠ 0 := by
    intro h
    have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 c) := by simpa [h] using hlim
    exact hc.ne (tendsto_nhds_unique tendsto_const_nhds hzero)
  have hw' : Q.symm w ≠ 0 := fun hw0 => hw (Q.symm.injective (hw0.trans Q.symm.map_zero.symm))
  have hχ : HasLyapunovExp I T x (Q.symm w) c := by
    apply (e.hasLyapunovExp_iff_matrix J T x _ hw' c).mpr
    change Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖act (fwdIt A S n x) (Q (Q.symm w))‖)
      atTop (𝓝 c)
    simpa only [Q.apply_symm_apply] using hlim
  exact hmin c ⟨Q.symm w, hw', hχ⟩ hc

end RenormalisationCLT.PesinCharts
