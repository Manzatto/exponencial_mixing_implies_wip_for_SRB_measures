import RenormalisationCLT.Pesin.Oseledets.Spectrum
import RenormalisationCLT.Pesin.Oseledets.FiniteMeasurableOrder
import RenormalisationCLT.Pesin.Oseledets.NonergodicVectors

/-! Theorem 5.1 for the derivative cocycle of any invariant probability. -/

open Bundle Filter MeasureTheory Set
open scoped Bundle ContDiff Manifold Matrix.Norms.L2Operator Topology

noncomputable section

namespace RenormalisationCLT.Pesin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- **Theorem 5.1 (Oseledets).** For an invariant probability of a (C^1)
diffeomorphism, the finite ordered Lyapunov spectrum is measurable and
invariant almost everywhere. On one set of full measure, every nonzero
tangent vector has an exponent and each listed exponent is attained. -/
theorem oseledets_lyapunov_nonergodic (T : M ≃ₘ^1⟮I, I⟯ M) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) :
    ∃ (k : M → ℕ) (χ : M → ℕ → ℝ),
      Measurable k ∧ (∀ i, Measurable fun x => χ x i) ∧
      (∀ᵐ x ∂μ, k (T x) = k x ∧ ∀ i, χ (T x) i = χ x i) ∧
      ∀ᵐ x ∂μ, k x ≤ Module.finrank ℝ E ∧ StrictMonoOn (χ x) (Iio (k x)) ∧
        (∀ v : TangentSpace I x, v ≠ 0 → ∃ i < k x, HasLyapunovExp I T x v (χ x i)) ∧
        (∀ i < k x, ∃ v : TangentSpace I x, v ≠ 0 ∧ HasLyapunovExp I T x v (χ x i)) := by
  classical
  let : Nonempty M := nonempty_of_isProbabilityMeasure μ
  obtain ⟨e⟩ := exists_borelTangentCoordinates I (M := M)
  let d := Module.finrank ℝ E
  let J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let A := e.matrixDerivative J T
  have hA : Measurable A := by
    rw [BorelSpace.measurable_eq (α := M)]
    exact e.measurable_matrixDerivative J T.contMDiff
  have hinv : ∀ x, (A x).det ≠ 0 := e.matrixDerivative_det_ne_zero J T
  have hInt : ErgodicTheory.IntegrableLogNorm A μ :=
    e.integrableLogNorm_matrixDerivative J μ T.contMDiff
  have hInt' : ErgodicTheory.IntegrableLogNorm (fun x => (A x)⁻¹) μ := by
    change Integrable (fun x => Real.posLog ‖(A x)⁻¹‖) μ
    have hi := hμ.integrable_comp_of_integrable (e.integrableLogNorm_matrixDerivative J μ T.symm.contMDiff)
    change Integrable (fun x => Real.posLog ‖e.matrixDerivative J T.symm (T x)‖) μ at hi
    simpa only [A, e.matrixDerivative_inv J] using hi
  let rates (x : M) (j : Fin d) := ErgodicTheory.lamSing A T x j
  obtain ⟨k, χ, hk, hχ, hEq, hOrder⟩ := exists_measurable_ordered_image rates fun j =>
    measurable_cocycle_lamSing hinv hA hμ.measurable j.isLt
  refine ⟨k, χ, hk, hχ, ?_, ?_⟩
  · filter_upwards [ae_cocycle_singularValue_spectrum hμ hinv hA hInt hInt'] with x hx
    exact hEq (T x) x (funext fun j => (hx j).1)
  · filter_upwards [ae_cocycle_vector_spectrum hμ hinv hA hInt hInt'] with x hx
    obtain ⟨hd, hmono, hCover, hRealizes⟩ := hOrder x
    let Q := e.euclideanCoordinates J x
    refine ⟨hd, hmono, ?_, ?_⟩
    · intro v hv
      have hw : Q v ≠ 0 := fun hz => hv (Q.injective (by simpa using hz))
      obtain ⟨j, hj⟩ := hx.1 (Q v) hw
      obtain ⟨i, hi, he⟩ := hCover j
      refine ⟨i, hi, (e.hasLyapunovExp_iff_matrix J T x v hv _).mpr ?_⟩
      change Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log
        ‖Matrix.toEuclideanLin (ErgodicTheory.cocycle A T n x) (Q v)‖) atTop (𝓝 (χ x i))
      rwa [he]
    · intro i hi
      obtain ⟨j, he⟩ := hRealizes i hi
      obtain ⟨w, hw, hLim⟩ := hx.2 j
      let v := Q.symm w
      have hv : v ≠ 0 := fun hz => hw (Q.symm.injective (by simpa [v] using hz))
      refine ⟨v, hv, (e.hasLyapunovExp_iff_matrix J T x v hv _).mpr ?_⟩
      change Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log
        ‖Matrix.toEuclideanLin (ErgodicTheory.cocycle A T n x) (Q (Q.symm w))‖)
        atTop (𝓝 (χ x i))
      rwa [ContinuousLinearEquiv.apply_symm_apply, he]

end RenormalisationCLT.Pesin
