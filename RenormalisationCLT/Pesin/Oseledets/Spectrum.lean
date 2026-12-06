import RenormalisationCLT.Pesin.Defs.Lyapunov
import ErgodicTheory.MultiplicativeErgodic

/-! The common Lyapunov spectrum of an ergodic measure and its smallest positive exponent. -/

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

/-- The derivative cocycle and its matrix representation have the same forward exponents. -/
theorem BorelTangentCoordinates.hasLyapunovExp_iff_matrix {d : ℕ}
    (e : BorelTangentCoordinates I (M := M)) (J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (T : M ≃ₘ^1⟮I, I⟯ M) (x : M) (v : TangentSpace I x) (hv : v ≠ 0) (χ : ℝ) :
    HasLyapunovExp I T x v χ ↔
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ErgodicTheory.cocycle (e.matrixDerivative J T) T n x) (e.euclideanCoordinates J x v)‖)
        atTop (𝓝 χ) := by
  let Q := e.euclideanCoordinates J
  have hnonzero (n : ℕ) : mfderiv I I (T^[n]) x v ≠ 0 := by
    have hl : Function.LeftInverse (⇑T.symm) (⇑T) := T.symm_apply_apply
    intro hz
    have hcomp := mfderiv_comp_apply x
      ((T.symm.contMDiff.iterate n).mdifferentiable (by simp) ((T^[n]) x))
      ((T.contMDiff.iterate n).mdifferentiable (by simp) x) v
    rw [show (T.symm^[n]) ∘ (T^[n]) = id from funext (hl.iterate n),
      mfderiv_id, ContinuousLinearMap.id_apply, hz, map_zero] at hcomp
    exact hv hcomp
  have hEq (n : ℕ) :
      Matrix.toEuclideanCLM (𝕜 := ℝ) (ErgodicTheory.cocycle (e.matrixDerivative J T) T n x) (Q x v) =
        Q ((T^[n]) x) (mfderiv I I (T^[n]) x v) := by
    rw [e.cocycle_eq_matrixDerivative_iterate J T.contMDiff, e.matrixDerivative_apply_coordinates J]
  change _ ↔ Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
    (ErgodicTheory.cocycle (e.matrixDerivative J T) T n x) (Q x v)‖) atTop (𝓝 χ)
  simp only [hEq]
  exact (e.tendsto_log_norm_euclidean_iff J (fun n => (T^[n]) x)
    (fun n => mfderiv I I (T^[n]) x v) hnonzero χ).symm

/-- For an ergodic probability, the set of exponents is the same finite set almost everywhere. -/
theorem exists_ae_lyapunov_spectrum (T : M ≃ₘ^1⟮I, I⟯ M) (μ : Measure M)
    [IsProbabilityMeasure μ] (hT : Ergodic T μ) :
    ∃ (k : ℕ) (lam : Fin k → ℝ), StrictAnti lam ∧
      ∀ᵐ x ∂μ, exponentsAt I T x = Set.range lam := by
  classical
  have : Nonempty M := nonempty_of_isProbabilityMeasure μ
  obtain ⟨e⟩ := exists_borelTangentCoordinates I (M := M)
  let d := Module.finrank ℝ E
  let J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let A := e.matrixDerivative J T
  have hA : Measurable A := by
    rw [BorelSpace.measurable_eq (α := M)]
    exact e.measurable_matrixDerivative J T.contMDiff
  have hiA : ErgodicTheory.IntegrableLogNorm A μ :=
    e.integrableLogNorm_matrixDerivative J μ T.contMDiff
  have hinvA : ErgodicTheory.IntegrableLogNorm (fun x => (A x)⁻¹) μ := by
    change Integrable (fun x => Real.posLog ‖(A x)⁻¹‖) μ
    have hi := hT.toMeasurePreserving.integrable_comp_of_integrable
      (e.integrableLogNorm_matrixDerivative J μ T.symm.contMDiff)
    change Integrable (fun x => Real.posLog ‖e.matrixDerivative J T.symm (T x)‖) μ at hi
    simpa only [A, e.matrixDerivative_inv J] using hi
  obtain ⟨k, lam, V, hanti, _, hV⟩ := ErgodicTheory.oseledets_filtration hT A
    (e.matrixDerivative_det_ne_zero J T) hA hiA hinvA
  let Q := e.euclideanCoordinates J
  refine ⟨k, lam, hanti, ?_⟩
  filter_upwards [hV] with x hx
  obtain ⟨hfirst, hlast, hstrict, _, hlim⟩ := hx
  ext χ
  constructor
  · rintro ⟨v, hv, hvlim⟩
    let w := Q x v
    have hw : w ≠ 0 := fun hz => hv ((Q x).injective (by simpa [w] using hz))
    have hstratum : ∃ i : Fin k, w ∈ V i.castSucc x ∧ w ∉ V i.succ x := by
      by_contra! h
      have hall : ∀ j : Fin (k + 1), w ∈ V j x := by
        intro j
        induction j using Fin.induction with
        | zero => simp [hfirst]
        | succ i ih => exact h i ih
      exact hw (by simpa [hlast] using hall (Fin.last k))
    obtain ⟨i, hi, hi'⟩ := hstratum
    exact ⟨i, tendsto_nhds_unique (hlim i w hi hi') ((e.hasLyapunovExp_iff_matrix J T x v hv χ).mp hvlim)⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨w, hw, hwnot⟩ := IsConcreteLE.exists_of_lt (hstrict i)
    let v := (Q x).symm w
    have hw0 : w ≠ 0 := fun hz => hwnot (hz ▸ Submodule.zero_mem _)
    have hv : v ≠ 0 := fun hz => hw0 ((Q x).symm.injective (by simpa [v] using hz))
    refine ⟨v, hv, (e.hasLyapunovExp_iff_matrix J T x v hv _).mpr ?_⟩
    change Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
      (ErgodicTheory.cocycle A T n x) (Q x ((Q x).symm w))‖) atTop (𝓝 (lam i))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hlim i w hw hwnot

/-- An ergodic probability with a positive exponent admits a smallest positive exponent. -/
theorem exists_smallestPositiveExponent (T : M ≃ₘ^1⟮I, I⟯ M) (μ : Measure M)
    [IsProbabilityMeasure μ] (hT : Ergodic T μ) (hpos : HasPositiveExponent I T μ) :
    ∃ lam, IsSmallestPositiveExponent I T μ lam := by
  classical
  obtain ⟨k, lam, _, hspec⟩ := exists_ae_lyapunov_spectrum T μ hT
  let S := (Finset.univ.image lam).filter (fun r => 0 < r)
  obtain ⟨x, hx, r, hr, hrpos⟩ := (hspec.and hpos).exists
  have hne : S.Nonempty := ⟨r, by
    rw [hx] at hr
    simpa [S] using And.intro hr hrpos⟩
  refine ⟨S.min' hne, (Finset.mem_filter.mp (Finset.min'_mem S hne)).2, ?_⟩
  filter_upwards [hspec] with y hy
  rw [hy]
  refine ⟨?_, fun r hr hrpos => Finset.min'_le S r ?_⟩
  · simpa using (Finset.mem_filter.mp (Finset.min'_mem S hne)).1
  · simpa [S] using And.intro hr hrpos

end RenormalisationCLT.Pesin
