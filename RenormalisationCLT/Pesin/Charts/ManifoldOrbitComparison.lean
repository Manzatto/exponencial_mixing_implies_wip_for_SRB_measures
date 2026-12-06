import RenormalisationCLT.Pesin.Charts.AtlasCocycle
import RenormalisationCLT.Pesin.Charts.ItineraryComparison
import RenormalisationCLT.Pesin.Charts.TemperedClearance

/-! Forward and backward cocycle comparison for a compact Riemannian diffeomorphism. -/

open Bundle Set MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.Pesin

open PesinCharts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {d : ℕ}

/-- The selected manifold charts give Hölder bounds for both finite orbit
products on blocks where the reciprocal of the chart clearance is tempered. -/
theorem CollaredTangentAtlas.exists_orbit_comparison (C : CollaredTangentAtlas I μ)
    {β : ℝ} (T : C1PlusHolderDiffeo I M β) (hμ : MeasurePreserving T μ μ)
    (J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)) {G σ : ℝ} (hG : 1 ≤ G) (hσ : 0 < σ)
    (hσ₁ : σ ≤ 1) (L : NNReal) (hL : 1 ≤ L)
    (hLipF : LipschitzWith L T) (hLipB : LipschitzWith L T.toDiffeomorph.symm)
    (hA : ∀ x, ‖C.coordinates.matrixDerivative J T x‖ ≤ G ∧
      ‖(C.coordinates.matrixDerivative J T x)⁻¹‖ ≤ G) :
    let S := T.toHomeomorph.toMeasurableEquiv
    let A := C.coordinates.matrixDerivative J T
    let c := Real.log (2 * G * (((L : ℝ) * Real.exp 1) ^ β))
    ∃ (R : Set M) (K : M → ℝ), MeasurableSet R ∧ μ Rᶜ = 0 ∧
      (∀ x, S x ∈ R ↔ x ∈ R) ∧ Measurable K ∧ (∀ x, 1 ≤ K x) ∧
      (∀ x, K (S x) ≤ Real.exp σ * K x) ∧ (∀ x, K (S.symm x) ≤ Real.exp σ * K x) ∧
      (∀ x ∈ R, (K x)⁻¹ ≤ C.clearance x) ∧
      0 < c ∧ ∃ B ≥ (0 : ℝ), ∀ K₀ ≥ (1 : ℝ), ∀ x ∈ R, K x ≤ K₀ → ∀ y n,
        ‖fwdIt A S n x - fwdIt A S n y‖ ≤ (B + 2 * K₀ ^ β) * Real.exp (c * n) * dist x y ^ β ∧
        ‖bwdIt A S n x - bwdIt A S n y‖ ≤ (B + 2 * K₀ ^ β) * Real.exp (c * n) * dist x y ^ β := by
  intro S A c
  obtain ⟨R, K, hR, hμR, hS, hmK, hK, hKS, hKInv, hclear⟩ :=
    exists_tempered_clearance S hμ C.measurable_clearance C.boundaryMass_nonneg hσ C.measure_small_clearance
  refine ⟨R, K, hR, hμR, hS, hmK, hK, hKS, hKInv, hclear, ?_⟩
  have hRS : MapsTo S R R := fun x hx => (hS x).mpr hx
  have hRS' : MapsTo S.symm R R := fun x hx => (hS _).mp (by simpa only [S.apply_symm_apply] using hx)
  have hPos (x : M) (_ : x ∈ R) : 0 < K x := zero_lt_one.trans_le (hK x)
  let D := T.toDiffeomorph
  obtain ⟨F, hF, hFstep⟩ := C.exists_matrixDerivative_holder T.holder T.β_pos T.β_le_one J
  obtain ⟨B, hB, hBstep⟩ := C.exists_matrixDerivative_holder T.holder_symm T.β_pos T.β_le_one J
  let A' := C.coordinates.matrixDerivative J D.symm
  have hInv (x : M) : A' x = (A (S.symm x))⁻¹ := by
    rw [show A = C.coordinates.matrixDerivative J D from rfl, C.coordinates.matrixDerivative_inv J D]
    change C.coordinates.matrixDerivative J D.symm x = C.coordinates.matrixDerivative J D.symm (S (S.symm x))
    rw [S.apply_symm_apply]
  have hA' (x : M) : ‖A' x‖ ≤ G := by rw [hInv]; exact (hA _).2
  have hW (x : M) : Real.exp σ * K x ≤ Real.exp 1 * K x :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hσ₁) (zero_le_one.trans (hK x))
  obtain ⟨hc, hForward⟩ := norm_cocycle_sub_le_of_chart_itinerary A S hRS
    hL hLipF C.pick (σ := 1) zero_le_one T.β_pos hF hG (fun x => (hA x).1)
    (fun x _ => (hKS x).trans (hW x)) hPos hclear C.pick_eq_of_dist_lt hFstep
  obtain ⟨_, hBackward⟩ := norm_cocycle_sub_le_of_chart_itinerary A' S.symm hRS'
    hL hLipB C.pick (σ := 1) zero_le_one T.β_pos hB hG hA'
    (fun x _ => (hKInv x).trans (hW x)) hPos hclear C.pick_eq_of_dist_lt hBstep
  let C₀ := max F B
  refine ⟨hc, C₀, hF.trans (le_max_left _ _), ?_⟩
  intro K₀ hK₀ x hx hxK y n
  refine ⟨?_, ?_⟩
  · exact (hForward K₀ hK₀ x hx hxK y n).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add (le_max_left _ _) le_rfl) (Real.exp_pos _).le) (Real.rpow_nonneg dist_nonneg _))
  · have hdet : ∀ z, (A z).det ≠ 0 := C.coordinates.matrixDerivative_det_ne_zero J D
    rw [bwdIt_eq_cocycle_symm _ _ hdet, bwdIt_eq_cocycle_symm _ _ hdet, ← funext hInv]
    exact (hBackward K₀ hK₀ x hx hxK y n).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add (le_max_right _ _) le_rfl) (Real.exp_pos _).le) (Real.rpow_nonneg dist_nonneg _))

end RenormalisationCLT.Pesin
