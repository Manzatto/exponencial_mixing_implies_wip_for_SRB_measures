import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesAmbientVolume
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityMetricDistortion

/-! Comparing the leaf volume of a horizontal plaque with the base volume. -/

open Set Metric MeasureTheory Topology Manifold Bundle
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open SRBDensityAux

/-- The tangent graph of a small slope has lengths close to the frozen
horizontal lengths whenever the ambient pulled-back norms are close. -/
theorem norm_comparison_graph_of_metric_comparison {du ds : ℕ} {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : Coord du ds →L[ℝ] F) (N : Coord du ds →L[ℝ] G) (D : Eu du →L[ℝ] Eu ds)
    {m B ℓ s : ℝ} (hm : 0 < m) (hB : 0 ≤ B) (hs : 0 ≤ s) (hs₁ : s < 1)
    (hLower : ∀ w, m * ‖w‖ ≤ ‖N w‖) (hUpper : ‖N‖ ≤ B) (hD : ‖D‖ ≤ ℓ)
    (hSmall : B * ℓ / m ≤ s)
    (hMetric : ∀ w, ‖A w‖ ≤ (1 + s) * ‖N w‖ ∧ ‖N w‖ ≤ (1 + s) * ‖A w‖) :
    ∀ u, ‖A (u, D u)‖ ≤ ((1 + s) / (1 - s)) * ‖N (u, 0)‖ ∧
      ‖N (u, 0)‖ ≤ ((1 + s) / (1 - s)) * ‖A (u, D u)‖ := by
  intro u
  have h₁s : 0 ≤ 1 + s := by positivity
  have hDen : 0 < 1 - s := sub_pos.mpr hs₁
  have hH : m * ‖u‖ ≤ ‖N (u, 0)‖ := by
    simpa [Prod.norm_def] using hLower (u, 0)
  have hErr : ‖N (u, D u) - N (u, 0)‖ ≤ s * ‖N (u, 0)‖ := by
    rw [← map_sub, show ((u, D u) : Coord du ds) - (u, 0) = (0, D u) by simp]
    calc
      _ ≤ ‖N‖ * ‖((0, D u) : Coord du ds)‖ := N.le_opNorm _
      _ ≤ B * ‖D u‖ := by
        simpa [Prod.norm_def] using mul_le_mul_of_nonneg_right hUpper (norm_nonneg (((0, D u) : Coord du ds)))
      _ ≤ B * (ℓ * ‖u‖) := mul_le_mul_of_nonneg_left
        ((D.le_opNorm u).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) hB
      _ = (B * ℓ) * ‖u‖ := by ring
      _ ≤ (s * m) * ‖u‖ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mp hSmall) (norm_nonneg _)
      _ = s * (m * ‖u‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH hs
  have hGraphUpper : ‖N (u, D u)‖ ≤ (1 + s) * ‖N (u, 0)‖ := by
    calc
      _ ≤ ‖N (u, D u) - N (u, 0)‖ + ‖N (u, 0)‖ := norm_le_norm_sub_add _ _
      _ ≤ s * ‖N (u, 0)‖ + ‖N (u, 0)‖ := add_le_add hErr le_rfl
      _ = _ := by ring
  have hGraphLower : (1 - s) * ‖N (u, 0)‖ ≤ ‖N (u, D u)‖ := by
    have h := norm_le_norm_sub_add (N (u, 0)) (N (u, D u))
    rw [norm_sub_rev] at h
    linarith only [hErr, h]
  constructor
  · have hK : (1 + s) * (1 + s) ≤ (1 + s) / (1 - s) := by
      apply (le_div_iff₀ hDen).mpr
      nlinarith only [mul_nonneg (sq_nonneg s) h₁s]
    calc
      _ ≤ (1 + s) * ‖N (u, D u)‖ := (hMetric (u, D u)).1
      _ ≤ (1 + s) * ((1 + s) * ‖N (u, 0)‖) := mul_le_mul_of_nonneg_left hGraphUpper h₁s
      _ = ((1 + s) * (1 + s)) * ‖N (u, 0)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hDen).mpr
    rw [mul_comm ‖N (u, 0)‖]
    exact hGraphLower.trans (hMetric (u, D u)).2

section Riemannian

variable {E P V H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-- The area formula and a comparison of tangent lengths to a single model
plane compare normalized leaf volume to normalized Haar base volume. -/
theorem approxMul_normalized_leafVolume_of_tangent_comparison
    {f : P → M} {U : Set P} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, P) I 1 f U)
    (hInj : InjOn f U) (hD : ∀ x ∈ U, Function.Injective (plaqueTangentMap I f x))
    (L : P →L[ℝ] V) (hL : Function.Injective L) {q η : ℝ} (hq : 1 ≤ q) (hη : 0 ≤ η)
    (hBudget : q ^ (2 * Module.finrank ℝ P) ≤ 1 + η)
    (hComp : ∀ x ∈ U, ∀ w, ‖plaqueTangentMap I f x w‖ ≤ q * ‖L w‖ ∧ ‖L w‖ ≤ q * ‖plaqueTangentMap I f x w‖)
    {A : Set P} (hA : MeasurableSet A) (hAU : A ⊆ U) :
    ApproxMul (1 + η)
      (μH[(Module.finrank ℝ P : ℝ)] (f '' A) / μH[(Module.finrank ℝ P : ℝ)] (f '' U))
      (volume A / volume U) := by
  let d := Module.finrank ℝ P
  let ν : Measure P := μH[(d : ℝ)]
  let a := L.toLinearMap.normDet / q ^ d
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hLpos : 0 < L.toLinearMap.normDet := lt_of_le_of_ne (LinearMap.normDet_nonneg _)
    (Ne.symm ((LinearMap.normDet_ne_zero_tfae _).out 2 1 |>.mp (LinearMap.ker_eq_bot.mpr hL)))
  have ha : 0 < a := div_pos hLpos (pow_pos hqpos _)
  have hArea (x : P) (hx : x ∈ U) : a ≤ plaqueAreaJacobian I f x ∧
      plaqueAreaJacobian I f x ≤ (1 + η) * a := by
    let : MeasurableSpace (TangentSpace I (f x)) := borel _
    let : BorelSpace (TangentSpace I (f x)) := ⟨rfl⟩
    have hlo := normDet_le_of_norm_le L (plaqueTangentMap I f x) (hD x hx) hqpos.le (fun w => (hComp x hx w).2)
    have hup := normDet_le_of_norm_le (plaqueTangentMap I f x) L hL hqpos.le (fun w => (hComp x hx w).1)
    refine ⟨(div_le_iff₀ (pow_pos hqpos _)).mpr (by rwa [mul_comm]), hup.trans ?_⟩
    change q ^ d * L.toLinearMap.normDet ≤ (1 + η) * a
    have hEq : q ^ d * L.toLinearMap.normDet = q ^ (2 * d) * a := by
      dsimp [a]
      rw [mul_comm (2 : ℕ) d, pow_mul, pow_two]
      field_simp
    rw [hEq]
    exact mul_le_mul_of_nonneg_right hBudget ha.le
  have hRatio := approxMul_normalized_lintegral_of_density_bounds ν hA hU.measurableSet hAU hη
    (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top (fun x hx =>
      ⟨ENNReal.ofReal_le_ofReal (hArea x hx).1, by
        rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + η)]
        exact ENNReal.ofReal_le_ofReal (hArea x hx).2⟩)
  have hFormula := hausdorffMeasure_image_eq_lintegral_plaqueAreaJacobian I hU hf hInj hD
  have hEqA : μH[(d : ℝ)] (f '' A) = ∫⁻ p in A, ENNReal.ofReal (plaqueAreaJacobian I f p) ∂ν :=
    hFormula A hAU hA
  have hEqU : μH[(d : ℝ)] (f '' U) = ∫⁻ p in U, ENNReal.ofReal (plaqueAreaJacobian I f p) ∂ν :=
    hFormula U Subset.rfl hU.measurableSet
  have hHaar : ν A / ν U = volume A / volume U := by
    exact addHaar_normalized_preimage_eq (ContinuousLinearEquiv.refl ℝ P) ν volume hA hU.measurableSet
  rwa [← hEqA, ← hEqU, hHaar] at hRatio

end Riemannian

end RenormalisationCLT.Pesin.Maldonado
