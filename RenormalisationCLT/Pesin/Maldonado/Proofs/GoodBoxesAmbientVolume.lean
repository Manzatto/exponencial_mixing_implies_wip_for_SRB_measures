import RenormalisationCLT.Pesin.Maldonado.Basic
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRiemannianArea

/-! Normalizing the ambient Riemannian area formula in box coordinates. -/

open MeasureTheory Set Filter Metric Topology Manifold Bundle
open scoped ENNReal ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

/-- A positive density with bounded relative oscillation changes a normalized
mass by at most the same relative factor. -/
theorem approxMul_normalized_lintegral_of_density_bounds {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    {η : ℝ} (hη : 0 ≤ η) {m : ℝ≥0∞} (hm₀ : m ≠ 0) (hm_top : m ≠ ⊤) {ρ : X → ℝ≥0∞}
    (hρ : ∀ x ∈ B, m ≤ ρ x ∧ ρ x ≤ ENNReal.ofReal (1 + η) * m) :
    ApproxMul (1 + η) ((∫⁻ x in A, ρ x ∂ν) / (∫⁻ x in B, ρ x ∂ν)) (ν A / ν B) := by
  let k := ENNReal.ofReal (1 + η)
  have hk₀ : k ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hk_top : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hBounds (S : Set X) (hS : MeasurableSet S) (hSB : S ⊆ B) :
      m * ν S ≤ ∫⁻ x in S, ρ x ∂ν ∧ (∫⁻ x in S, ρ x ∂ν) ≤ k * (m * ν S) := by
    constructor
    · rw [← setLIntegral_const]
      exact lintegral_mono_ae ((ae_restrict_mem hS).mono fun x hx => (hρ x (hSB hx)).1)
    · rw [← mul_assoc, ← setLIntegral_const]
      exact lintegral_mono_ae ((ae_restrict_mem hS).mono fun x hx => (hρ x (hSB hx)).2)
  obtain ⟨hAlo, hAup⟩ := hBounds A hA hAB
  obtain ⟨hBlo, hBup⟩ := hBounds B hB Subset.rfl
  rw [← ENNReal.mul_div_mul_left (ν A) (ν B) hm₀ hm_top]
  constructor
  · rw [← mul_div_assoc]
    exact ENNReal.div_le_div hAup hBlo
  · change m * ν A / (m * ν B) ≤ k * ((∫⁻ x in A, ρ x ∂ν) / (∫⁻ x in B, ρ x ∂ν))
    rw [← mul_div_assoc]
    calc
      _ = k * (m * ν A) / (k * (m * ν B)) :=
        (ENNReal.mul_div_mul_left _ _ hk₀ hk_top).symm
      _ ≤ _ := ENNReal.div_le_div (mul_le_mul_right hAlo k) hBup

/-- A continuous linear change of coordinates takes Haar probability ratios
on measurable subsets to the corresponding ratios for any Haar measure on
the target. -/
theorem addHaar_normalized_preimage_eq {P V : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (L : P ≃L[ℝ] V) (ν : Measure P) [ν.IsAddHaarMeasure] (m : Measure V) [m.IsAddHaarMeasure]
    {A B : Set V} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ν (L ⁻¹' A) / ν (L ⁻¹' B) = m A / m B := by
  have hNorm := Measure.isAddLeftInvariant_eq_smul (ν.map L) m
  let c := Measure.addHaarScalarFactor (ν.map L) m
  have hNorm' : ν.map L = c • m := hNorm
  have hc : c ≠ 0 := by
    intro hc
    have hz : ν.map L = 0 := by simp [hNorm', hc]
    exact (ne_of_gt (isOpen_univ.measure_pos ν Set.univ_nonempty)) (by
      simpa [Measure.map_apply L.continuous.measurable MeasurableSet.univ] using congrArg (fun n : Measure V => n univ) hz)
  rw [← Measure.map_apply L.continuous.measurable hA, ← Measure.map_apply L.continuous.measurable hB,
    hNorm', _root_.smul_apply, _root_.smul_apply]
  change ((c : ℝ≥0∞) * m A) / ((c : ℝ≥0∞) * m B) = _
  exact ENNReal.mul_div_mul_left _ _ (by exact_mod_cast hc) ENNReal.coe_ne_top

section Riemannian

open SRBDensityAux

variable {P E H M : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {du ds : ℕ}

/-- The area formula on a full-dimensional chart compares normalized
Riemannian volume to normalized product Haar volume when the area Jacobian
has small relative oscillation on the box. -/
theorem approxMul_normalized_ambientChart_of_area_bounds
    (e : OpenPartialHomeomorph (Coord du ds) M) (L : P ≃L[ℝ] Coord du ds)
    (hf : ContMDiffOn 𝓘(ℝ, P) I 1 (e ∘ L) (L ⁻¹' e.source))
    (hDeriv : ∀ p ∈ L ⁻¹' e.source, Function.Injective (plaqueTangentMap I (e ∘ L) p))
    {A Q : Set (Coord du ds)} (hA : MeasurableSet A) (hQ : MeasurableSet Q)
    (hAQ : A ⊆ Q) (hQSrc : Q ⊆ e.source)
    {η a : ℝ} (hη : 0 ≤ η) (ha : 0 < a)
    (hBounds : ∀ p ∈ L ⁻¹' Q,
      a ≤ plaqueAreaJacobian I (e ∘ L) p ∧ plaqueAreaJacobian I (e ∘ L) p ≤ (1 + η) * a) :
    ApproxMul (1 + η) (μH[((du + ds : ℕ) : ℝ)] (e '' A) / μH[((du + ds : ℕ) : ℝ)] (e '' Q))
      (((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) A /
        ((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) Q) := by
  let f := (e ∘ L : P → M)
  let ν : Measure P := μH[(Module.finrank ℝ P : ℝ)]
  have hDim : Module.finrank ℝ P = du + ds :=
    L.toLinearEquiv.finrank_eq.trans (by simp [Coord, Eu, Module.finrank_prod])
  have hMeas : Measurable (L : P → Coord du ds) := L.continuous.measurable
  have hU : IsOpen (L ⁻¹' e.source) := e.open_source.preimage L.continuous
  have hInj : InjOn f (L ⁻¹' e.source) := fun _ hp _ hq he => L.injective (e.injOn hp hq he)
  have hArea := hausdorffMeasure_image_eq_lintegral_plaqueAreaJacobian I hU hf hInj hDeriv
  have hImage (S : Set (Coord du ds)) : f '' (L ⁻¹' S) = e '' S := by
    change (⇑e ∘ ⇑L) '' (L ⁻¹' S) = _
    rw [image_comp, image_preimage_eq _ L.surjective]
  have hAreaSet (S : Set (Coord du ds)) (hS : S ⊆ e.source) (hMS : MeasurableSet S) :
      μH[(Module.finrank ℝ P : ℝ)] (e '' S) =
        ∫⁻ p in L ⁻¹' S, ENNReal.ofReal (plaqueAreaJacobian I f p) ∂ν := by
    rw [← hImage S]
    exact hArea _ (preimage_mono hS) (hMeas hMS)
  have h := approxMul_normalized_lintegral_of_density_bounds ν (hMeas hA) (hMeas hQ)
    (preimage_mono hAQ) hη (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top (fun p hp =>
      ⟨ENNReal.ofReal_le_ofReal (hBounds p hp).1, by
        rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 + η)]
        exact ENNReal.ofReal_le_ofReal (hBounds p hp).2⟩)
  rw [← hAreaSet A (hAQ.trans hQSrc) hA, ← hAreaSet Q hQSrc hQ] at h
  have hRatio := addHaar_normalized_preimage_eq L ν
    ((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) hA hQ
  simpa only [hRatio, hDim] using h

end Riemannian

end RenormalisationCLT.Pesin.Maldonado
