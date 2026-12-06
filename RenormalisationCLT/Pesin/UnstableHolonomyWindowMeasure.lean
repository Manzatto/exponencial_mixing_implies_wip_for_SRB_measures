import RenormalisationCLT.Pesin.PlaqueDisintegration

/-! Normalizing the parameter measure on a horizontal window. -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin

variable {A U M : Type*} [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace M]

/-- The probability obtained from the restriction to a horizontal window,
viewed as a measure on the subtype of the window. -/
def windowProbability (ν : Measure U) (W : Set U) : Measure W :=
  (ν W)⁻¹ • ν.comap Subtype.val

theorem windowProbability_isProbabilityMeasure (ν : Measure U) {W : Set U}
    (hW : MeasurableSet W) (hPos : ν W ≠ 0) (hFinite : ν W ≠ ∞) :
    IsProbabilityMeasure (windowProbability ν W) := by
  refine ⟨?_⟩
  rw [windowProbability, _root_.smul_apply, comap_subtype_coe_apply hW,
    image_univ, Subtype.range_coe, smul_eq_mul, ENNReal.inv_mul_cancel hPos hFinite]

/-- Moving the horizontal coordinate to the window subtype and normalizing
its measure preserves absolute continuity of the product reference. -/
theorem absolutelyContinuous_prod_map_windowProbability
    (θ : Measure A) (ν : Measure U) {W : Set U}
    (hW : MeasurableSet W) (hPos : ν W ≠ 0) (hFinite : ν W ≠ ∞)
    {φ : A × U → M} (hφ : Measurable φ) :
    (θ.prod (ν.restrict W)).map φ ≪
      (θ.prod (windowProbability ν W)).map (fun p : A × W => φ (p.1, p.2)) := by
  let : IsProbabilityMeasure (windowProbability ν W) :=
    windowProbability_isProbabilityMeasure ν hW hPos hFinite
  have hMap : (windowProbability ν W).map (Subtype.val : W → U) = (ν W)⁻¹ • ν.restrict W := by
    rw [windowProbability, Measure.map_smul _ measurable_subtype_coe.aemeasurable,
      map_comap_subtype_coe hW]
  have hWhole : (θ.prod (windowProbability ν W)).map (fun p : A × W => φ (p.1, p.2)) =
      (ν W)⁻¹ • (θ.prod (ν.restrict W)).map φ := by
    let : IsFiniteMeasure (ν.restrict W) := ⟨by simpa using hFinite.lt_top⟩
    have hProd : Measurable (Prod.map id (Subtype.val : W → U) : A × W → A × U) :=
      measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
    rw [show (fun p : A × W => φ (p.1, p.2)) = φ ∘ Prod.map id Subtype.val from rfl,
      ← Measure.map_map hφ hProd,
      ← Measure.map_prod_map _ _ measurable_id measurable_subtype_coe,
      Measure.map_id, hMap, Measure.prod_smul_right, Measure.map_smul _ hφ.aemeasurable]
  rw [hWhole]
  exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr hFinite)

/-- A product reference on two windows transfers to the product of their
subtypes, with the second factor normalized to probability. -/
theorem absolutelyContinuous_prod_map_comap_windowProbability
    (θ : Measure A) (ν : Measure U) {S : Set A} (hS : MeasurableSet S)
    {W : Set U} (hW : MeasurableSet W) (hPos : ν W ≠ 0) (hFinite : ν W ≠ ∞)
    {Φ : A × U → M} (hΦ : Measurable Φ) {φ : S × W → M}
    (hEq : ∀ p : S × W, Φ (p.1.val, p.2.val) = φ p) :
    ((θ.restrict S).prod (ν.restrict W)).map Φ ≪
      ((θ.comap (Subtype.val : S → A)).prod (windowProbability ν W)).map φ := by
  let : IsFiniteMeasure (ν.restrict W) := ⟨by simpa using hFinite.lt_top⟩
  let θ' : Measure S := θ.comap Subtype.val
  let F : S × U → A × U := Prod.map Subtype.val id
  have hF : Measurable F := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hSrc : ((θ.restrict S).prod (ν.restrict W)).map Φ =
      (θ'.prod (ν.restrict W)).map (Φ ∘ F) := by
    rw [← map_comap_subtype_coe hS θ, ← Measure.map_map hΦ hF, ← Measure.map_prod_map _ _
      measurable_subtype_coe measurable_id, Measure.map_id]
  rw [hSrc]
  have hFunction : (fun p : S × W => (Φ ∘ F) (p.1, p.2.val)) = φ := funext hEq
  simpa only [hFunction] using
    absolutelyContinuous_prod_map_windowProbability θ' ν hW hPos hFinite (hΦ.comp hF)

/-- The probability on the horizontal window maps to a measure absolutely
continuous with respect to the pushforward of the original window volume. -/
theorem map_windowProbability_absolutelyContinuous (ν : Measure U) {W : Set U}
    (hW : MeasurableSet W) {f : U → M} (hf : Measurable f) :
    (windowProbability ν W).map (fun u : W => f u) ≪ (ν.restrict W).map f := by
  rw [show (fun u : W => f u) = f ∘ Subtype.val from rfl,
    ← Measure.map_map hf measurable_subtype_coe,
    windowProbability, Measure.map_smul _ measurable_subtype_coe.aemeasurable,
    map_comap_subtype_coe hW, Measure.map_smul _ hf.aemeasurable]
  exact Measure.smul_absolutelyContinuous

end RenormalisationCLT.Pesin
