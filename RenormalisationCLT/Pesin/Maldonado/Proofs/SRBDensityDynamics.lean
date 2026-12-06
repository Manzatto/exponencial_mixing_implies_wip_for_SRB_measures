import RenormalisationCLT.Pesin.Defs.SRB
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Transport of SRB conditionals and leaf densities

Disintegration commutes with a measurable change of coordinates. If the reference
measure on a plaque is transported by a Jacobian, the transported conditional
density is obtained by dividing by that Jacobian. These are the two transport
identities used in Ledrappier–Young, Part I, §6.1.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Pull back the generating sets of a partition through a measurable map. -/
def pullback (P : MeasurablePartition Y) {f : X → Y} (hf : Measurable f) :
    MeasurablePartition X where
  gen n := f ⁻¹' P.gen n
  measurableSet_gen n := hf (P.measurableSet_gen n)

@[simp]
theorem index_pullback (P : MeasurablePartition Y) {f : X → Y} (hf : Measurable f) (x : X) :
    (P.pullback hf).index x = P.index (f x) := rfl

variable [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]

/-- The conditionals of a pushed-forward measure are the pushforwards of
the conditionals along the pulled-back partition. -/
theorem ae_condMeasure_map (P : MeasurablePartition Y) {f : X → Y} (hf : Measurable f)
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, P.condMeasure (μ.map f) (f x) =
      ((P.pullback hf).condMeasure μ x).map f := by
  let Q := P.pullback hf
  let g := fun y : Y => (P.index y, y)
  let h := fun x : X => (Q.index x, x)
  have hg : Measurable g := P.measurable_index.prodMk measurable_id
  have hh : Measurable h := Q.measurable_index.prodMk measurable_id
  let μ₁ := μ.map h
  let μ₂ := (μ.map f).map g
  have hpush : μ₁.map (Prod.map id f) = μ₂ := by
    change (μ.map h).map (Prod.map id f) = (μ.map f).map g
    rw [Measure.map_map (measurable_id.prodMap hf) hh, Measure.map_map hg hf]
    rfl
  have hfst₁ : μ₁.fst = μ.map Q.index :=
    Measure.fst_map_prodMk Q.measurable_index measurable_id
  have hfst₂ : μ₂.fst = μ₁.fst := by
    change ((μ.map f).map (fun y => (P.index y, id y))).fst = μ₁.fst
    rw [Measure.fst_map_prodMk P.measurable_index measurable_id,
      Measure.map_map P.measurable_index hf, hfst₁]
    rfl
  have hdis : μ₂.fst ⊗ₘ μ₁.condKernel.map f = μ₂ := by
    rw [hfst₂, Measure.compProd_map hf, μ₁.disintegrate μ₁.condKernel, hpush]
  have heq : μ₂.condKernel =ᵐ[μ₂.fst] μ₁.condKernel.map f :=
    Kernel.ae_eq_of_compProd_eq ((μ₂.disintegrate μ₂.condKernel).trans hdis.symm)
  rw [hfst₂, hfst₁] at heq
  filter_upwards [ae_of_ae_map Q.measurable_index.aemeasurable heq] with x hx
  change μ₂.condKernel (Q.index x) = (μ₁.condKernel (Q.index x)).map f
  rw [hx, Kernel.map_apply _ hf]

end RenormalisationCLT.Pesin.MeasurablePartition

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A density in measurable coordinates transforms by precomposition with the inverse. -/
theorem map_withDensity_equiv (e : X ≃ᵐ Y) (m : Measure X) {ρ : X → ℝ≥0∞}
    (hρ : Measurable ρ) :
    (m.withDensity ρ).map e = (m.map e).withDensity (ρ ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, Measure.restrict_map e.measurable hs,
    lintegral_map (hρ.comp e.symm.measurable) e.measurable]
  simp

/-- Change of variables for densities of conditionals. The reference change of
variables is stated as pushforward of the Jacobian-weighted reference measure. -/
theorem map_withDensity_div_jacobian (e : X ≃ᵐ Y) (m : Measure X) (m' : Measure Y)
    {J ρ : X → ℝ≥0∞} (hJ : Measurable J) (hρ : Measurable ρ)
    (hJpos : ∀ᵐ x ∂m, J x ≠ 0 ∧ J x ≠ ∞)
    (hpush : (m.withDensity J).map e = m') :
    (m.withDensity ρ).map e = m'.withDensity (fun y => (J (e.symm y))⁻¹ * ρ (e.symm y)) := by
  let w (x : X) := (J x)⁻¹ * ρ x
  have hw : Measurable w := hJ.inv.mul hρ
  have hsplit : (m.withDensity J).withDensity w = m.withDensity ρ := by
    rw [← withDensity_mul m hJ hw]
    apply withDensity_congr_ae
    filter_upwards [hJpos] with x hx
    simp only [Pi.mul_apply, w, ← mul_assoc, ENNReal.mul_inv_cancel hx.1 hx.2, one_mul]
  rw [← hsplit, map_withDensity_equiv e _ hw, hpush]
  rfl

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
