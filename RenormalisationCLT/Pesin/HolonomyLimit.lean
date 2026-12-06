import RenormalisationCLT.Pesin.PlaqueDisintegration
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Passing a measure bound to a limit of transverse maps

Uniform domination for approximating transverse maps passes to the limiting holonomy.
-/

open MeasureTheory MeasureTheory.Measure Filter Topology Set
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin

variable {A V : Type*} [MeasurableSpace A] [MetricSpace V] [MeasurableSpace V] [BorelSpace V]

/-- A comparison on closed sets passes to the limiting pushforward when the
transverse maps converge almost everywhere and their mass error tends to zero. -/
theorem le_map_of_ae_tendsto_of_error (θ : Measure A) [IsFiniteMeasure θ]
    (κ : Measure V) [IsFiniteMeasure κ] [κ.WeaklyRegular]
    {f : ℕ → A → V} {h : A → V} (hf : ∀ n, Measurable (f n)) (hh : Measurable h)
    (hlim : ∀ᵐ a ∂θ, Tendsto (fun n => f n a) atTop (𝓝 (h a)))
    {r : ℕ → ℝ≥0∞} (hr : Tendsto r atTop (𝓝 0))
    (hle : ∀ F : Set V, IsClosed F → ∀ᶠ n in atTop, κ F ≤ (θ.map (f n)) F + r n) :
    κ ≤ θ.map h := by
  let measures (n : ℕ) : FiniteMeasure V := ⟨θ.map (f n), inferInstance⟩
  let limit : FiniteMeasure V := ⟨θ.map h, inferInstance⟩
  have hweak : Tendsto measures atTop (𝓝 limit) := by
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    have hmap (u : A → V) (hu : Measurable u) :
        (∫ x, g x ∂θ.map u) = ∫ a, g (u a) ∂θ :=
      integral_map hu.aemeasurable g.continuous.measurable.aestronglyMeasurable
    change Tendsto (fun n => ∫ x, g x ∂θ.map (f n)) atTop (𝓝 (∫ x, g x ∂θ.map h))
    simp only [hmap _ (hf _), hmap _ hh]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
    · exact Eventually.of_forall fun n => (g.continuous.measurable.comp (hf n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all θ fun x => g.norm_coe_le_norm (f n x)
    · exact integrable_const _
    · exact hlim.mono fun a ha => (g.continuous.continuousAt.tendsto.comp ha)
  have hclosed (F : Set V) (hF : IsClosed F) : κ F ≤ θ.map h F := by
    have hl : κ F ≤ limsup (fun n => (measures n : Measure V) F) atTop := by
      rw [← ENNReal.limsup_add_of_right_tendsto_zero hr]
      refine le_limsup_of_le (by isBoundedDefault) ?_
      intro b hb
      obtain ⟨n, hn₁, hn₂⟩ := ((hle F hF).and hb).exists
      exact hn₁.trans hn₂
    exact hl.trans (FiniteMeasure.limsup_measure_closed_le_of_tendsto hweak hF)
  refine Measure.le_iff.mpr (fun S hS => ?_)
  rw [hS.measure_eq_iSup_isClosed_of_ne_top (μ := κ) (measure_ne_top κ S)]
  exact iSup_le fun F => iSup_le fun hFS => iSup_le fun hF =>
    (hclosed F hF).trans (measure_mono hFS)

/-- A comparison of finite measures passes to an almost everywhere pointwise
limit of the maps used to push forward the larger measure. -/
theorem le_map_of_ae_tendsto (θ : Measure A) [IsFiniteMeasure θ]
    (κ : Measure V) [IsFiniteMeasure κ] [κ.WeaklyRegular]
    {f : ℕ → A → V} {h : A → V} (hf : ∀ n, Measurable (f n)) (hh : Measurable h)
    (hlim : ∀ᵐ a ∂θ, Tendsto (fun n => f n a) atTop (𝓝 (h a)))
    (hle : ∀ᶠ n in atTop, κ ≤ θ.map (f n)) :
    κ ≤ θ.map h :=
  le_map_of_ae_tendsto_of_error θ κ hf hh hlim (r := fun _ => 0) tendsto_const_nhds
    (fun F _ => hle.mono (fun _ hn => by simpa only [add_zero] using hn F))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform upper Jacobian bounds on approximating transverse maps yield
absolute continuity in the required direction. The domains may vary if
the mass of the missed target tends to zero. -/
theorem restrict_absolutelyContinuous_of_approximate_transverse_maps
    (ν : Measure E) [IsAddHaarMeasure ν] {A B : Set E}
    [IsFiniteMeasure (ν.restrict A)] [IsFiniteMeasure (ν.restrict B)] [(ν.restrict B).WeaklyRegular]
    {U : ℕ → Set E} {f : ℕ → E → E} {h : E → E}
    (hU : ∀ n, MeasurableSet (U n)) (hUA : ∀ n, U n ⊆ A)
    (hf : ∀ n, Measurable (f n)) (hh : Measurable h)
    (hlim : ∀ᵐ a ∂(ν.restrict A), Tendsto (fun n => f n a) atTop (𝓝 (h a)))
    (hinj : ∀ n, InjOn (f n) (U n)) {J : ℝ}
    {D : ℕ → E → E →L[ℝ] E}
    (hD : ∀ n, ∀ x ∈ U n, HasFDerivWithinAt (f n) (D n x) (U n) x)
    (hJac : ∀ n, ∀ x ∈ U n, |LinearMap.det (D n x : E →ₗ[ℝ] E)| ≤ J)
    (hLoss : Tendsto (fun n => ν (B \ f n '' U n)) atTop (𝓝 0)) :
    ν.restrict B ≪ (ν.restrict A).map h := by
  let b := ENNReal.ofReal J
  let θ := b • ν.restrict A
  have : IsFiniteMeasure θ := ⟨by
    simp only [θ, _root_.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (ν.restrict A) _)⟩
  have hlim' : ∀ᵐ a ∂θ, Tendsto (fun n => f n a) atTop (𝓝 (h a)) :=
    ae_smul_measure hlim b
  have hDom : ν.restrict B ≤ θ.map h := by
    apply le_map_of_ae_tendsto_of_error θ (ν.restrict B) hf hh hlim' hLoss
    intro S hS
    filter_upwards with n
    let W := (f n) ⁻¹' S ∩ U n
    have hW : MeasurableSet W := ((hf n) hS.measurableSet).inter (hU n)
    have hV : S ∩ B ⊆ f n '' W ∪ (B \ f n '' U n) := by
      intro y hy
      by_cases hy' : y ∈ f n '' U n
      · obtain ⟨x, hx, rfl⟩ := hy'
        exact Or.inl ⟨x, ⟨hy.1, hx⟩, rfl⟩
      · exact Or.inr ⟨hy.2, hy'⟩
    have hArea :
        ν (f n '' W) = ∫⁻ x in W, ENNReal.ofReal |LinearMap.det (D n x : E →ₗ[ℝ] E)| ∂ν :=
      (lintegral_abs_det_fderiv_eq_addHaar_image ν hW
        (fun x hx => (hD n x hx.2).mono inter_subset_right) ((hinj n).mono inter_subset_right)).symm
    have hBound : ν (f n '' W) ≤ b * ν W := by
      rw [hArea, ← setLIntegral_const]
      exact setLIntegral_mono' hW fun x hx => ENNReal.ofReal_le_ofReal (hJac n x hx.2)
    have hRef : ν W ≤ ((ν.restrict A).map (f n)) S := by
      rw [Measure.map_apply (hf n) hS.measurableSet, Measure.restrict_apply ((hf n) hS.measurableSet)]
      exact measure_mono (inter_subset_inter_right _ (hUA n))
    calc
      (ν.restrict B) S = ν (S ∩ B) := Measure.restrict_apply hS.measurableSet
      _ ≤ ν (f n '' W) + ν (B \ f n '' U n) := (measure_mono hV).trans (measure_union_le _ _)
      _ ≤ b * ((ν.restrict A).map (f n)) S + ν (B \ f n '' U n) :=
        add_le_add (hBound.trans (mul_le_mul_right hRef b)) le_rfl
      _ = θ.map (f n) S + ν (B \ f n '' U n) := by
        change _ = ((b • ν.restrict A).map (f n)) S + _
        rw [Measure.map_smul _ (hf n).aemeasurable, _root_.smul_apply, smul_eq_mul]
  have hle : ν.restrict B ≤ b • (ν.restrict A).map h := by simpa only [θ, Measure.map_smul _ hh.aemeasurable] using hDom
  exact hle.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.rfl.smul_left _)

end RenormalisationCLT.Pesin
