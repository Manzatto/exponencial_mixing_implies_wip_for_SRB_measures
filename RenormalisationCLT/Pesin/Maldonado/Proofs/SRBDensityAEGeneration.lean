import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityIdentification

/-! Detect the target Radon–Nikodym derivative by an almost-everywhere generating refinement. -/

open Filter Function MeasureTheory Metric Set

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

variable {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]

/-- It suffices that almost every target point be separated from all other
points by the partition codes. On this conull set the code has a measurable
inverse, and off it the target Radon–Nikodym derivative vanishes. -/
theorem aestronglyMeasurable_rnDeriv_of_ae_separates
    (P : ℕ → MeasurablePartition X) {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hSep : ∀ᵐ x ∂μ, ∀ y, (∀ n, y ∈ (P n).atom x) → x = y) :
    AEStronglyMeasurable[⨆ n : ℕ, MeasurableSpace.comap (P n).index inferInstance]
      (fun x => (μ.rnDeriv ν x).toReal) ν := by
  classical
  rw [ae_iff] at hSep
  obtain ⟨D₀, hBad, hD₀, hNull⟩ := exists_measurable_superset_of_null hSep
  let D := D₀ᶜ
  have hD : MeasurableSet D := hD₀.compl
  have hGood (x : D) (y : X) : (∀ n, y ∈ (P n).atom x.val) → x.val = y := by
    intro hy
    by_contra hne
    exact x.property (hBad (fun h => hne (h y hy)))
  let code (x : X) (n : ℕ) := (P n).index x
  have hCode : Measurable code := Measurable.of_eval fun n => (P n).measurable_index
  let encode (x : D) := code x.val
  have hInj (x : D) (y : X) (h : encode x = code y) : x.val = y :=
    hGood x y (fun n => (congrFun h n).symm)
  let := hD.standardBorel
  have hEmbed : MeasurableEmbedding encode :=
    (hCode.comp measurable_subtype_coe).measurableEmbedding fun x y h => Subtype.ext (hInj x y h)
  let d (x : X) := (μ.rnDeriv ν x).toReal
  let dD (x : D) := d x.val
  let read := Function.extend encode dD (fun _ => 0)
  have hdD : Measurable dD :=
    (Measure.measurable_rnDeriv μ ν).ennreal_toReal.comp measurable_subtype_coe
  have hRead : Measurable read := hEmbed.measurable_extend hdD measurable_const
  have heq (x : X) : read (code x) = D.indicator d x := by
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      exact hEmbed.injective.extend_apply dD _ ⟨x, hx⟩
    · have hNot : ¬ ∃ a : D, encode a = code x := by
        rintro ⟨a, ha⟩
        exact hx ((hInj a x ha) ▸ a.property)
      rw [indicator_of_notMem hx]
      exact Function.extend_apply' dD _ (code x) hNot
  have hFull : μ.restrict D = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    have he : {x : X | x ∉ D} = D₀ := by
      ext y
      simp [D]
    rw [he]
    exact hNull
  have hDeriv := Measure.rnDeriv_restrict μ ν hD
  rw [hFull] at hDeriv
  have hAE : d =ᵐ[ν] read ∘ code := by
    filter_upwards [hDeriv] with x hx
    have hx' : μ.rnDeriv ν x = D.indicator (μ.rnDeriv ν) x := hx
    rw [Function.comp_apply, heq]
    by_cases hxD : x ∈ D
    · rw [indicator_of_mem hxD]
    · rw [indicator_of_notMem hxD]
      change (μ.rnDeriv ν x).toReal = 0
      rw [hx', indicator_of_notMem hxD, ENNReal.toReal_zero]
  have hCodeLimit : @Measurable X (ℕ → ℕ → Bool)
      (⨆ n : ℕ, MeasurableSpace.comap (P n).index inferInstance) inferInstance code := by
    rw [← MeasurableSpace.comap_process_pi (fun n : ℕ => (P n).index)]
    exact Measurable.of_comap_le le_rfl
  exact ⟨read ∘ code, (hRead.comp hCodeLimit).stronglyMeasurable, hAE⟩

/-- Almost-everywhere shrinking of the partition atoms is enough to make
the target Radon–Nikodym derivative measurable in the increasing limit. -/
theorem aestronglyMeasurable_rnDeriv_of_ae_shrinking [MetricSpace X]
    (P : ℕ → MeasurablePartition X) {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hShrink : ∀ᵐ x ∂μ, ∀ ε > 0, ∃ n, (P n).atom x ⊆ ball x ε) :
    AEStronglyMeasurable[⨆ n : ℕ, MeasurableSpace.comap (P n).index inferInstance]
      (fun x => (μ.rnDeriv ν x).toReal) ν := by
  apply aestronglyMeasurable_rnDeriv_of_ae_separates P
  filter_upwards [hShrink] with x hx
  intro y hy
  by_contra hne
  obtain ⟨n, hn⟩ := hx (dist y x) (dist_pos.mpr (fun he => hne he.symm))
  exact (lt_irrefl (dist y x)) (hn (hy n))

end RenormalisationCLT.Pesin.MeasurablePartition
