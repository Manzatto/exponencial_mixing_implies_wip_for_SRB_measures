import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityAux
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartA1

/-! Restricting the quotient in the selection step of Lemma 5.1.
The construction takes a measurable plaque index and an existing disintegration. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]

/-- Sets whose masses approach one contain almost every point in at least one
member of any eventually retained index family. -/
theorem ae_mem_some_set_of_measure_tendsto_one (μ : Measure X) [IsProbabilityMeasure μ]
    {ι : Type*} {F : Filter ι} [F.NeBot] {s : Set ι} (hs : s ∈ F)
    (A : ι → Set X) (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hT : Tendsto (fun i => μ (A i)) F (nhds 1)) : ∀ᵐ x ∂μ, ∃ i ∈ s, x ∈ A i := by
  have hSmall : Tendsto (fun i => 1 - μ (A i)) F (nhds 0) :=
    (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top (fun _ => prob_le_one)).mpr hT
  rw [ae_iff]
  refine le_antisymm (ge_of_tendsto hSmall ?_) bot_le
  filter_upwards [hs] with i hi
  rw [← prob_compl_eq_one_sub (hA i hi)]
  exact measure_mono (fun _ hx hxA => hx ⟨i, hi, hxA⟩)

/-- Selecting a measurable subset of indices keeps the full plaque at each retained
index and restricts the quotient measure. -/
theorem restrict_disintegration_to_indices (μ : Measure X) (ν : Measure Z)
    (κ : Kernel Z X) [IsMarkovKernel κ] (plaque : Z → Set X)
    (idx : X → Z) (hidx : Measurable idx)
    (hidxW : ∀ w, ∀ x ∈ plaque w, idx x = w)
    (hκ : ∀ w, ∀ᵐ x ∂κ w, x ∈ plaque w)
    {K : Set X} (hK : MeasurableSet K)
    (hdisint : ∀ A, MeasurableSet A → μ (A ∩ K) = ∫⁻ w, κ w A ∂ν)
    {s : Set Z} (hs : MeasurableSet s) :
    MeasurableSet (K ∩ idx ⁻¹' s) ∧ μ (K ∩ idx ⁻¹' s) = ν s ∧
      ∀ A, MeasurableSet A →
        μ (A ∩ (K ∩ idx ⁻¹' s)) =
          ∫⁻ w : s, (κ.comap Subtype.val measurable_subtype_coe) w A ∂(ν.comap (↑)) := by
  have hRestrict (A : Set X) (hA : MeasurableSet A) :
      μ (A ∩ (K ∩ idx ⁻¹' s)) = ∫⁻ w in s, κ w A ∂ν := by
    rw [show A ∩ (K ∩ idx ⁻¹' s) = (idx ⁻¹' s ∩ A) ∩ K by
        ext x; simp only [mem_inter_iff]; tauto,
      hdisint _ ((hidx hs).inter hA)]
    simp_rw [SRBDensityAux.kernel_apply_preimage_inter plaque idx hidxW κ hκ s A]
    exact lintegral_indicator hs _
  refine ⟨hK.inter (hidx hs), ?_, ?_⟩
  · have h := hRestrict univ MeasurableSet.univ
    simpa [measure_univ, lintegral_const] using h
  · intro A hA
    rw [hRestrict A hA]
    exact (lintegral_subtype_comap hs (fun w => κ w A)).symm

/-- Before pruning a disintegration, remove a measurable null set of bad indices
to promote an almost everywhere estimate to every index of the retained set. -/
theorem exists_measurable_index_subset_of_ae (ν : Measure Z) {s : Set Z} (hs : MeasurableSet s)
    {p : Z → Prop} (hp : ∀ᵐ w ∂ν, p w) :
    ∃ s' ⊆ s, MeasurableSet s' ∧ ν s' = ν s ∧ ∀ w ∈ s', p w := by
  classical
  have hBad : ν {w | ¬ p w} = 0 := ae_iff.mp hp
  obtain ⟨B, hSub, hB, hNull⟩ := exists_measurable_superset_of_null hBad
  refine ⟨s \ B, sdiff_subset, hs.diff hB,
    measure_congr (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hNull)), ?_⟩
  intro w hw
  by_contra hn
  exact hw.2 (hSub hn)

/-- The selection of full source plaques for (U1) and (U3).
An additional almost everywhere property, such as the finitely many comparisons
from (P8), holds at every index of the selected subfamily. -/
theorem exists_lemma51_retained_indices [MetricSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Z) (κ : Kernel Z X) [IsMarkovKernel κ] (plaque : Z → Set X)
    (idx : X → Z) (hidx : Measurable idx) (hidxW : ∀ w, ∀ x ∈ plaque w, idx x = w)
    (hκ : ∀ w, ∀ᵐ x ∂κ w, x ∈ plaque w) {K H : Set X} (hK : MeasurableSet K)
    (hdisint : ∀ A, MeasurableSet A → μ (A ∩ K) = ∫⁻ w, κ w A ∂ν)
    (hH : MeasurableSet H) {a b t ε : ℝ} (ht : 0 < t) (htε : t < ε) (hε₁ : ε ≤ 1)
    (hBudget : b + a / t < ε)
    (hMass : ENNReal.ofReal (1 - b) < μ K)
    (hExc : μ H < ENNReal.ofReal a) {p : Z → Prop} (hp : ∀ᵐ w ∂ν, p w) :
    ∃ s : Set Z, MeasurableSet s ∧ MeasurableSet (K ∩ idx ⁻¹' s) ∧
      ENNReal.ofReal (1 - ε) < μ (K ∩ idx ⁻¹' s) ∧
      (∀ w ∈ s, κ w H < ENNReal.ofReal ε ∧ p w) ∧
      ∀ A, MeasurableSet A →
        μ (A ∩ (K ∩ idx ⁻¹' s)) =
          ∫⁻ w : s, (κ.comap Subtype.val measurable_subtype_coe) w A ∂(ν.comap (↑)) := by
  let tSet := {w | κ w H ≤ ENNReal.ofReal t}
  have hT : MeasurableSet tSet := measurableSet_le (κ.measurable_coe hH) measurable_const
  have hMarkov : ENNReal.ofReal (1 - b - a / t) ≤ ν tSet :=
    appendix_lemma_proof' μ ν κ K hdisint H hH a b t ht hExc hMass
  obtain ⟨s, hSub, hs, hνs, hsGood⟩ := exists_measurable_index_subset_of_ae ν hT hp
  obtain ⟨hKs, hμs, hdisint'⟩ :=
    restrict_disintegration_to_indices μ ν κ plaque idx hidx hidxW hκ hK hdisint hs
  refine ⟨s, hs, hKs, ?_, ?_, hdisint'⟩
  · rw [hμs, hνs]
    have hgap : 1 - ε < 1 - b - a / t := by linarith
    exact ((ENNReal.ofReal_lt_ofReal_iff ((sub_nonneg.mpr hε₁).trans_lt hgap)).2 hgap).trans_le hMarkov
  · intro w hw
    have hBound : κ w H ≤ ENNReal.ofReal t := hSub hw
    exact ⟨hBound.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (ht.trans htε)).2 htε), hsGood w hw⟩

/-- Restrict the underlying set to an ambient conull set. The retained
conditionals agree with the original ones and are concentrated on the cut
plaques. This is the measure-theoretic version and does not assert that the
cut plaques are connected. -/
theorem restrict_disintegration_to_conull (μ : Measure X) (ν : Measure Z)
    (κ : Kernel Z X) (plaque : Z → Set X) (hκ : ∀ w, ∀ᵐ x ∂κ w, x ∈ plaque w)
    {K G : Set X} (hK : MeasurableSet K) (hG : MeasurableSet G) (hGnull : μ Gᶜ = 0)
    (hdisint : ∀ A, MeasurableSet A → μ (A ∩ K) = ∫⁻ w, κ w A ∂ν) :
    ∃ s : Set Z, MeasurableSet s ∧ ν sᶜ = 0 ∧ MeasurableSet (K ∩ G) ∧ μ (K ∩ G) = μ K ∧
      (∀ w : s, ∀ᵐ x ∂κ (w : Z), x ∈ plaque (w : Z) ∩ G) ∧
      ∀ A, MeasurableSet A → μ (A ∩ (K ∩ G)) =
        ∫⁻ w : s, (κ.comap Subtype.val measurable_subtype_coe) w A ∂(ν.comap (↑)) := by
  let s := {w | κ w Gᶜ = 0}
  have hs : MeasurableSet s := measurableSet_eq_fun (κ.measurable_coe hG.compl) measurable_const
  have hNull : ∫⁻ w, κ w Gᶜ ∂ν = 0 := by
    rw [← hdisint _ hG.compl]
    exact measure_mono_null inter_subset_left hGnull
  have hsAE : ∀ᵐ w ∂ν, w ∈ s :=
    (lintegral_eq_zero_iff (κ.measurable_coe hG.compl)).mp hNull
  have hsNull : ν sᶜ = 0 := ae_iff.mp hsAE
  have hGAE : ∀ᵐ x ∂μ, x ∈ G := ae_iff.mpr hGnull
  have hKAE : K ∩ G =ᵐ[μ] K := by
    filter_upwards [hGAE] using fun _ hx => by simp [hx]
  refine ⟨s, hs, hsNull, hK.inter hG, measure_congr hKAE, ?_, ?_⟩
  · intro w
    have hw : ∀ᵐ x ∂κ (w : Z), x ∈ G := ae_iff.mpr w.property
    exact (hκ w).and hw
  · intro A hA
    calc
      μ (A ∩ (K ∩ G)) = μ (A ∩ K) := by
        apply measure_congr
        filter_upwards [hGAE] using fun _ hx => by simp [hx]
      _ = ∫⁻ w, κ w A ∂ν := hdisint A hA
      _ = ∫⁻ w in s, κ w A ∂ν := by rw [Measure.restrict_eq_self_of_ae_mem hsAE]
      _ = _ := (lintegral_subtype_comap hs (fun w => κ w A)).symm

end RenormalisationCLT.Pesin.Maldonado
