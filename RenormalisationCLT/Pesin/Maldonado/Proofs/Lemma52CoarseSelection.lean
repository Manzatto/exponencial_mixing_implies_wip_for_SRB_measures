import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Pruning
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52B1

/-! Use the aggregate conditional loss to select intermediate boxes. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsProbabilityMeasure μ] {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {τ ε ρ : ℝ}

private theorem biUnion_inter_eq {ι X : Type*} [DecidableEq ι]
    {B : ι → Set X} (hBd : Pairwise (Function.onFun Disjoint B)) (s t : Finset ι) :
    (⋃ i ∈ s ∩ t, B i) = (⋃ i ∈ s, B i) ∩ (⋃ i ∈ t, B i) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp hx
    exact ⟨mem_iUnion₂.mpr ⟨i, (Finset.mem_inter.mp hi).1, hix⟩,
      mem_iUnion₂.mpr ⟨i, (Finset.mem_inter.mp hi).2, hix⟩⟩
  · rintro ⟨hs, ht⟩
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp hs
    obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp ht
    have hij : i = j := by
      by_contra hn
      exact (Set.disjoint_left.mp (hBd hn)) hix hjx
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_inter.mpr ⟨hi, hij.symm ▸ hj⟩, hix⟩

set_option maxHeartbeats 450000 in
/-- With the first equidistribution estimate and a small total conditional
mass of bad endpoints, retain coarse boxes carrying most of the reference
measure and compare their complete crossings to their ambient masses. -/
theorem ae_lemma52_select_coarse_crossings {ι : Type*} [DecidableEq ι] [Countable ι]
    (n : ℕ) (P : UnstablePieces C τ ε ρ) (H : Set M) (hH : MeasurableSet H)
    (Box V : ι → Set M) (J : Finset ι) (hB : ∀ i, MeasurableSet (Box i))
    (hBd : Pairwise (Function.onFun Disjoint Box))
    (hV : ∀ i ∈ J, MeasurableSet (V i)) (hVB : ∀ i ∈ J, V i ⊆ Box i)
    (hNull : ∀ i ∈ J, μ ((P.K \ H) ∩ (⇑T)^[n] ⁻¹' (Box i \ V i)) = 0)
    {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    (hJ : 1 - p < μ.real (⋃ i ∈ J, Box i))
    (hLoss : ∀ w, (P.cond w).real H ≤ p)
    (hE1 : ∀ w, ∃ s : Finset ι, 1 - p < μ.real (⋃ i ∈ s, Box i) ∧
      ∀ i ∈ s, ApproxMul (1 + p) (P.cond w ((⇑T)^[n] ⁻¹' Box i)) (μ (Box i))) :
    letI := P.mΞ
    ∀ᵐ w ∂P.ζ, ∃ s ⊆ J, 1 - 2 * p - p / t < μ.real (⋃ i ∈ s, Box i) ∧
      ∀ i ∈ s, ((1 + p)⁻¹ - t) * μ.real (Box i) ≤ (P.cond w).real ((⇑T)^[n] ⁻¹' V i) ∧
        (P.cond w).real ((⇑T)^[n] ⁻¹' V i) ≤ (1 + p) * μ.real (Box i) := by
  let : MeasurableSpace P.Ξ := P.mΞ
  let : IsMarkovKernel P.cond := P.cond_isMarkov
  let F (i : ι) := (⇑T)^[n] ⁻¹' Box i
  let W (i : ι) := (⇑T)^[n] ⁻¹' V i
  let L (i : ι) := F i \ W i
  let Bad (i : ι) := L i ∩ H
  have hT := T.continuous.measurable.iterate n
  have hL (i : ι) (hi : i ∈ J) : MeasurableSet (L i) := (hT (hB i)).diff (hT (hV i hi))
  have hAE (i : ι) (hi : i ∈ J) : ∀ᵐ w ∂P.ζ, P.cond w (L i \ H) = 0 := by
    apply P.ae_cond_null ((hL i hi).diff hH)
    have hEq : (L i \ H) ∩ P.K = (P.K \ H) ∩ (⇑T)^[n] ⁻¹' (Box i \ V i) := by
      ext x
      simp only [L, F, W, Set.mem_sdiff, mem_inter_iff, mem_preimage]
      tauto
    rw [hEq]
    exact hNull i hi
  filter_upwards [(eventually_all_finset J).2 hAE] with w hw
  let ν := P.cond w
  have hAEbad (i : ι) (hi : i ∈ J) : ν.real (Bad i) = ν.real (L i) := by
    have hBadEq : Bad i = L i \ (L i \ H) := by
      ext x
      simp only [Bad, mem_inter_iff, Set.mem_sdiff]
      tauto
    have hEq : Bad i =ᵐ[ν] L i := hBadEq ▸
      sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (hw i hi))
    exact congrArg ENNReal.toReal (measure_congr hEq)
  obtain ⟨s, hsCover, hsComp⟩ := hE1 w
  have hsJ : s ∩ J ⊆ J := Finset.inter_subset_right
  have hCover : 1 - 2 * p < μ.real (⋃ i ∈ s ∩ J, Box i) := by
    let U := ⋃ i ∈ s, Box i
    let V' := ⋃ i ∈ J, Box i
    have hV' : MeasurableSet V' := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ : i ∈ J => hB i
    have hIntersection := measureReal_union_add_inter (s := U) hV' (measure_ne_top μ U)
      (measure_ne_top μ V')
    have hUnion : μ.real (U ∪ V') ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans (by rw [probReal_univ])
    rw [biUnion_inter_eq hBd]
    change 1 - 2 * p < μ.real (U ∩ V')
    change 1 - p < μ.real U at hsCover
    change 1 - p < μ.real V' at hJ
    linarith
  have hComp (i : ι) (hi : i ∈ s ∩ J) :
      μ.real (Box i) ≤ (1 + p) * ν.real (F i) ∧ ν.real (F i) ≤ (1 + p) * μ.real (Box i) := by
    have h := hsComp i (Finset.mem_inter.mp hi).1
    have hCoef : 0 ≤ 1 + p := by positivity
    have hFin {a : Set M} {ν' : Measure M} [IsFiniteMeasure ν'] :
        ENNReal.ofReal (1 + p) * ν' a ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    exact ⟨by simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCoef] using
        ENNReal.toReal_mono hFin h.2,
      by simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCoef] using
        ENNReal.toReal_mono hFin h.1⟩
  obtain ⟨s', hs', hCover', hRetained⟩ := lemma52_select_coarse_boxes_of_aggregate_loss μ ν
    (s ∩ J) Box F Bad H (show 0 < 1 + p by positivity) ht (fun i _ => hB i) (fun _ _ _ _ hij => hBd hij)
    (fun _ _ _ _ hij => (hBd hij).preimage _) (fun i hi => (hL i (hsJ hi)).inter hH)
    (fun _ _ => inter_subset_left.trans sdiff_subset) (fun _ _ => inter_subset_right)
    (hLoss w) hCover hComp
  refine ⟨s', hs'.trans hsJ, hCover', fun i hi => ?_⟩
  have hji := hsJ (hs' hi)
  have hBadF : Bad i ⊆ F i := inter_subset_left.trans sdiff_subset
  have hWFi : W i ⊆ F i := preimage_mono (hVB i hji)
  have hComp' := hRetained i hi
  rw [measureReal_sdiff hBadF ((hL i hji).inter hH), hAEbad i hji,
    show L i = F i \ W i by rfl, measureReal_sdiff hWFi (hT (hV i hji))] at hComp'
  rwa [sub_sub_cancel] at hComp'

end RenormalisationCLT.Pesin.Maldonado
