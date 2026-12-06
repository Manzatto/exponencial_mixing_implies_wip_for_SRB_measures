import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSPullbackSaturation
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSSelection
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesP8
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52E1

/-! Equidistribution of unstable conditionals on the selected components. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

private theorem approxMul_toReal {x y : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) (hx : x ≠ ∞) (hy : y ≠ ∞)
    (h : ApproxMul a x y) : x.toReal ≤ a * y.toReal ∧ y.toReal ≤ a * x.toReal := by
  constructor
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) h.1
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx) h.2

private theorem measureReal_pair_retained {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {S G : Set X} (hG : MeasurableSet G) {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1)
    (hLoss : μ.real (S \ G) ≤ a * μ.real S) :
    μ.real (S ∩ G) ≤ (1 - a)⁻¹ * μ.real S ∧ μ.real S ≤ (1 - a)⁻¹ * μ.real (S ∩ G) := by
  have hPos : 0 < 1 - a := sub_pos.mpr ha₁
  rw [← div_eq_inv_mul, ← div_eq_inv_mul]
  constructor
  · apply (le_div_iff₀ hPos).mpr
    rw [mul_comm]
    exact (mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith only [ha])).trans
      (measureReal_mono inter_subset_left)
  · apply (le_div_iff₀ hPos).mpr
    have hAdd := measureReal_inter_add_sdiff (μ := μ) (s := S) hG
    nlinarith only [hAdd, hLoss]

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsProbabilityMeasure μ] {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B Bb : BoxFamily M du ds}
  {τ e D γ ξ r l ξb rb lb : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 700000 in
/-- Use (P8) for the good union and for each saturated terminal slice,
then apply the single-conditional mass selection of (E1). -/
theorem ae_lemma51_E1_of_selectedFoliation
    (hB : IsGoodBoxFamily C τ (e ^ 1000) D γ l r ξ B)
    (hBb : IsGoodBoxFamily C τ (e ^ 1000) D γ lb rb ξb Bb)
    (he : e ∈ Ioo 0 (1 / 8 : ℝ)) (hD : 0 < D) (hξ : 0 < ξ)
    {ε A η : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : A ≤ 1 / 2)
    (hBudget : (1 + e ^ 10) * (1 - e ^ 5)⁻¹ * (1 - e ^ 1000)⁻¹ * (1 + e ^ 1000) ≤ 1 + ε ^ 2 / 32)
    (hCover : 1 - ε ^ 2 / 32 < (1 - e ^ 2 * (1 - e ^ 1000)⁻¹) / (1 + e ^ 1000))
    (P : PlaqueDisintegration C B ξ r l τ) (hP8 : P8On P γ A η (e ^ 1000) (du + ds))
    (n : ℕ) (j : Fin B.N) (Ij : Finset (Fin Bb.N)) (Good : Set M)
    (hOpen : IsOpen Good) (hGU : Good ⊆ B.pullbackSet C Bb ξ r ξb rb n j Ij)
    (hSat : ∀ x ∈ Good, connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x ⊆ Good)
    (hMass : (1 - e ^ 2) * μ.real (B.box C ξ r j) ≤ μ.real Good)
    (hMix : ∀ i ∈ Ij, ApproxMul (1 + e ^ 10)
      (μ (B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i))
      (μ (B.box C ξ r j) * μ (Bb.box C ξb rb i)))
    (hPair : ∀ i ∈ Ij, let S := B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i
      μ.real (S \ (Good ∩ B.plaqueUnion C ξ r l τ j)) ≤ e ^ 5 * μ.real S)
    (hF1 : ∀ x ∈ Good, IsMostlyVertical γ 1 (B.c j) ξ r
      ((C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x))
    (hF2 : HolonomyJacBoundOn (B.inChart C j ((B.fakeCSLeaf C Bb ξ r ξb rb n j Ij) '' Good))
      (1 / 2) η (B.c j) ξ r) :
    ∀ᵐ w ∂P.quotient, P.boxIndex w = j →
      ∃ Istar ⊆ Ij, ENNReal.ofReal (1 - ε) < μ (⋃ i ∈ Istar, Bb.box C ξb rb i) ∧
      ∀ i ∈ Istar, ApproxMul (1 + ε) (P.kernel w ((⇑T)^[n] ⁻¹' Bb.box C ξb rb i))
        (μ (Bb.box C ξb rb i)) := by
  generalize ht : e ^ (1000 : ℕ) = t at hB hBb hBudget hCover hP8
  have ht₀ : 0 ≤ t := ht ▸ pow_nonneg he.1.le 1000
  have he₁ : e < 1 := he.2.trans (by norm_num)
  have hPowBelow (k : ℕ) (hk : 1 ≤ k) : e ^ k ≤ e := by
    simpa only [pow_one] using pow_le_pow_of_le_one he.1.le he₁.le hk
  have ht_le : t ≤ e := ht ▸ hPowBelow 1000 (by decide)
  have ht₁ : t < 1 := ht_le.trans_lt he₁
  let : MeasurableSpace P.Ξ := P.mΞ
  let : IsMarkovKernel P.kernel := P.isMarkovKernel_kernel
  let S := B.box C ξ r j
  let Q := B.plaqueUnion C ξ r l τ j
  let R (i : Fin Bb.N) := Bb.box C ξb rb i
  let G (i : Fin Bb.N) := Good ∩ (⇑T)^[n] ⁻¹' R i
  let L := B.fakeCSLeaf C Bb ξ r ξb rb n j Ij
  let 𝓛 := L '' Good
  have hP₀ : Q ⊆ S := plaqueUnion_subset_box j
  have hPmeas : MeasurableSet Q := by
    have hEq : S ∩ (⋃ k, B.plaqueUnion C ξ r l τ k) = Q := by
      ext y
      refine ⟨?_, fun hy => ⟨hP₀ hy, mem_iUnion.mpr ⟨j, hy⟩⟩⟩
      rintro ⟨hy, hz⟩
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      by_cases hkj : k = j
      · subst k
        exact hk
      · exact False.elim ((Set.disjoint_left.mp (hB.disjoint hkj)) (plaqueUnion_subset_box k hk) hy)
    rw [← hEq]
    exact (hB.measurableSet_box j).inter P.measurableSet_union
  have hGD : Good ⊆ S := hGU.trans inter_subset_left
  have hGmeas : MeasurableSet Good := hOpen.measurableSet
  have hf : Measurable ((⇑T)^[n]) := (T.continuous.iterate n).measurable
  have hG (i : Fin Bb.N) : MeasurableSet (G i) := hGmeas.inter (hf (hBb.measurableSet_box i))
  have hLeaves : ∀ A ∈ 𝓛, A ⊆ S ∧
      IsMostlyVertical γ 1 (B.c j) ξ r ((C.chart (B.z j)).symm '' A) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun y hy => (connectedComponentIn_subset _ _ hy.1).1, hF1 x hx⟩
  have hLdisj : 𝓛.PairwiseDisjoint id := fakeCSLeaves_pairwiseDisjoint hBb hGU
  have hHol : HolonomyJacBoundOn (B.inChart C j 𝓛) A η (B.c j) ξ r :=
    fun f g hf hg hDf hDg hIn => hF2 f g hf hg (fun x hx => (hDf x hx).trans hA)
      (fun x hx => (hDg x hx).trans hA) hIn
  obtain ⟨hSatG, hSatR⟩ := fakeCS_saturated_pullbacks hBb hGU hSat
  have hPG := hP8 j 𝓛 hLeaves hLdisj hHol Good hGD hGmeas ⟨𝓛, Subset.rfl, hSatG⟩
  have hPR (i : Fin Bb.N) (hi : i ∈ Ij) :=
    hP8 j 𝓛 hLeaves hLdisj hHol (G i) (inter_subset_left.trans hGD) (hG i) (hSatR i hi)
  have hAll := (eventually_all_finset Ij).mpr hPR
  have hA₀ : 0 ≤ 1 + e ^ 10 := by positivity [he.1, ht₀]
  have hA₁ : 0 ≤ 1 + t := by positivity [he.1, ht₀]
  have hPos (k : ℕ) (hk : k ≠ 0) : 0 < 1 - e ^ k :=
    sub_pos.mpr (pow_lt_one₀ he.1.le he₁ hk)
  have hb : 0 ≤ (1 - e ^ 5)⁻¹ := inv_nonneg.mpr (hPos 5 (by decide)).le
  have hc : 0 ≤ (1 - t)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr ht₁.le)
  have hSPos : 0 < μ.real S := ENNReal.toReal_pos
    ((ENNReal.ofReal_pos.mpr (mul_pos hD (pow_pos hξ _))).trans_le (hB.mass j)).ne' (measure_ne_top μ S)
  have hP_loss : μ.real (S \ Q) ≤ t * μ.real S := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ S))
      (hB.plaques_cover j)
    simpa only [Measure.real, Set.sdiff_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht₀] using h
  have hSQ := measureReal_pair_retained μ hPmeas ht₀ ht₁ hP_loss
  rw [inter_eq_right.mpr hP₀] at hSQ
  have hQPos : 0 < μ.real Q := by
    by_contra! h
    have hz := le_antisymm h ENNReal.toReal_nonneg
    have hh := hSQ.2
    rw [hz, mul_zero] at hh
    exact hSPos.not_ge hh
  have hGoodLoss : μ.real (S \ Good) ≤ e ^ 2 * μ.real S := by
    have h := measureReal_inter_add_sdiff (μ := μ) (s := S) hGmeas
    rw [inter_eq_right.mpr hGD] at h
    nlinarith only [hMass, h]
  have hCoverLower : 1 - e ^ 2 * (1 - t)⁻¹ ≤ μ.real (Good ∩ Q) / μ.real Q := by
    have h := measureReal_inter_add_sdiff (μ := μ) (s := Q) hGmeas
    rw [inter_comm Q Good] at h
    have hLost : μ.real (Q \ Good) ≤ e ^ 2 * ((1 - t)⁻¹ * μ.real Q) :=
      ((measureReal_mono (sdiff_subset_sdiff_left hP₀)).trans hGoodLoss).trans
        (mul_le_mul_of_nonneg_left hSQ.2 (sq_nonneg e))
    apply (le_div_iff₀ hQPos).2
    nlinarith only [hLost, h]
  have hMix' (i : Fin Bb.N) (hi : i ∈ Ij) :
      μ.real (S ∩ (⇑T)^[n] ⁻¹' R i) ≤ (1 + e ^ 10) * (μ.real S * μ.real (R i)) ∧
        μ.real S * μ.real (R i) ≤ (1 + e ^ 10) * μ.real (S ∩ (⇑T)^[n] ⁻¹' R i) := by
    simpa only [measureReal_def, ENNReal.toReal_mul] using
      approxMul_toReal hA₀ (measure_ne_top μ _) (ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top μ _))
        (hMix i hi)
  have hPair' (i : Fin Bb.N) (hi : i ∈ Ij) :
      μ.real (G i ∩ Q) ≤ (1 - e ^ 5)⁻¹ * μ.real (S ∩ (⇑T)^[n] ⁻¹' R i) ∧
        μ.real (S ∩ (⇑T)^[n] ⁻¹' R i) ≤ (1 - e ^ 5)⁻¹ * μ.real (G i ∩ Q) := by
    have h := measureReal_pair_retained μ (hGmeas.inter hPmeas) (pow_nonneg he.1.le 5)
      (pow_lt_one₀ he.1.le he₁ (by decide)) (hPair i hi)
    have hEq : (S ∩ (⇑T)^[n] ⁻¹' R i) ∩ (Good ∩ Q) = G i ∩ Q := by
      ext y
      exact ⟨fun hy => ⟨⟨hy.2.1, hy.1.2⟩, hy.2.2⟩, fun hy => ⟨⟨hGD hy.1.1, hy.1.2⟩, hy.1.1, hy.2⟩⟩
    rwa [hEq] at h
  filter_upwards [hPG, hAll] with w hwP hwR
  intro hwj
  let ν := P.kernel w
  have : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (P.kernel w))
  have hCond (A : Set M) (h : ApproxMul (1 + t) (μ (A ∩ Q) / μ Q) (ν A)) :
      ν.real A ≤ (1 + t) * (μ.real (A ∩ Q) / μ.real Q) ∧
        μ.real (A ∩ Q) / μ.real Q ≤ (1 + t) * ν.real A := by
    have hz : μ Q ≠ 0 := fun h => by simp [measureReal_def, h] at hQPos
    have hFin := ENNReal.div_ne_top (measure_ne_top μ (A ∩ Q)) hz
    simpa only [measureReal_def, ENNReal.toReal_div] using
      (approxMul_toReal hA₁ hFin (measure_ne_top ν A) h).symm
  have hGC : ENNReal.ofReal (1 - ε ^ 2 / 32) < ν (⋃ i ∈ Ij, G i) := by
    have hNorm := (hCond Good (hwP hwj).1).2
    have hLow : (1 - e ^ 2 * (1 - t)⁻¹) / (1 + t) ≤ ν.real Good :=
      (div_le_iff₀ (by positivity [he.1, ht₀] : 0 < 1 + t)).2
        (by simpa only [mul_comm (1 + t) (ν.real Good)] using hCoverLower.trans hNorm)
    have hUnion : (⋃ i ∈ Ij, G i) = Good := by
      ext y
      refine ⟨?_, ?_⟩
      · rintro hy
        obtain ⟨i, hi, hG⟩ := mem_iUnion₂.mp hy
        exact hG.1
      · intro hy
        obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hGU hy).2
        exact mem_iUnion₂.mpr ⟨i, hi, hy, hyi⟩
    rw [hUnion, ← ofReal_measureReal (measure_ne_top ν Good)]
    exact (ENNReal.ofReal_lt_ofReal_iff ((by
      nlinarith only [hε₁, sq_nonneg ε, mul_nonneg hε.le (sub_nonneg.mpr hε₁)] : 0 ≤ 1 - ε ^ 2 / 32).trans_lt
      (hCover.trans_le hLow))).mpr (hCover.trans_le hLow)
  obtain ⟨Istar, hs, hC, hEqui⟩ := lemma51_E1_of_good_component_comparisons μ ν ((⇑T)^[n]) hf Ij R G S Q
    hε hε₁ hA₀ hb hA₁ hBudget hSPos hQPos (fun i _ => hBb.measurableSet_box i)
    (fun _ _ _ _ hij => hBb.disjoint hij) (fun i _ => hG i) (fun _ _ => inter_subset_right) hMix' hPair'
    hSQ (fun i hi => hCond (G i) (hwR i hi hwj).1) hGC
  exact ⟨Istar, hs, hC, fun i hi => (hEqui i hi).symm⟩

set_option maxRecDepth 4096 in
private theorem exists_lemma51_selection_precision_aux (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ e ∈ Ioo 0 e₀, e < 1 / 8 ∧
      (1 + e ^ 10) * (1 - e ^ 5)⁻¹ * (1 - e ^ (k + 1))⁻¹ * (1 + e ^ (k + 1)) ≤ 1 + ε ^ 2 / 32 ∧
      1 - ε ^ 2 / 32 < (1 - e ^ 2 * (1 - e ^ (k + 1))⁻¹) / (1 + e ^ (k + 1)) ∧
      3 * e ^ (k + 1) + (2 * e ^ 80) / (ε / 2) < ε := by
  let f (e : ℝ) := (1 + e ^ 10) * (1 - e ^ 5)⁻¹ * (1 - e ^ (k + 1))⁻¹ * (1 + e ^ (k + 1))
  let g (e : ℝ) := (1 - e ^ 2 * (1 - e ^ (k + 1))⁻¹) / (1 + e ^ (k + 1))
  let h (e : ℝ) := 3 * e ^ (k + 1) + (2 * e ^ 80) / (ε / 2)
  have hc (i : ℕ) : ContinuousAt (fun e : ℝ => (1 - e ^ (i + 1))⁻¹) 0 := by
    have hp : Continuous (fun e : ℝ => e ^ (i + 1)) := continuous_id.pow (i + 1)
    exact (continuous_const.sub hp).continuousAt.inv₀ (by
      change (1 : ℝ) - 0 ^ (i + 1) ≠ 0
      simp)
  have hp : Continuous (fun e : ℝ => e ^ (k + 1)) := continuous_id.pow (k + 1)
  have hp' : Continuous (fun e : ℝ => e ^ 10) := continuous_id.pow 10
  have hp₂ : Continuous (fun e : ℝ => e ^ 2) := continuous_id.pow 2
  have hf : ContinuousAt f 0 := by
    exact (((continuous_const.add hp').continuousAt.mul (hc 4)).mul (hc k)).mul
      (continuous_const.add hp).continuousAt
  have hg : ContinuousAt g 0 :=
    (continuousAt_const.sub (hp₂.continuousAt.mul (hc k))).div
      (continuous_const.add hp).continuousAt (by
        change (1 : ℝ) + 0 ^ (k + 1) ≠ 0
        simp)
  have hp₈₀ : Continuous (fun e : ℝ => e ^ 80) := continuous_id.pow 80
  have hh : Continuous h := (continuous_const.mul hp).add ((continuous_const.mul hp₈₀).div_const _)
  have hBudget : f 0 < 1 + ε ^ 2 / 32 := by simp [f]; positivity
  have hCover : 1 - ε ^ 2 / 32 < g 0 := by simp [g]; positivity
  have hLoss : h 0 < ε := by simpa [h] using hε
  obtain ⟨s, hs, hS⟩ := Metric.mem_nhds_iff.mp
    ((hf.eventually_lt continuousAt_const hBudget).and
      ((hg.eventually_const_lt hCover).and (hh.continuousAt.eventually_lt continuousAt_const hLoss)))
  refine ⟨min s (1 / 8), lt_min hs (by norm_num), fun e he => ?_⟩
  have he' : e ∈ Metric.ball 0 s := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos he.1]
    exact he.2.trans_le (min_le_left _ _)
  exact ⟨he.2.trans_le (min_le_right _ _), (hS he').1.le, (hS he').2⟩

/-- The component losses, the product comparison, and the exceptional-set
cut can be made simultaneously small relative to the precision of (E1). -/
theorem exists_lemma51_selection_precision {ε : ℝ} (hε : 0 < ε) :
    ∃ e₀ > 0, ∀ e ∈ Ioo 0 e₀, e < 1 / 8 ∧
      (1 + e ^ 10) * (1 - e ^ 5)⁻¹ * (1 - e ^ 1000)⁻¹ * (1 + e ^ 1000) ≤ 1 + ε ^ 2 / 32 ∧
      1 - ε ^ 2 / 32 < (1 - e ^ 2 * (1 - e ^ 1000)⁻¹) / (1 + e ^ 1000) ∧
      3 * e ^ 1000 + (2 * e ^ 80) / (ε / 2) < ε :=
  exists_lemma51_selection_precision_aux 999 hε

set_option maxRecDepth 4096 in
private theorem lemma51_selection_precision_of_le_aux {k : ℕ} (hk : 2 ≤ k) {ε e : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (he : 0 < e) (heε : e ≤ ε / 128) :
    e < 1 / 8 ∧
      (1 + e ^ 10) * (1 - e ^ 5)⁻¹ * (1 - e ^ k)⁻¹ * (1 + e ^ k) ≤ 1 + ε ^ 2 / 32 ∧
      1 - ε ^ 2 / 32 < (1 - e ^ 2 * (1 - e ^ k)⁻¹) / (1 + e ^ k) ∧
      3 * e ^ k + (2 * e ^ 80) / (ε / 2) < ε := by
  have he₁ : e ≤ 1 := by linarith only [heε, hε₁]
  have he' : e < 1 / 8 := by linarith only [heε, hε₁]
  have hSq : e ^ 2 ≤ (ε / 128) ^ 2 := pow_le_pow_left₀ he.le heε _
  have hSq₂ : e ^ 2 ≤ 1 / 64 :=
    (pow_le_pow_left₀ he.le he'.le 2).trans (by norm_num)
  have hp (i : ℕ) (hi : 2 ≤ i) : e ^ i ≤ e ^ 2 := pow_le_pow_of_le_one he.le he₁ hi
  have hInv (i : ℕ) (hi : 2 ≤ i) : (1 - e ^ i)⁻¹ ≤ 1 + 2 * e ^ 2 := by
    have ht : 0 < 1 - e ^ i := by linarith only [hp i hi, hSq₂]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ ht).mpr
    have hBound := mul_nonneg (sq_nonneg e) (show 0 ≤ 1 - 2 * e ^ 2 by linarith only [hSq₂])
    have hh := mul_le_mul_of_nonneg_left (hp i hi) (show 0 ≤ 1 + 2 * e ^ 2 by positivity)
    nlinarith only [hBound, hh]
  have hProduct :
      (1 + e ^ 10) * (1 - e ^ 5)⁻¹ * (1 - e ^ k)⁻¹ * (1 + e ^ k) ≤ (1 + 2 * e ^ 2) ^ 4 := by
    have h₁ : 1 + e ^ 10 ≤ 1 + 2 * e ^ 2 := by linarith only [hp 10 (by decide), sq_nonneg e]
    have h₂ : 1 + e ^ k ≤ 1 + 2 * e ^ 2 := by linarith only [hp k hk, sq_nonneg e]
    have hInv₀ (i : ℕ) (hi : 2 ≤ i) : 0 ≤ (1 - e ^ i)⁻¹ :=
      inv_nonneg.mpr (by linarith only [hp i hi, hSq₂])
    rw [show (1 + 2 * e ^ 2) ^ 4 =
      (1 + 2 * e ^ 2) * (1 + 2 * e ^ 2) * (1 + 2 * e ^ 2) * (1 + 2 * e ^ 2) by ring]
    exact mul_le_mul (mul_le_mul (mul_le_mul h₁ (hInv 5 (by decide)) (hInv₀ 5 (by decide)) (by positivity))
      (hInv k hk) (hInv₀ k hk) (by positivity)) h₂ (by positivity) (by positivity)
  have hExpand : (1 + 2 * e ^ 2) ^ 4 ≤ 1 + 80 * e ^ 2 := by
    nlinarith only [hp 4 (by decide), hp 6 (by decide), hp 8 (by decide)]
  have hRatio : 1 - 4 * e ^ 2 ≤ (1 - e ^ 2 * (1 - e ^ k)⁻¹) / (1 + e ^ k) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hInv₂ : (1 - e ^ k)⁻¹ ≤ 2 := (hInv k hk).trans (by linarith only [hSq₂])
    have hTerm := mul_le_mul_of_nonneg_left hInv₂ (sq_nonneg e)
    nlinarith only [hTerm, hp k hk, mul_nonneg (sq_nonneg e) (pow_nonneg he.le k)]
  have hLoss : 3 * e ^ k + (2 * e ^ 80) / (ε / 2) < ε := by
    have hDiv : (2 * e ^ 80) / (ε / 2) ≤ ε / 4096 := by
      apply (div_le_iff₀ (half_pos hε)).mpr
      nlinarith only [(hp 80 (by decide)).trans hSq]
    have hPow₁ : e ^ k ≤ e :=
      (hp k hk).trans (by nlinarith only [mul_nonneg he.le (sub_nonneg.mpr he₁)])
    linarith only [hPow₁, heε, hDiv, hε]
  exact ⟨he', (hProduct.trans hExpand).trans (by nlinarith only [hSq, sq_nonneg ε]),
    lt_of_lt_of_le (by nlinarith only [hSq, sq_pos_of_pos hε]) hRatio, hLoss⟩

/-- A concrete accuracy choice for the two time scales. -/
theorem lemma51_selection_precision_of_le {ε e : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (he : 0 < e) (heε : e ≤ ε / 128) :
    e < 1 / 8 ∧
      (1 + e ^ 10) * (1 - e ^ 5)⁻¹ * (1 - e ^ 1000)⁻¹ * (1 + e ^ 1000) ≤ 1 + ε ^ 2 / 32 ∧
      1 - ε ^ 2 / 32 < (1 - e ^ 2 * (1 - e ^ 1000)⁻¹) / (1 + e ^ 1000) ∧
      3 * e ^ 1000 + (2 * e ^ 80) / (ε / 2) < ε :=
  lemma51_selection_precision_of_le_aux (k := 1000) (by decide) hε hε₁ he heε

end RenormalisationCLT.Pesin.Maldonado
