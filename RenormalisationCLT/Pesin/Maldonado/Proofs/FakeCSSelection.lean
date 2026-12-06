import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSComponents
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52B1

/-! Selection of the good pairs of boxes and their components in (4.3)–(4.9). -/

open Set Filter Topology Metric MeasureTheory
open scoped BigOperators ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

/-- The source mixing hypothesis in `FakeCSScales` implies the ratio needed
by the mixing estimate for the actual pair of box families. -/
theorem FakeCSScales.smallO_goodBoxes_mixing {β₀ γ δ : ℝ} {d : ℕ}
    {l r ξ lb rb ξb : ℕ → ℝ} (h : FakeCSScales β₀ γ δ d l r ξ lb rb ξb) :
    SmallO (fun n => Real.exp (-(β₀ * n)))
      (fun n => ξ n ^ (2 * d) * ξb n ^ (2 * d) * l n * lb n) := by
  obtain ⟨hs, hb, hMix, _, _, hBridge, _⟩ := h
  have hLe {u v : ℕ → ℝ} (huv : SmallO u v) (hv : ∀ n, 0 < v n) :
      ∀ᶠ n in atTop, u n ≤ v n := by
    unfold SmallO at huv
    filter_upwards [huv.eventually_lt_const zero_lt_one] with n hn
    simpa only [one_mul] using ((div_lt_iff₀ (hv n)).mp hn).le
  unfold SmallO at hMix ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMix
    (Eventually.of_forall fun n => div_nonneg (Real.exp_nonneg _) (by
      have hl := (hs.1 n).1.le
      have hξ := (hs.1 n).2.2.le
      have hlb := (hb.1 n).1.le
      have hξb := (hb.1 n).2.2.le
      positivity)) ?_
  filter_upwards [hLe hs.2.2.2.1 (fun n => (hs.1 n).2.1),
    hLe hs.2.2.2.2 (fun n => (hs.1 n).2.2),
    hLe hb.2.2.1 (fun n => (hb.1 n).1), hLe hb.2.2.2.1 (fun n => (hb.1 n).2.1),
    hLe hb.2.2.2.2 (fun n => (hb.1 n).2.2),
    hLe hBridge (fun n => Real.rpow_pos_of_pos (hb.1 n).2.2 _)] with n hlr hrξ hξblb hlbrb hrbξb hBridge'
  have hξlb : ξ n ≤ lb n := by
    have hExp : 1 ≤ Real.exp (2 * Real.sqrt δ * n) := Real.one_le_exp_iff.mpr (by positivity)
    exact ((le_mul_of_one_le_left (hs.1 n).2.2.le hExp).trans hBridge').trans hξblb
  have hDom : r n ^ (4 * d) * l n ^ 2 ≤ ξ n ^ (2 * d) * ξb n ^ (2 * d) * l n * lb n := by
    have hP : r n ^ (2 * d) ≤ ξ n ^ (2 * d) := pow_le_pow_left₀ (hs.1 n).2.1.le hrξ _
    have hPb : r n ^ (2 * d) ≤ ξb n ^ (2 * d) :=
      pow_le_pow_left₀ (hs.1 n).2.1.le (hrξ.trans (hξlb.trans (hlbrb.trans hrbξb))) _
    have hLb : l n ≤ lb n := hlr.trans (hrξ.trans hξlb)
    rw [show 4 * d = 2 * d + 2 * d by omega, pow_add, pow_two]
    have hPr := mul_le_mul hP hPb (pow_nonneg (hs.1 n).2.1.le _) (pow_nonneg (hs.1 n).2.2.le _)
    calc
      _ = (r n ^ (2 * d) * r n ^ (2 * d) * l n) * l n := by ac_rfl
      _ ≤ (ξ n ^ (2 * d) * ξb n ^ (2 * d) * l n) * lb n :=
        mul_le_mul (mul_le_mul_of_nonneg_right hPr (hs.1 n).1.le) hLb (hs.1 n).1.le
          (by
            have hξ := (hs.1 n).2.2.le
            have hξb := (hb.1 n).2.2.le
            have hl := (hs.1 n).1.le
            positivity)
  exact div_le_div_of_nonneg_left (Real.exp_nonneg _)
    (mul_pos (pow_pos (hs.1 n).2.1 _) (pow_pos (hs.1 n).1 _)) hDom

/-- A mixing lower bound lets a relative loss test retain most of the
terminal mass, in addition to controlling the loss for every retained pair. -/
private theorem select_targets_of_mixing_sum_loss {ι : Type*} (s : Finset ι)
    (ref inter loss : ι → ℝ) {a q t b : ℝ} (ha : 0 < a) (hq : 0 < q) (ht : 0 < t)
    (hMix : ∀ i ∈ s, q * ref i ≤ a * inter i)
    (hNonneg : ∀ i ∈ s, 0 ≤ loss i) (hSum : ∑ i ∈ s, loss i ≤ b * q) :
    ∃ s' ⊆ s, (∀ i ∈ s', loss i ≤ t * inter i) ∧
      (∑ i ∈ s, ref i) - a * b / t ≤ ∑ i ∈ s', ref i := by
  let L (i : ι) := a * loss i / q
  have hLsum : ∑ i ∈ s, L i ≤ a * b := by
    simp only [L, ← Finset.sum_div, ← Finset.mul_sum]
    apply (div_le_iff₀ hq).mpr
    exact (mul_le_mul_of_nonneg_left hSum ha.le).trans_eq (by ring)
  obtain ⟨s', hs', hkeep, hmass⟩ := sum_filter_mass_of_relative_loss s ref L
    (fun i hi => div_nonneg (mul_nonneg ha.le (hNonneg i hi)) hq.le) ht
  refine ⟨s', hs', ?_, ?_⟩
  · intro i hi
    apply le_of_mul_le_mul_left _ ha
    calc
      a * loss i ≤ (t * ref i) * q := (div_le_iff₀ hq).mp (hkeep i hi)
      _ = t * (q * ref i) := by ring
      _ ≤ t * (a * inter i) := mul_le_mul_of_nonneg_left (hMix i (hs' hi)) ht.le
      _ = _ := by ring
  · exact (sub_le_sub_left (div_le_div_of_nonneg_right hLsum ht.le) _).trans hmass

namespace BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T μ lam δ du ds} {τ η D γ l r ξ lb rb ξb : ℝ}
  {B Bb : BoxFamily M du ds}

/-- The source box shrunk only in the unstable coordinate, as in (4.5). -/
def horizontalCoreBox (B : BoxFamily M du ds) (C : LyapunovCharts T μ lam δ du ds)
    (ξ r σ : ℝ) (j : Fin B.N) : Set M :=
  C.chart (B.z j) '' B.hat ((1 - σ) * ξ) r j

theorem isOpen_horizontalCoreBox (hB : IsGoodBoxFamily C τ η D γ l r ξ B)
    (hξ : 0 ≤ ξ) {σ : ℝ} (hσ : 0 ≤ σ) (j : Fin B.N) :
    IsOpen (B.horizontalCoreBox C ξ r σ j) := by
  apply (C.chart (B.z j)).isOpen_image_of_subset_source
  · exact (isOpen_chartCube _ _).prod (isOpen_chartCube _ _)
  · have h : B.hat ((1 - σ) * ξ) r j ⊆ B.hat ξ r j :=
      prod_mono_left (chartCube_mono _ (mul_le_of_le_one_left hξ (by linarith)))
    exact h.trans ((hB.hat_subset j).trans (C.ball_subset_source _ (hB.center_mem j).1))

/-- A source reference lies on a selected plaque, avoids the unusable points,
and has both the horizontal margin and the P4 margin to all source walls. -/
def componentReferenceSet (B : BoxFamily M du ds) (C : LyapunovCharts T μ lam δ du ds)
    (τ ξ r l σ : ℝ) (H : Set M) (j : Fin B.N) : Set M :=
  B.plaqueUnion C ξ r l τ j ∩ Hᶜ ∩ B.horizontalCoreBox C ξ r σ j ∩ B.coreBox C ξ r l j

theorem plaqueUnion_subset_box (j : Fin B.N) : B.plaqueUnion C ξ r l τ j ⊆ B.box C ξ r j :=
  iUnion₂_subset fun _ _ => iUnion_subset fun _ => inter_subset_right

variable [BorelSpace M] [IsProbabilityMeasure μ]

/-- Add the exceptional masses from (4.7) and the extra margin from (P4).
The horizontal strip estimate is supplied by (P8) for ordinary verticals. -/
theorem measureReal_box_sdiff_componentReferenceSet_le
    (hB : IsGoodBoxFamily C τ η D γ l r ξ B) (hη : 0 ≤ η) (j : Fin B.N)
    {σ t v : ℝ} (hv : 0 ≤ v) {H : Set M}
    (hH : μ.real (B.box C ξ r j ∩ H) ≤ t * μ.real (B.box C ξ r j))
    (hStripe : μ.real (B.plaqueUnion C ξ r l τ j \ B.horizontalCoreBox C ξ r σ j) ≤
      v * μ.real (B.plaqueUnion C ξ r l τ j)) :
    μ.real (B.box C ξ r j \ B.componentReferenceSet C τ ξ r l σ H j) ≤
      (η + t + v + η) * μ.real (B.box C ξ r j) := by
  let A := B.box C ξ r j
  let P := B.plaqueUnion C ξ r l τ j
  let U := B.horizontalCoreBox C ξ r σ j
  let V := B.coreBox C ξ r l j
  have hP : μ.real (A \ P) ≤ η * μ.real A := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A)) (hB.plaques_cover j)
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη, sdiff_eq] using h
  have hV : μ.real (A \ V) ≤ η * μ.real A := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ A))
      (measure_box_sdiff_coreBox_le hB j)
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hη] using h
  have hSub : A \ B.componentReferenceSet C τ ξ r l σ H j ⊆ (A \ P) ∪ (A ∩ H) ∪ (P \ U) ∪ (A \ V) := by
    intro x hx
    by_cases hp : x ∈ P
    · by_cases hh : x ∈ H
      · exact Or.inl (Or.inl (Or.inr ⟨hx.1, hh⟩))
      · by_cases hu : x ∈ U
        · exact Or.inr ⟨hx.1, fun hv => hx.2 ⟨⟨⟨hp, hh⟩, hu⟩, hv⟩⟩
        · exact Or.inl (Or.inr ⟨hp, hu⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨hx.1, hp⟩))
  calc
    _ ≤ μ.real ((A \ P) ∪ (A ∩ H) ∪ (P \ U) ∪ (A \ V)) := measureReal_mono hSub
    _ ≤ μ.real (A \ P) + μ.real (A ∩ H) + μ.real (P \ U) + μ.real (A \ V) :=
      (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)
    _ ≤ η * μ.real A + t * μ.real A + v * μ.real A + η * μ.real A :=
      add_le_add (add_le_add (add_le_add hP hH) (hStripe.trans (mul_le_mul_of_nonneg_left
        (measureReal_mono (plaqueUnion_subset_box j)) hv))) hV
    _ = _ := by ring

/-- Select the terminal boxes for one fixed initial box using its mixing
estimate and the small measure of the complement of the reference set. -/
theorem exists_fakeCS_selected_targets_of_small_loss
    (hB : IsGoodBoxFamily C τ η D γ l r ξ B) (hBb : IsGoodBoxFamily C τ η D γ lb rb ξb Bb)
    (hD : 0 < D) (hξ : 0 < ξ) (n : ℕ) (j : Fin B.N) {K : Set M} (hK : MeasurableSet K)
    {a b t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hLoss : μ.real (B.box C ξ r j \ K) ≤ b * μ.real (B.box C ξ r j))
    (hMix : ∀ i, ApproxMul a
      (μ (B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i))
      (μ (B.box C ξ r j) * μ (Bb.box C ξb rb i))) :
    ∃ Ij : Finset (Fin Bb.N),
      1 - η - a * b / t < μ.real (⋃ i ∈ Ij, Bb.box C ξb rb i) ∧
      ∀ i ∈ Ij,
        μ.real ((B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i) \ K) ≤
          t * μ.real (B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i) := by
  let A := B.box C ξ r j
  let V := Bb.box C ξb rb
  let Inter (i : Fin Bb.N) := A ∩ (⇑T)^[n] ⁻¹' V i
  let Loss (i : Fin Bb.N) := Inter i \ K
  have hA : 0 < μ.real A := ENNReal.toReal_pos
    ((ENNReal.ofReal_pos.mpr (mul_pos hD (pow_pos hξ _))).trans_le (hB.mass j)).ne'
    (measure_ne_top μ A)
  have hInter (i : Fin Bb.N) : MeasurableSet (Inter i) :=
    (hB.measurableSet_box j).inter ((T.continuous.iterate n).measurable (hBb.measurableSet_box i))
  have hLossD : ((Finset.univ : Finset (Fin Bb.N)) : Set (Fin Bb.N)).PairwiseDisjoint Loss := by
    intro i _ j _ hij
    exact ((hBb.disjoint hij).preimage ((⇑T)^[n])).mono
      (sdiff_subset.trans inter_subset_right) (sdiff_subset.trans inter_subset_right)
  have hSum : ∑ i, μ.real (Loss i) ≤ b * μ.real A := by
    rw [← measureReal_biUnion_finset hLossD (fun i _ => (hInter i).diff hK)]
    have hSub : (⋃ i ∈ (Finset.univ : Finset (Fin Bb.N)), Loss i) ⊆ A \ K :=
      iUnion₂_subset (fun i _ => fun x hx => ⟨hx.1.1, hx.2⟩)
    exact (measureReal_mono hSub).trans hLoss
  have hMixR (i : Fin Bb.N) : μ.real A * μ.real (V i) ≤ a * μ.real (Inter i) := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ (Inter i))) (hMix i).2
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] using h
  obtain ⟨Ij, _, hkeep, hmass⟩ := select_targets_of_mixing_sum_loss Finset.univ
    (fun i => μ.real (V i)) (fun i => μ.real (Inter i)) (fun i => μ.real (Loss i))
    ha hA ht (fun i _ => hMixR i) (fun _ _ => ENNReal.toReal_nonneg) hSum
  have hTarget : 1 - η < ∑ i, μ.real (V i) := by
    have hd : ((Finset.univ : Finset (Fin Bb.N)) : Set (Fin Bb.N)).PairwiseDisjoint V :=
      fun _ _ _ _ hij => hBb.disjoint hij
    have hm (i : Fin Bb.N) : MeasurableSet (V i) := hBb.measurableSet_box i
    have hCov : ENNReal.ofReal (1 - η) < μ (⋃ i ∈ (Finset.univ : Finset (Fin Bb.N)), V i) := by
      rw [measure_biUnion_finset hd (fun i _ => hm i)]
      exact hBb.cover
    have hc := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).2 hCov
    change (ENNReal.ofReal (1 - η)).toReal < μ.real _ at hc
    rw [ENNReal.toReal_ofReal', measureReal_biUnion_finset hd (fun i _ => hm i)] at hc
    exact (le_max_left _ _).trans_lt hc
  rw [← measureReal_biUnion_finset (s := Ij) (f := V) (fun _ _ _ _ hij => hBb.disjoint hij)
    (fun i _ => hBb.measurableSet_box i)] at hmass
  exact ⟨Ij, (sub_lt_sub_right hTarget _).trans_le hmass, hkeep⟩

/-- Assemble the retained target indices and the measurable union of good
components in one selected source box. The same sets give the per-box-pair
loss estimate used by Lemma 5.1. -/
theorem exists_fakeCS_selected_goodComponents [LocallyConnectedSpace M]
    (hB : IsGoodBoxFamily C τ η D γ l r ξ B) (hBb : IsGoodBoxFamily C τ η D γ lb rb ξb Bb)
    (hD : 0 < D) (hξ : 0 < ξ) (n : ℕ) (j : Fin B.N) {K : Set M} (hK : MeasurableSet K)
    (hKP : K ⊆ B.plaqueUnion C ξ r l τ j) {a b t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hLoss : μ.real (B.box C ξ r j \ K) ≤ b * μ.real (B.box C ξ r j))
    (hMix : ∀ i, ApproxMul a
      (μ (B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i))
      (μ (B.box C ξ r j) * μ (Bb.box C ξb rb i))) :
    ∃ (Ij : Finset (Fin Bb.N)) (Good : Set M),
      let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
      1 - η - a * b / t < μ.real (⋃ i ∈ Ij, Bb.box C ξb rb i) ∧
      IsOpen Good ∧ Good ⊆ U ∧
      (∀ x ∈ Good, connectedComponentIn U x ⊆ Good ∧ (connectedComponentIn U x ∩ K).Nonempty) ∧
      ((1 - η - a * b / t) / a - b) * μ.real (B.box C ξ r j) ≤ μ.real Good ∧
      ∀ i ∈ Ij, let A := B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i
        μ.real (A \ (Good ∩ B.plaqueUnion C ξ r l τ j)) ≤ t * μ.real A := by
  obtain ⟨Ij, hCoverage, hPair⟩ :=
    exists_fakeCS_selected_targets_of_small_loss hB hBb hD hξ n j hK ha ht hLoss hMix
  let V := Bb.box C ξb rb
  let A := B.box C ξ r j
  let Inter (i : Fin Bb.N) := A ∩ (⇑T)^[n] ⁻¹' V i
  let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
  let Good := ⋃ w ∈ U ∩ K, connectedComponentIn U w
  have hU : IsOpen U := (isOpen_box_of_goodFamily hB j).inter
    ((isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_box_of_goodFamily hBb i).preimage
      (T.continuous.iterate n))
  have hUA : U ⊆ A := inter_subset_left
  have hUG : U ∩ K ⊆ Good := fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_connectedComponentIn hx.1⟩
  have hGU : Good ⊆ U := iUnion₂_subset fun _ _ => connectedComponentIn_subset _ _
  have hSat (x : M) (hx : x ∈ Good) :
      connectedComponentIn U x ⊆ Good ∧ (connectedComponentIn U x ∩ K).Nonempty := by
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hx
    rw [← connectedComponentIn_eq hxw]
    exact ⟨subset_iUnion₂_of_subset w hw Subset.rfl, ⟨w, mem_connectedComponentIn hw.1, hw.2⟩⟩
  have hUeq : U = ⋃ i ∈ Ij, Inter i := by
    ext x
    constructor
    · rintro ⟨hxA, hx⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨i, hi, hxA, hxi⟩
    · intro hx
      obtain ⟨i, hi, hxA, hxi⟩ := mem_iUnion₂.mp hx
      exact ⟨hxA, mem_iUnion₂.mpr ⟨i, hi, hxi⟩⟩
  have hInterD : (Ij : Set (Fin Bb.N)).PairwiseDisjoint Inter := by
    intro i _ k _ hik
    exact ((hBb.disjoint hik).preimage ((⇑T)^[n])).mono inter_subset_right inter_subset_right
  have hVd : (Ij : Set (Fin Bb.N)).PairwiseDisjoint V := fun _ _ _ _ hij => hBb.disjoint hij
  have hSum : μ.real A * μ.real (⋃ i ∈ Ij, V i) ≤ a * μ.real U := by
    rw [hUeq, measureReal_biUnion_finset hInterD (fun i _ => (hB.measurableSet_box j).inter
      ((T.continuous.iterate n).measurable (hBb.measurableSet_box i))),
      measureReal_biUnion_finset hVd (fun i _ => hBb.measurableSet_box i), Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ (Inter i)))
      (hMix i).2
    simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] using h
  have hFull : ((1 - η - a * b / t) / a) * μ.real A ≤ μ.real U := by
    apply le_of_mul_le_mul_left _ ha
    calc
      _ = μ.real A * (1 - η - a * b / t) := by field_simp [ha.ne']
      _ ≤ μ.real A * μ.real (⋃ i ∈ Ij, V i) := mul_le_mul_of_nonneg_left hCoverage.le ENNReal.toReal_nonneg
      _ ≤ _ := hSum
  have hBad : μ.real (U \ K) ≤ b * μ.real A :=
    (measureReal_mono (sdiff_subset_sdiff_left hUA)).trans hLoss
  have hGood : ((1 - η - a * b / t) / a - b) * μ.real A ≤ μ.real Good := by
    have hMass := measureReal_inter_add_sdiff (μ := μ) (s := U) hK
    have hKeep := measureReal_mono (μ := μ) hUG (measure_ne_top μ Good)
    rw [sub_mul]
    linarith
  refine ⟨Ij, Good, hCoverage, isOpen_of_connectedComponentIn_saturated hU hGU (fun x hx => (hSat x hx).1),
    hGU, hSat, hGood, ?_⟩
  intro i hi
  refine (measureReal_mono ?_).trans (hPair i hi)
  intro x hx
  refine ⟨hx.1, fun hxK => hx.2 ⟨hUG ⟨?_, hxK⟩, hKP hxK⟩⟩
  rw [hUeq]
  exact mem_iUnion₂.mpr ⟨i, hi, hx.1⟩

set_option maxRecDepth 4096 in
/-- Implement the mass and component selection in (4.3)–(4.9) for both box
families. The strip estimate is the remaining geometric input to this step. -/
theorem exists_fakeCS_referenceComponents [LocallyConnectedSpace M]
    {e σ : ℝ} (he : 0 < e) (he' : e < 1 / 8) (hσ : 0 ≤ σ)
    (hB : IsGoodBoxFamily C τ (e ^ 1000) D γ l r ξ B)
    (hBb : IsGoodBoxFamily C τ (e ^ 1000) D γ lb rb ξb Bb)
    (hD : 0 < D) (hξ : 0 < ξ) (hT : MeasurePreserving T μ μ) (n : ℕ)
    (hPlaqueMeas : ∀ j, MeasurableSet (B.plaqueUnion C ξ r l τ j))
    (hStripe : ∀ j, μ.real (B.plaqueUnion C ξ r l τ j \ B.horizontalCoreBox C ξ r σ j) ≤
      e ^ 10 * μ.real (B.plaqueUnion C ξ r l τ j))
    (hMix : ∀ j i, ApproxMul (1 + e ^ 10)
      (μ (B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i))
      (μ (B.box C ξ r j) * μ (Bb.box C ξb rb i))) :
    ∃ J : Finset (Fin B.N), 1 - e ^ 80 < μ.real (⋃ j ∈ J, B.box C ξ r j) ∧
      ∀ j ∈ J, ∃ (Ij : Finset (Fin Bb.N)) (Good : Set M),
        let U := B.pullbackSet C Bb ξ r ξb rb n j Ij
        let K := B.componentReferenceSet C τ ξ r l σ (Bb.badReferenceSet C τ ξb rb lb n) j
        1 - e ^ 3 < μ.real (⋃ i ∈ Ij, Bb.box C ξb rb i) ∧
        IsOpen Good ∧ Good ⊆ U ∧
        (∀ x ∈ Good, connectedComponentIn U x ⊆ Good ∧ (connectedComponentIn U x ∩ K).Nonempty) ∧
        (1 - e ^ 2) * μ.real (B.box C ξ r j) ≤ μ.real Good ∧
        ∀ i ∈ Ij, let A := B.box C ξ r j ∩ (⇑T)^[n] ⁻¹' Bb.box C ξb rb i
          μ.real (A \ (Good ∩ B.plaqueUnion C ξ r l τ j)) ≤ e ^ 5 * μ.real A := by
  generalize hη : e ^ (1000 : ℕ) = η at hB hBb
  let H := Bb.badReferenceSet C τ ξb rb lb n
  let a := 1 + e ^ 10
  have hea : e ≤ 1 := by linarith
  have hPow (k k' : ℕ) (hk : k ≤ k') : e ^ k' ≤ e ^ k := pow_le_pow_of_le_one he.le hea hk
  have hη₀ : 0 ≤ η := hη ▸ pow_nonneg he.le 1000
  have hηle (k : ℕ) (hk : k ≤ 1000) : η ≤ e ^ k := hη ▸ hPow k 1000 hk
  have hH : MeasurableSet H := measurableSet_badReferenceSet hBb n
  have hHsmall : μ.real H ≤ 6 * η := measureReal_badReferenceSet_le hBb hη₀ hT n
  have hSourceBudget : η + μ.real H / e ^ 10 < e ^ 80 := by
    rw [← hη] at hHsmall ⊢
    have hDiv : 6 * e ^ 1000 / e ^ 10 = 6 * e ^ 990 := by
      rw [show (1000 : ℕ) = 990 + 10 by decide, pow_add, ← mul_assoc,
        mul_div_cancel_right₀ _ (pow_ne_zero _ he.ne')]
    calc
      _ ≤ e ^ 1000 + 6 * e ^ 1000 / e ^ 10 :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hHsmall (by positivity))
      _ = e ^ 1000 + 6 * e ^ 990 := by rw [hDiv]
      _ ≤ e ^ 81 + 6 * e ^ 81 := add_le_add (hPow 81 1000 (by decide))
        (mul_le_mul_of_nonneg_left (hPow 81 990 (by decide)) (by norm_num))
      _ = 7 * e ^ 81 := by rw [← one_add_mul]; norm_num
      _ = (7 * e) * e ^ 80 := by rw [pow_succ e 80, mul_comm (e ^ 80) e, ← mul_assoc]
      _ < 1 * e ^ 80 := mul_lt_mul_of_pos_right (by linarith) (pow_pos he _)
      _ = _ := one_mul _
  have hLossBudget : η + e ^ 10 + e ^ 10 + η ≤ e ^ 9 := by
    calc
      _ ≤ 4 * e ^ 10 := by linarith only [hηle 10 (by decide)]
      _ = (4 * e) * e ^ 9 := by rw [pow_succ]; ring
      _ ≤ 1 * e ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := one_mul _
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₂ : a ≤ 2 := by dsimp [a]; linarith [pow_le_one₀ he.le hea (n := 10)]
  have hTargetBudget : η + a * e ^ 9 / e ^ 5 < e ^ 3 := by
    have hDiv : e ^ 9 / e ^ 5 = e ^ 4 := by
      rw [show (9 : ℕ) = 4 + 5 by decide, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero _ he.ne')]
    rw [mul_div_assoc, hDiv]
    calc
      _ ≤ 3 * e ^ 4 := by
        linarith only [hηle 4 (by decide), mul_le_mul_of_nonneg_right ha₂ (pow_nonneg he.le 4)]
      _ = (3 * e) * e ^ 3 := by rw [pow_succ]; ring
      _ < 1 * e ^ 3 := mul_lt_mul_of_pos_right (by linarith) (pow_pos he _)
      _ = _ := one_mul _
  have hGoodBudget : 1 - e ^ 2 ≤ (1 - η - a * e ^ 9 / e ^ 5) / a - e ^ 9 := by
    have hOne : 1 - 2 * e ^ 3 ≤ (1 - e ^ 3) / a := by
      apply (le_div_iff₀ ha).mpr
      dsimp [a]
      nlinarith [hPow 3 10 (by decide), mul_nonneg (pow_nonneg he.le 3) (pow_nonneg he.le 10)]
    have hTwo : (1 - e ^ 3) / a ≤ (1 - η - a * e ^ 9 / e ^ 5) / a :=
      div_le_div_of_nonneg_right (by linarith only [hTargetBudget]) ha.le
    have hThree : 3 * e ^ 3 ≤ e ^ 2 := by
      calc
        _ = (3 * e) * e ^ 2 := by rw [pow_succ]; ring
        _ ≤ 1 * e ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := one_mul _
    linarith [hOne.trans hTwo, hPow 3 9 (by decide)]
  obtain ⟨J, hJ, hEx⟩ := exists_subfamily_of_small_exceptional_mass hB hH (pow_pos he 10)
  refine ⟨J, by linarith only [hSourceBudget, hJ], ?_⟩
  intro j hj
  let K := B.componentReferenceSet C τ ξ r l σ H j
  have hK : MeasurableSet K := (((hPlaqueMeas j).inter hH.compl).inter
    ((isOpen_horizontalCoreBox hB hξ.le hσ j).measurableSet)).inter (measurableSet_coreBox hB j)
  have hLoss : μ.real (B.box C ξ r j \ K) ≤ e ^ 9 * μ.real (B.box C ξ r j) :=
    (measureReal_box_sdiff_componentReferenceSet_le hB hη₀ j (by positivity)
      (hEx j hj) (hStripe j)).trans (mul_le_mul_of_nonneg_right hLossBudget ENNReal.toReal_nonneg)
  obtain ⟨Ij, Good, hCov, hOpen, hGU, hRef, hMass, hPairs⟩ :=
    exists_fakeCS_selected_goodComponents hB hBb hD hξ n j hK (fun _ hx => hx.1.1.1)
      ha (pow_pos he 5) hLoss (hMix j)
  refine ⟨Ij, Good, by linarith only [hCov, hTargetBudget], hOpen, hGU, hRef, ?_, hPairs⟩
  exact (mul_le_mul_of_nonneg_right hGoodBudget ENNReal.toReal_nonneg).trans hMass

end BoxFamily
end RenormalisationCLT.Pesin.Maldonado
