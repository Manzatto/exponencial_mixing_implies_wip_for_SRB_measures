import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Connected.LocallyConnected
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Mass

/-! The comparison of the saturated cell masses in one good box.
The Jacobian and (P8) estimates are inputs, and the reference masses are
always the masses of full saturated cells. -/

open Set MeasureTheory TopologicalSpace
open scoped ENNReal BigOperators

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

/-- A union of whole components of an open subset of a locally connected space is open. -/
theorem isOpen_of_connectedComponentIn_saturated {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] {U G : Set X}
    (hU : IsOpen U) (hGU : G ⊆ U) (hSat : ∀ x ∈ G, connectedComponentIn U x ⊆ G) :
    IsOpen G := by
  have hEq : (⋃ x ∈ G, connectedComponentIn U x) = G := by
    apply Subset.antisymm
    · exact iUnion₂_subset hSat
    · exact fun x hx => mem_iUnion₂.mpr ⟨x, hx, mem_connectedComponentIn (hGU hx)⟩
  rw [← hEq]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => hU.connectedComponentIn

/-- Good crossings can be summed over their distinct connected components.
The good centres need not themselves form a countable set. -/
theorem countable_good_components {X : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X] [SeparableSpace X]
    {U G : Set X} (hU : IsOpen U) (hGU : G ⊆ U) :
    (connectedComponentIn U '' G).Countable := by
  have hDisjoint : (connectedComponentIn U '' G).PairwiseDisjoint id := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hxy
    refine Set.disjoint_left.mpr fun _ hz hz' => ?_
    exact hxy ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
  apply hDisjoint.countable_of_isOpen
  · rintro _ ⟨x, _, rfl⟩
    exact hU.connectedComponentIn
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, mem_connectedComponentIn (hGU hx)⟩

/-- Discard coarse boxes with large relative loss. A single conditional-mass
bound for all excised components suffices for this step, so the estimate does
not require a lower bound on the mass of each individual target box. -/
theorem lemma52_select_coarse_boxes_of_aggregate_loss
    {X ι : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (s : Finset ι)
    (B Full Bad : ι → Set X) (Loss : Set X) {a t η α : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hB : ∀ i ∈ s, MeasurableSet (B i)) (hBd : (s : Set ι).PairwiseDisjoint B)
    (hFullD : (s : Set ι).PairwiseDisjoint Full)
    (hBad : ∀ i ∈ s, MeasurableSet (Bad i)) (hBadFull : ∀ i ∈ s, Bad i ⊆ Full i)
    (hBadLoss : ∀ i ∈ s, Bad i ⊆ Loss) (hLoss : ν.real Loss ≤ α)
    (hCover : 1 - η < μ.real (⋃ i ∈ s, B i))
    (hE1 : ∀ i ∈ s, μ.real (B i) ≤ a * ν.real (Full i) ∧
      ν.real (Full i) ≤ a * μ.real (B i)) :
    ∃ s' ⊆ s, 1 - η - α / t < μ.real (⋃ i ∈ s', B i) ∧
      ∀ i ∈ s', (a⁻¹ - t) * μ.real (B i) ≤ ν.real (Full i \ Bad i) ∧
        ν.real (Full i \ Bad i) ≤ a * μ.real (B i) := by
  have hBadD : (s : Set ι).PairwiseDisjoint Bad := by
    intro i hi j hj hij
    exact (hFullD hi hj hij).mono (hBadFull i hi) (hBadFull j hj)
  have hSum : ∑ i ∈ s, ν.real (Bad i) ≤ α := by
    rw [← measureReal_biUnion_finset hBadD hBad]
    exact (measureReal_mono (iUnion₂_subset hBadLoss)).trans hLoss
  obtain ⟨s', hSub, hKeep, hMass⟩ := sum_filter_mass_of_relative_loss s
    (fun i => μ.real (B i)) (fun i => ν.real (Bad i)) (fun _ _ => ENNReal.toReal_nonneg) ht
  have hBd' : (s' : Set ι).PairwiseDisjoint B := by
    intro i hi j hj hij
    exact hBd (hSub hi) (hSub hj) hij
  rw [← measureReal_biUnion_finset hBd hB,
    ← measureReal_biUnion_finset hBd' (fun i hi => hB i (hSub hi))] at hMass
  refine ⟨s', hSub, by linarith [div_le_div_of_nonneg_right hSum ht.le], ?_⟩
  intro i hi
  have his := hSub hi
  have hLower : μ.real (B i) / a ≤ ν.real (Full i) :=
    (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using (hE1 i his).1)
  rw [measureReal_sdiff (hBadFull i his) (hBad i his)]
  constructor
  · rw [sub_mul, inv_mul_eq_div]
    linarith [hKeep i hi]
  · exact (sub_le_self _ ENNReal.toReal_nonneg).trans (hE1 i his).2

/-- A density with bounded oscillation on a crossing transfers a comparison of
reference volumes to a comparison for the conditional measure. -/
theorem lemma52_compare_weighted_crossing {X : Type*} [MeasurableSpace X]
    (m : Measure X) (ρ : X → ℝ≥0∞) {Q A B : Set X} (hQ : Q.Nonempty)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAQ : A ⊆ Q) (hBQ : B ⊆ Q)
    {a b : ℝ} (ha : 0 ≤ a)
    (hρ : ∀ x ∈ Q, ∀ y ∈ Q, ρ x ≤ ENNReal.ofReal a * ρ y)
    (hVol : m A ≤ ENNReal.ofReal b * m B) :
    (∫⁻ x in A, ρ x ∂m) ≤ ENNReal.ofReal (a ^ 2 * b) * ∫⁻ x in B, ρ x ∂m := by
  obtain ⟨z, hz⟩ := hQ
  have hUpper : (∫⁻ x in A, ρ x ∂m) ≤ ENNReal.ofReal a * ρ z * m A := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hA (fun x hx => hρ x (hAQ hx) z hz)
  have hLower : ρ z * m B ≤ ENNReal.ofReal a * ∫⁻ x in B, ρ x ∂m := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_const]
    exact setLIntegral_mono' hB (fun x hx => hρ z hz x (hBQ hx))
  calc
    _ ≤ ENNReal.ofReal a * ρ z * m A := hUpper
    _ ≤ ENNReal.ofReal a * ρ z * (ENNReal.ofReal b * m B) := mul_le_mul_of_nonneg_left hVol bot_le
    _ = ENNReal.ofReal a * ENNReal.ofReal b * (ρ z * m B) := by ac_rfl
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal b *
        (ENNReal.ofReal a * ∫⁻ x in B, ρ x ∂m) := mul_le_mul_of_nonneg_left hLower bot_le
    _ = _ := by
      rw [pow_two, ENNReal.ofReal_mul (mul_nonneg ha ha), ENNReal.ofReal_mul ha]
      ac_rfl

/-- Compare the trimmed conditional and reference masses in a single
coarse box. The countable disjoint components are summed before using
normalization by the total masses, as in (5.31)–(5.32). -/
theorem lemma52_compare_cells_of_component_masses
    {X ι 𝓛 : Type*} [MeasurableSpace X] [Countable 𝓛]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : Finset ι) (Ref : ι → Set X) (Comp : ι → 𝓛 → Set X)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hRef : ∀ i ∈ s, MeasurableSet (Ref i)) (hRefD : (s : Set ι).PairwiseDisjoint Ref)
    (hComp : ∀ i ∈ s, ∀ l, MeasurableSet (Comp i l))
    (hCompD : ∀ i ∈ s, Pairwise (Function.onFun Disjoint (Comp i)))
    (hTrimD : (s : Set ι).PairwiseDisjoint (fun i => ⋃ l, Comp i l))
    (hRefCompare : ∀ i ∈ s, ∀ j ∈ s, μ (Ref i) ≤ ENNReal.ofReal a * μ (Ref j))
    (hCompCompare : ∀ i ∈ s, ∀ j ∈ s, ∀ l,
      ν (Comp i l) ≤ ENNReal.ofReal b * ν (Comp j l))
    (hTotalRef : μ (⋃ i ∈ s, Ref i) ≤ ENNReal.ofReal c * ν (⋃ i ∈ s, ⋃ l, Comp i l))
    (hTotalTrim : ν (⋃ i ∈ s, ⋃ l, Comp i l) ≤ ENNReal.ofReal c * μ (⋃ i ∈ s, Ref i)) :
    ∀ i ∈ s, μ (Ref i) ≤ ENNReal.ofReal (a * c * b) * ν (⋃ l, Comp i l) ∧
      ν (⋃ l, Comp i l) ≤ ENNReal.ofReal (a * c * b) * μ (Ref i) := by
  let Trim (i : ι) := ⋃ l, Comp i l
  have hTrim (i : ι) (hi : i ∈ s) : MeasurableSet (Trim i) :=
    MeasurableSet.iUnion (hComp i hi)
  have hTrimCompare (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      ν (Trim i) ≤ ENNReal.ofReal b * ν (Trim j) := by
    change ν (⋃ l, Comp i l) ≤ ENNReal.ofReal b * ν (⋃ l, Comp j l)
    rw [measure_iUnion (hCompD i hi) (hComp i hi), measure_iUnion (hCompD j hj) (hComp j hj),
      ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum (hCompCompare i hi j hj)
  have hRealCompare {κ ν' : Measure X} [IsFiniteMeasure ν'] {U V : Set X} {t : ℝ}
      (ht : 0 ≤ t) (hUV : κ U ≤ ENNReal.ofReal t * ν' V) :
      κ.real U ≤ t * ν'.real V := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν' V)) hUV
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] using h
  have h1 := hRealCompare hc hTotalRef
  have h2 := hRealCompare hc hTotalTrim
  rw [measureReal_biUnion_finset hRefD hRef, measureReal_biUnion_finset hTrimD hTrim] at h1 h2
  intro i hi
  obtain ⟨hl, hu⟩ := mass_compare_of_sums s (fun j => μ.real (Ref j)) (fun j => ν.real (Trim j))
    ha hb hc (fun i hi j hj => hRealCompare ha (hRefCompare i hi j hj))
    (fun i hi j hj => hRealCompare hb (hTrimCompare i hi j hj)) h1 h2 i hi
  have hPos : 0 ≤ a * c * b := mul_nonneg (mul_nonneg ha hc) hb
  constructor
  · change μ (Ref i) ≤ ENNReal.ofReal (a * c * b) * ν (Trim i)
    rw [← ofReal_measureReal (measure_ne_top μ (Ref i)), ← ofReal_measureReal (measure_ne_top ν (Trim i)),
      ← ENNReal.ofReal_mul hPos]
    exact ENNReal.ofReal_le_ofReal hl
  · change ν (Trim i) ≤ ENNReal.ofReal (a * c * b) * μ (Ref i)
    rw [← ofReal_measureReal (measure_ne_top μ (Ref i)), ← ofReal_measureReal (measure_ne_top ν (Trim i)),
      ← ENNReal.ofReal_mul hPos]
    exact ENNReal.ofReal_le_ofReal hu

end RenormalisationCLT.Pesin.Maldonado
