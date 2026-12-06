import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52CoarseSelection
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52NormalizedMass

/-! Assemble the finite families of refined cells and promote the almost everywhere estimates. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsProbabilityMeasure μ] {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {τ ε p : ℝ}

set_option maxHeartbeats 800000 in
/-- Assemble the refined boxes using only the total loss and the relative
mass bounds in each retained box. The exceptional indices removed here are
conull, and the final mass selection uses the full inverse images. -/
theorem exists_lemma52Data_of_refined_boxes {ι : Type*} [DecidableEq ι] [Fintype ι]
    {Λ ρ CB : ℝ} {ξ : ℕ → ℝ} {n : ℕ}
    (P : UnstablePieces C τ p ρ) (q : P.K → P.Ξ) (hq : @Measurable _ _ _ P.mΞ q)
    (hFiber : ∀ w, P.piece w = Subtype.val '' (q ⁻¹' {w}))
    (hConnected : ∀ w, IsPathConnected (P.piece w))
    (hρ : ρ ≤ Λ * ξ ⌊ε * n⌋₊) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {a t : ℝ} (ht : t = ε ^ 2 / 128) (hp : 0 < p) (hpt : p ≤ t) (hp₂ : p ≤ t ^ 2)
    (hpε : p ≤ ε) (ha : 0 ≤ a) (hat : a ≤ t)
    (J : Finset ι) (Box Plaques V : ι → Set M) (hB : ∀ i, MeasurableSet (Box i))
    (hBd : Pairwise (Function.onFun Disjoint Box))
    (hPQ : ∀ i ∈ J, Plaques i ⊆ Box i)
    (hPos : ∀ i ∈ J, μ (Plaques i) ≠ 0)
    (hP : ∀ i ∈ J, (1 - a) * μ.real (Box i) ≤ μ.real (Plaques i))
    (N : ι → ℕ) (Cell : ∀ i, Fin (N i) → Set M)
    (hCell : ∀ i v, MeasurableSet (Cell i v))
    (hCellD : ∀ i, Pairwise (Function.onFun Disjoint (Cell i)))
    (hCellSub : ∀ i ∈ J, ∀ v, Cell i v ⊆ Box i)
    (hLoss : ∀ i ∈ J, μ.real (Box i \ ⋃ v, Cell i v) ≤ t * μ.real (Box i))
    (hSharp : ∀ i ∈ J, ∀ v, ∀ x ∈ Cell i v, ∀ y ∈ Cell i v, ∀ k ≤ n,
      dist ((⇑T)^[k] x) ((⇑T)^[k] y) ≤ CB * Real.exp (-(δ * n)))
    (hCoarse : letI := P.mΞ; ∀ᵐ w ∂P.ζ, ∃ s ⊆ J,
        1 - 2 * p - p / t < μ.real (⋃ i ∈ s, Box i) ∧ ∀ i ∈ s,
        ((1 + p)⁻¹ - t) * μ.real (Box i) ≤ (P.cond w).real ((⇑T)^[⌊ε * n⌋₊] ⁻¹' V i) ∧
        (P.cond w).real ((⇑T)^[⌊ε * n⌋₊] ⁻¹' V i) ≤ (1 + p) * μ.real (Box i))
    (hFine : letI := P.mΞ; ∀ i ∈ J, ∀ v, ∀ᵐ w ∂P.ζ,
      ApproxMul (1 + a) (P.cond w ((⇑T)^[⌊ε * n⌋₊] ⁻¹' (Cell i v ∩ V i)))
        ((μ (Cell i v) / μ (Plaques i)) * P.cond w ((⇑T)^[⌊ε * n⌋₊] ⁻¹' V i))) :
    ∃ D : Lemma52Data C τ ε Λ CB ξ n,
      D.toUnstablePieces.HasMeasurableIndex ∧ (∀ w, IsPathConnected (D.piece w)) ∧
        ∃ lift : D.Ξ → P.Ξ, ∀ w, D.piece w = P.piece (lift w) := by
  classical
  let : MeasurableSpace P.Ξ := P.mΞ
  have ht₀ : 0 < t := by rw [ht]; positivity
  have ht₁ : t ≤ 1 / 128 := by
    rw [ht]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hε.le hε₁) (by norm_num)
  let ι' := Σ i, Fin (N i)
  let I₀ (s : Finset ι) : Finset ι' := s.sigma (fun _ => Finset.univ)
  let code : ι' ↪ ℕ := (Fintype.equivFin ι').toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  let J₀ := (I₀ J).map code
  let A : ℕ → Set M := Function.extend code (fun v => Cell v.1 v.2) (fun _ => ∅)
  have hAcode (v : ι') : A (code v) = Cell v.1 v.2 := code.injective.extend_apply _ _ _
  have hAJ (j : ℕ) : MeasurableSet (A j) := by
    by_cases hj : ∃ v, code v = j
    · obtain ⟨v, rfl⟩ := hj
      rw [hAcode]
      exact hCell _ _
    · have hnot : j ∉ range code := hj
      rw [show A j = ∅ from Function.extend_apply' _ _ _ hnot]
      exact MeasurableSet.empty
  have hPair : (J₀ : Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj hij
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
    change Disjoint (A (code u)) (A (code v))
    rw [hAcode, hAcode]
    rcases u with ⟨i, x⟩
    rcases v with ⟨j, y⟩
    by_cases h : i = j
    · subst j
      exact hCellD i (fun hxy => hij (congrArg (fun z : Fin (N i) => code ⟨i, z⟩) hxy))
    · exact (hBd h).mono (hCellSub i (Finset.mem_sigma.mp hu).1 x) (hCellSub j (Finset.mem_sigma.mp hv).1 y)
  have hUnion (s : Finset ι) :
      (⋃ j ∈ (I₀ s).map code, A j) = ⋃ i ∈ s, ⋃ v, Cell i v := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
      rw [hAcode] at hxj
      exact mem_iUnion₂.mpr ⟨v.1, (Finset.mem_sigma.mp hv).1, mem_iUnion.mpr ⟨v.2, hxj⟩⟩
    · intro hx
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨v, hv⟩ := mem_iUnion.mp hx
      let u : ι' := ⟨i, v⟩
      refine mem_iUnion₂.mpr ⟨code u, Finset.mem_map.mpr ⟨u, Finset.mem_sigma.mpr
        ⟨hi, Finset.mem_univ _⟩, rfl⟩, ?_⟩
      rwa [hAcode]
  have hCover (s : Finset ι) (hs : s ⊆ J)
      (hOld : 1 - 2 * p - p / t < μ.real (⋃ i ∈ s, Box i)) :
      ENNReal.ofReal (1 - ε ^ 2 / 16) < μ (⋃ j ∈ (I₀ s).map code, A j) := by
    let U (i : ι) := ⋃ v, Cell i v
    have hU (i : ι) : MeasurableSet (U i) := MeasurableSet.iUnion (hCell i)
    have hUB (i : ι) (hi : i ∈ s) : U i ⊆ Box i := iUnion_subset (hCellSub i (hs hi))
    have hDis : (s : Set ι).PairwiseDisjoint U :=
      fun i hi j hj hij => (hBd hij).mono (hUB i hi) (hUB j hj)
    have hBReal := measureReal_biUnion_finset (μ := μ) (s := s) (f := Box)
      (fun _ _ _ _ hij => hBd hij) (fun i _ => hB i)
    have hUReal := measureReal_biUnion_finset (μ := μ) hDis (fun i _ => hU i)
    have hLoss' (i : ι) (hi : i ∈ s) : μ.real (Box i) - μ.real (U i) ≤ t * μ.real (Box i) := by
      rw [← measureReal_sdiff (hUB i hi) (hU i)]
      exact hLoss i (hs hi)
    have hSum := Finset.sum_le_sum hLoss'
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hBReal, ← hUReal] at hSum
    have hUp : μ.real (⋃ i ∈ s, Box i) ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans (by rw [probReal_univ])
    have hTmul := mul_le_mul_of_nonneg_left hUp ht₀.le
    have hpDiv : p / t ≤ t := (div_le_iff₀ ht₀).mpr (hp₂.trans_eq (pow_two t))
    have hR : 1 - ε ^ 2 / 16 < μ.real (⋃ i ∈ s, U i) := by
      linarith only [hOld, hSum, hpDiv, hpt, ht, hTmul, ht₀]
    rw [hUnion, ← ofReal_measureReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith [hR, ht₁, ht] : 0 < μ.real (⋃ i ∈ s, U i)) |>.mpr hR
  have hAEFine : ∀ᵐ w ∂P.ζ, ∀ i ∈ J, ∀ v,
      ApproxMul (1 + a) (P.cond w ((⇑T)^[⌊ε * n⌋₊] ⁻¹' (Cell i v ∩ V i)))
        ((μ (Cell i v) / μ (Plaques i)) * P.cond w ((⇑T)^[⌊ε * n⌋₊] ⁻¹' V i)) :=
    (eventually_all_finset J).2 fun i hi => eventually_countable_forall.mpr (hFine i hi)
  obtain ⟨P', lift, hIndex, _, hPiece, hCond, hGood⟩ :=
    P.exists_prune_indices q hq hFiber hpε hρ (hCoarse.and hAEFine)
  choose s hs hMass hMassCoarse using fun w : P'.Ξ => (hGood w).1
  let keep (w : P'.Ξ) := (I₀ (s w)).map code
  let Trim (w : P'.Ξ) (j : ℕ) : Set M := (⇑T)^[⌊ε * n⌋₊] ⁻¹' (A j ∩
    (Function.extend code (fun v => V v.1) (fun _ => ∅) j))
  have hSub (w : P'.Ξ) : keep w ⊆ J₀ := by
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_map.mpr ⟨v, Finset.mem_sigma.mpr ⟨hs w (Finset.mem_sigma.mp hv).1, Finset.mem_univ _⟩, rfl⟩
  have hCompare (w : P'.Ξ) (j : ℕ) (hj : j ∈ keep w) :
      ApproxMul (1 + ε ^ 2 / 16) (P'.cond w (Trim w j)) (μ (A j)) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
    have hvs := (Finset.mem_sigma.mp hv).1
    have hvJ := hs w hvs
    have hT' : Trim w (code v) = (⇑T)^[⌊ε * n⌋₊] ⁻¹' (Cell v.1 v.2 ∩ V v.1) := by
      unfold Trim
      rw [hAcode, code.injective.extend_apply]
    rw [hCond w, hAcode, hT', show 1 + ε ^ 2 / 16 = 1 + 8 * t by rw [ht]; ring]
    let : IsMarkovKernel P.cond := P.cond_isMarkov
    exact lemma52_normalized_mass_comparison hp.le hpt ht₁ ha hat ENNReal.toReal_nonneg
      (measure_ne_top _ _) (measure_ne_top _ _) (hPos _ hvJ) (measure_ne_top _ _) (measure_ne_top _ _)
      ⟨hP _ hvJ, measureReal_mono (hPQ _ hvJ)⟩ (hMassCoarse w _ hvs) ((hGood w).2 _ hvJ _)
  have hSharp' (j : ℕ) (hj : j ∈ J₀) (x : M) (hx : x ∈ A j) (y : M) (hy : y ∈ A j) (k : ℕ)
      (hk : k ≤ n) : dist ((⇑T)^[k] x) ((⇑T)^[k] y) ≤ CB * Real.exp (-(δ * n)) := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hj
    rw [hAcode] at hx hy
    exact hSharp _ (Finset.mem_sigma.mp hv).1 _ x hx y hy k hk
  obtain ⟨D, hD, _, _⟩ := exists_lemma52Data_of_trimmed_cells P' hε hε₁ T.continuous.measurable
    J₀ A hAJ hPair keep Trim hSub (fun w => hCover _ (hs w) (hMass w))
    (fun _ _ _ => preimage_mono inter_subset_left) (fun w i hi => (hCompare w i hi).2)
    (fun w i hi => (hCompare w i hi).1) hSharp'
  refine ⟨D, ?_⟩
  rw [hD]
  refine ⟨hIndex, fun w => ?_, lift, hPiece⟩
  rw [hPiece w]
  exact hConnected _

end RenormalisationCLT.Pesin.Maldonado
