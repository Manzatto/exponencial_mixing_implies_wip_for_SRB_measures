import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52GoodEndpoints
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52CellAssembly
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52RefinedBox

/-! Combine the selected source plaques and the refined cells at a fixed time. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} [IsProbabilityMeasure μ] {du ds : ℕ} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {B Bb : BoxFamily M du ds}
  {τ s a ε p D γ ξ r l ξb rb lb ρ : ℝ}

set_option maxHeartbeats 1100000 in
/-- The fixed-time Lemma 5.2 assembly. At the intermediate time, all the
retained source partitions are tested against the same terminal cells. -/
theorem exists_lemma52Data_of_refined_good_boxes
    (hT : MeasurePreserving T μ μ) (n : ℕ)
    (P : UnstablePieces C τ p ρ) (q : P.K → P.Ξ) (hq : @Measurable _ _ _ P.mΞ q)
    (hFiber : ∀ w, P.piece w = Subtype.val '' (q ⁻¹' {w}))
    {Λ : ℝ} {ξ₀ : ℕ → ℝ} (hρ : ρ ≤ Λ * ξ₀ ⌊ε * n⌋₊)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hp : 0 < p) (hpε : p ≤ ε)
    {t : ℝ} (ht : t = ε ^ 2 / 128) (hpt : p ≤ t) (hp₂ : p ≤ t ^ 2)
    (ha : 0 ≤ a) (hat : a ≤ t) (hs : 0 ≤ s) (hsa : s ≤ a) (hs' : s < 1 / 2)
    (sourceIndex : P.Ξ → Fin B.N) (sourceCenter : P.Ξ → M)
    (hSourceCenter : ∀ w, sourceCenter w ∈ B.goodCenters C ξ r l τ (sourceIndex w))
    (hPiece : ∀ w, P.piece w = B.plaqueOf C ξ r τ (sourceIndex w) (sourceCenter w))
    (hB : IsGoodBoxFamily C τ s D γ l r ξ B) (hBb : IsGoodBoxFamily C τ s D γ lb rb ξb Bb)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hξb : 0 < ξb)
    (Q : PlaqueDisintegration C Bb ξb rb lb τ)
    (hFull : ∀ (j : Fin B.N) (i : Fin Bb.N) (z x : M),
      z ∈ B.goodCenters C ξ r l τ j → x ∈ B.plaqueOf C ξ r τ j z → x ∈ B.coreBox C ξ r l j →
      (⇑T)^[⌊ε * n⌋₊] x ∈ Bb.goodCenters C ξb rb lb τ i →
      Bb.plaqueOf C ξb rb τ i ((⇑T)^[⌊ε * n⌋₊] x) ⊆ (⇑T)^[⌊ε * n⌋₊] '' B.plaqueOf C ξ r τ j z)
    (hH : ∀ w, P.cond w (lemma52_badCrossingSet B Bb C τ ξ r l ξb rb lb Q ⌊ε * n⌋₊) <
      ENNReal.ofReal p)
    (hE1 : ∀ w, ∃ Istar : Finset (Fin Bb.N),
      ENNReal.ofReal (1 - p) < μ (⋃ i ∈ Istar, Bb.box C ξb rb i) ∧ ∀ i ∈ Istar,
        ApproxMul (1 + p) (P.cond w ((⇑T)^[⌊ε * n⌋₊] ⁻¹' Bb.box C ξb rb i)) (μ (Bb.box C ξb rb i)))
    (J : Finset (Fin Bb.N)) (hJ : 1 - p < μ.real (⋃ j ∈ J, Bb.box C ξb rb j))
    (hRefine : ∀ j ∈ J, ∃ (N : ℕ) (Sat : Fin N → Set M), (∀ v, MeasurableSet (Sat v)) ∧
      Pairwise (Function.onFun Disjoint Sat) ∧ (∀ v, Sat v ⊆ Bb.box C ξb rb j) ∧
      μ (Bb.plaqueUnion C ξb rb lb τ j) ≠ 0 ∧
      μ.real (Bb.box C ξb rb j \ ⋃ v, Sat v ∩ Bb.plaqueUnion C ξb rb lb τ j) ≤
        t * μ.real (Bb.box C ξb rb j) ∧
      (∀ v, ∀ x ∈ Sat v, ∀ y ∈ Sat v, ∀ k ≤ n,
        dist ((⇑T)^[k] x) ((⇑T)^[k] y) ≤ (2 * τ⁻¹ ^ 2 + 1) * Real.exp (-(δ * n))) ∧
      (letI := Q.mΞ; ∀ v, ∀ᵐ w ∂Q.quotient, Q.boxIndex w = j →
        ApproxMul (1 + a) (Q.kernel w (Sat v))
          (μ (Sat v ∩ Bb.plaqueUnion C ξb rb lb τ j) / μ (Bb.plaqueUnion C ξb rb lb τ j)))) :
    ∃ Dn : Lemma52Data C τ ε Λ (2 * τ⁻¹ ^ 2 + 1) ξ₀ n,
      Dn.toUnstablePieces.HasMeasurableIndex ∧ (∀ w, IsPathConnected (Dn.piece w)) ∧
        ∃ lift : Dn.Ξ → P.Ξ, ∀ w, Dn.piece w = P.piece (lift w) := by
  classical
  let : MeasurableSpace P.Ξ := P.mΞ
  let : MeasurableSpace Q.Ξ := Q.mΞ
  let m := ⌊ε * n⌋₊
  let H := lemma52_badCrossingSet B Bb C τ ξ r l ξb rb lb Q m
  let Box := Bb.box C ξb rb
  let W := Bb.plaqueUnion C ξb rb lb τ
  have hW (i : Fin Bb.N) : W i ⊆ Box i := iUnion₂_subset fun _ _ => iUnion_subset fun _ => inter_subset_right
  have hWM := Q.measurableSet_plaqueUnion_in_box hBb
  have hHM := (lemma52_badCrossingSet_bound hT m hB hBb hs Q).1
  have hLoss (w : P.Ξ) : (P.cond w).real H ≤ p := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hH w).le).trans_eq (ENNReal.toReal_ofReal hp.le)
  have hE1' (w : P.Ξ) : ∃ s : Finset (Fin Bb.N), 1 - p < μ.real (⋃ i ∈ s, Box i) ∧
      ∀ i ∈ s, ApproxMul (1 + p) (P.cond w ((⇑T)^[m] ⁻¹' Box i)) (μ (Box i)) := by
    obtain ⟨Istar, hCover, hEqui⟩ := hE1 w
    refine ⟨Istar, ?_, hEqui⟩
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).2 hCover
    rw [ENNReal.toReal_ofReal'] at h
    exact (le_max_left (1 - p) 0).trans_lt h
  choose N' Sat' hSatM' hSatD' hSatBox' hWPos' hRefLoss' hSharp' hRatio' using hRefine
  let N (i : Fin Bb.N) := if hi : i ∈ J then N' i hi else 0
  let Sat (i : Fin Bb.N) (v : Fin (N i)) : Set M :=
    if hi : i ∈ J then Sat' i hi (Fin.cast (dite_eq_left hi) v) else ∅
  let Cell (i : Fin Bb.N) (v : Fin (N i)) := Sat i v ∩ W i
  have hSatEq {i : Fin Bb.N} (hi : i ∈ J) (v : Fin (N i)) :
      Sat i v = Sat' i hi (Fin.cast (dite_eq_left hi) v) := dite_eq_left hi
  have hSatM (i : Fin Bb.N) (v : Fin (N i)) : MeasurableSet (Sat i v) := by
    by_cases hi : i ∈ J
    · rw [hSatEq hi]
      exact hSatM' i hi _
    · simp [Sat, hi]
  have hCellD (i : Fin Bb.N) : Pairwise (Function.onFun Disjoint (Cell i)) := by
    by_cases hi : i ∈ J
    · intro u v hne
      change Disjoint (Sat i u ∩ W i) (Sat i v ∩ W i)
      rw [hSatEq hi, hSatEq hi]
      exact (hSatD' i hi ((Fin.cast_injective _).ne hne)).mono inter_subset_left inter_subset_left
    · intro u v _
      simp [Function.onFun, Cell, Sat, hi]
  have hCellLoss (i : Fin Bb.N) (hi : i ∈ J) :
      μ.real (Box i \ ⋃ v, Cell i v) ≤ t * μ.real (Box i) := by
    have hEq : (⋃ v, Cell i v) = ⋃ v, Sat' i hi v ∩ W i := by
      ext x
      simp only [Cell, hSatEq hi, mem_iUnion]
      constructor
      · exact fun ⟨v, hv⟩ => ⟨_, hv⟩
      · rintro ⟨v, hv⟩
        exact ⟨(Fin.cast (dite_eq_left hi).symm v), by simpa using hv⟩
    rw [hEq]
    exact hRefLoss' i hi
  have hCross (i : Fin Bb.N) (hi : i ∈ J) :
      ∃ V : Set M, MeasurableSet V ∧ V ⊆ Box i ∧
        μ ((P.K \ H) ∩ (⇑T)^[m] ⁻¹' (Box i \ V)) = 0 ∧
        ∀ v, ∀ᵐ w ∂P.ζ, ApproxMul (1 + a) (P.cond w ((⇑T)^[m] ⁻¹' (Cell i v ∩ V)))
          ((μ (Cell i v) / μ (W i)) * P.cond w ((⇑T)^[m] ⁻¹' V)) := by
    have hRatio (v : Fin (N i)) : ∀ᵐ w ∂Q.quotient, Q.boxIndex w = i →
        ApproxMul (1 + a) (Q.kernel w (Cell i v)) (μ (Cell i v) / μ (W i)) := by
      filter_upwards [hRatio' i hi (Fin.cast (dite_eq_left hi) v)] with w hw hwi
      have hSupp : ∀ᵐ x ∂Q.kernel w, x ∈ W i := (Q.support w).mono fun x hx => by
        have hx' : x ∈ W (Q.boxIndex w) :=
          mem_iUnion₂.mpr ⟨_, (Q.centers w).1, mem_iUnion.mpr
            ⟨⟨Q.label w, (Q.centers w).2.2, (Q.centers w).2.1⟩, hx⟩⟩
        rwa [hwi] at hx'
      have hEq : Cell i v =ᵐ[Q.kernel w] Sat i v := hSupp.mono fun x hx => by
        simp only [Cell, mem_inter_iff, hx, and_true]
      rw [measure_congr hEq]
      simpa only [Cell, hSatEq hi] using hw hwi
    exact exists_lemma52_crossing_comparison_of_good_endpoints hT m P P.nonempty_Ξ q hq hFiber
      sourceIndex sourceCenter hSourceCenter hPiece hB hBb hτ hξb Q (Q.nonempty_of_precision_lt_half hBb hs hs')
      hFull i (Cell i) (fun v => (hSatM i v).inter (hWM i)) (fun v => μ (Cell i v) / μ (W i))
      (fun v => ENNReal.div_ne_top (measure_ne_top μ _) (hWPos' i hi)) (1 + a) hRatio
  choose V' hVM' hVB' hNull' hFine' using hCross
  let V (i : Fin Bb.N) := if hi : i ∈ J then V' i hi else ∅
  have hVEq {i : Fin Bb.N} (hi : i ∈ J) : V i = V' i hi := dite_eq_left hi
  have hCoarse := ae_lemma52_select_coarse_crossings (t := t) m P H hHM Box V J hBb.measurableSet_box
    hBb.disjoint (fun i hi => by rw [hVEq hi]; exact hVM' i hi)
    (fun i hi => by rw [hVEq hi]; exact hVB' i hi)
    (fun i hi => by rw [hVEq hi]; exact hNull' i hi) hp (by rw [ht]; positivity) hJ hLoss hE1'
  have hConnected (w : P.Ξ) : IsPathConnected (P.piece w) := by
    rw [hPiece w]
    exact (hB.isPathConnected_measurableSet_plaqueOf hξ (hSourceCenter w)).1
  exact exists_lemma52Data_of_refined_boxes P q hq hFiber hConnected hρ hε hε₁ ht hp hpt hp₂ hpε ha hat
    J Box W V hBb.measurableSet_box hBb.disjoint (fun i _ => hW i) hWPos'
    (fun i _ => lemma52_measureReal_plaqueUnion_lower Q (hBb.of_le_precision hsa) ha i)
    N Cell (fun i v => (hSatM i v).inter (hWM i)) hCellD (fun i _ v => inter_subset_right.trans (hW i))
    hCellLoss (fun i hi v x hx y hy k hk =>
      hSharp' i hi _ x (hSatEq hi v ▸ hx.1) y (hSatEq hi v ▸ hy.1) k hk) hCoarse
    (fun i hi v => by rw [hVEq hi]; exact hFine' i hi v)

end RenormalisationCLT.Pesin.Maldonado
