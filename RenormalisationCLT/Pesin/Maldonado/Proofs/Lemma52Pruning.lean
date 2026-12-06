import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Pieces

/-! Retain a conull subfamily of whole source plaques. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {τ ε ρ : ℝ}

/-- A measurable quotient map whose fibers are exactly the unstable pieces. -/
def UnstablePieces.HasMeasurableIndex (P : UnstablePieces C τ ε ρ) : Prop :=
  ∃ q : P.K → P.Ξ, @Measurable _ _ _ P.mΞ q ∧
    ∀ w, P.piece w = Subtype.val '' (q ⁻¹' {w})

theorem UnstablePieces.HasMeasurableIndex.cover {P : UnstablePieces C τ ε ρ}
    (hP : P.HasMeasurableIndex) : P.K = ⋃ w, P.piece w := by
  obtain ⟨q, _, hFiber⟩ := hP
  refine subset_antisymm (fun x hx => ?_) (iUnion_subset P.piece_subset_K)
  let y : P.K := ⟨x, hx⟩
  refine mem_iUnion.mpr ⟨q y, ?_⟩
  rw [hFiber]
  exact ⟨y, mem_singleton _, rfl⟩

theorem UnstablePieces.measure_quotient_univ (P : UnstablePieces C τ ε ρ) : P.ζ univ = μ P.K := by
  let : MeasurableSpace P.Ξ := P.mΞ
  let : IsMarkovKernel P.cond := P.cond_isMarkov
  simpa only [univ_inter, measure_univ, lintegral_const, one_mul] using
    (P.disint univ MeasurableSet.univ).symm

theorem UnstablePieces.nonempty_Ξ (P : UnstablePieces C τ ε ρ) : Nonempty P.Ξ := by
  let : MeasurableSpace P.Ξ := P.mΞ
  by_contra! h
  have hEmpty : (univ : Set P.Ξ) = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun w _ => h.false w)
  have hNull := P.measure_quotient_univ
  rw [hEmpty, measure_empty] at hNull
  exact (bot_le.trans_lt P.measure_K).ne' hNull.symm

/-- Restrict the quotient to a conull measurable set, so an almost everywhere
property holds on every remaining plaque. The tolerances and the containing
unstable radius can be enlarged at the same time. -/
theorem UnstablePieces.exists_prune_indices
    (P : UnstablePieces C τ ε ρ) (q : P.K → P.Ξ) (hq : @Measurable _ _ _ P.mΞ q)
    (hFiber : ∀ w, P.piece w = Subtype.val '' (q ⁻¹' {w}))
    {ε' ρ' : ℝ} (hε : ε ≤ ε') (hρ : ρ ≤ ρ') {p : P.Ξ → Prop}
    (hp : letI := P.mΞ; ∀ᵐ w ∂P.ζ, p w) :
    ∃ (P' : UnstablePieces C τ ε' ρ') (lift : P'.Ξ → P.Ξ),
      P'.HasMeasurableIndex ∧ μ P'.K = μ P.K ∧ (∀ w, P'.piece w = P.piece (lift w)) ∧
      (∀ w, P'.cond w = P.cond (lift w)) ∧ ∀ w, p (lift w) := by
  let : MeasurableSpace P.Ξ := P.mΞ
  let : IsMarkovKernel P.cond := P.cond_isMarkov
  obtain ⟨idx, hIdx, hIdxEq⟩ := (MeasurableEmbedding.subtype_coe P.measurableSet_K).exists_measurable_extend hq
    (fun _ => P.nonempty_Ξ)
  have hIdxW (w : P.Ξ) (x : M) (hx : x ∈ P.piece w) : idx x = w := by
    rw [hFiber w] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (congrFun hIdxEq y).trans (mem_singleton_iff.mp hy)
  obtain ⟨s, _, hs, hMass, hGood⟩ := exists_measurable_index_subset_of_ae P.ζ MeasurableSet.univ hp
  obtain ⟨hK, hKm, hD⟩ :=
    restrict_disintegration_to_indices μ P.ζ P.cond P.piece idx hIdx hIdxW P.cond_piece
      P.measurableSet_K P.disint hs
  have hEq : μ (P.K ∩ idx ⁻¹' s) = μ P.K := hKm.trans (hMass.trans P.measure_quotient_univ)
  let P' : UnstablePieces C τ ε' ρ' := {
    Ξ := s
    mΞ := inferInstance
    K := P.K ∩ idx ⁻¹' s
    measurableSet_K := hK
    measure_K := hEq ▸ (ENNReal.ofReal_le_ofReal (sub_le_sub_left hε 1)).trans_lt P.measure_K
    piece := fun w => P.piece w
    piece_disjoint := fun _ _ hn => P.piece_disjoint (fun he => hn (Subtype.ext he))
    piece_subset_K := fun w x hx => ⟨P.piece_subset_K w hx, by
      change idx x ∈ s
      rw [hIdxW w x hx]
      exact w.2⟩
    center := fun w => P.center w
    center_mem := fun w => P.center_mem w
    piece_subset := fun w => (P.piece_subset w).trans (image_mono
      (fun _ hy => ⟨hy.1, hy.2.trans_le hρ⟩))
    ζ := P.ζ.comap Subtype.val
    cond := P.cond.comap Subtype.val measurable_subtype_coe
    cond_isMarkov := inferInstance
    cond_piece := fun w => P.cond_piece w
    disint := hD }
  refine ⟨P', Subtype.val, ?_, hEq, fun _ => rfl, fun _ => rfl, fun w => hGood w w.2⟩
  let q' (x : P'.K) : P'.Ξ := ⟨idx x, x.2.2⟩
  refine ⟨q', (hIdx.comp measurable_subtype_coe).subtype_mk, fun w => ?_⟩
  ext x
  constructor
  · intro hx
    let y : P'.K := ⟨x, P'.piece_subset_K w hx⟩
    exact ⟨y, mem_singleton_iff.mpr (Subtype.ext (hIdxW w x hx)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    let z : P.K := ⟨y, y.2.1⟩
    have hLabel : q z = (w : P.Ξ) := (congrFun hIdxEq z).symm.trans
      (congrArg Subtype.val (mem_singleton_iff.mp hy))
    change (y : M) ∈ P.piece (w : P.Ξ)
    rw [hFiber]
    exact ⟨z, mem_singleton_iff.mpr hLabel, rfl⟩

/-- Retaining a conull set of labels in the effective data keeps the whole
plaques and the conditional comparisons with the same target cells. -/
theorem Lemma52Data.exists_prune_indices {Λ CB : ℝ} {ξ : ℕ → ℝ} {n : ℕ}
    (D : Lemma52Data C τ ε Λ CB ξ n) (hD : D.toUnstablePieces.HasMeasurableIndex)
    {p : D.Ξ → Prop} (hp : letI := D.mΞ; ∀ᵐ w ∂D.ζ, p w) :
    ∃ (D' : Lemma52Data C τ ε Λ CB ξ n) (lift : D'.Ξ → D.Ξ),
      D'.toUnstablePieces.HasMeasurableIndex ∧ μ D'.K = μ D.K ∧
      (∀ w, D'.piece w = D.piece (lift w)) ∧ ∀ w, p (lift w) := by
  obtain ⟨q, hq, hFiber⟩ := hD
  obtain ⟨P, lift, hIndex, hMass, hPiece, hCond, hProp⟩ :=
    D.toUnstablePieces.exists_prune_indices q hq hFiber le_rfl le_rfl hp
  let D' : Lemma52Data C τ ε Λ CB ξ n := {
    toUnstablePieces := P
    J := D.J
    B := D.B
    measurableSet_B := D.measurableSet_B
    B_disjoint := D.B_disjoint
    J' := D.J' ∘ lift
    J'_subset := fun w => D.J'_subset (lift w)
    cover := fun w => D.cover (lift w)
    equi_lower := fun w i hi => by rw [hCond w]; exact D.equi_lower (lift w) i hi
    equi_upper := fun w i hi => by rw [hCond w]; exact D.equi_upper (lift w) i hi
    sharp := D.sharp }
  exact ⟨D', lift, hIndex, hMass, hPiece, hProp⟩

/-- A null loss on the carrier is null for almost every conditional.
Discarding that null loss within a set is therefore harmless in the
finite mass selection. -/
theorem UnstablePieces.ae_cond_null (P : UnstablePieces C τ ε ρ)
    {N : Set M} (hN : MeasurableSet N) (hNull : μ (N ∩ P.K) = 0) :
    letI := P.mΞ; ∀ᵐ w ∂P.ζ, P.cond w N = 0 := by
  let : MeasurableSpace P.Ξ := P.mΞ
  exact (lintegral_eq_zero_iff (P.cond.measurable_coe hN)).mp ((P.disint N hN).symm.trans hNull)

end RenormalisationCLT.Pesin.Maldonado
