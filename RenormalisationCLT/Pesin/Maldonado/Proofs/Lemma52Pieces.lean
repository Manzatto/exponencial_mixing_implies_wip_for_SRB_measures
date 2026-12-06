import RenormalisationCLT.Pesin.Maldonado.Lemma52Data
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Disintegration
import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Mass

/-! Packaging the retained plaques in (U1)–(U3) and restricting the final data to a conull set. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

universe u

variable {M : Type u} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {τ ε ρ : ℝ}

/-- When the measurable plaque data and the almost everywhere estimate are
available, the plaque selection gives (U1)–(U3) and retains the same whole
plaques and conditional measures. -/
theorem exists_lemma51_unstablePieces_of_disintegration [IsProbabilityMeasure μ]
    {Z : Type u} [MeasurableSpace Z] (ν : Measure Z) (κ : Kernel Z M) [IsMarkovKernel κ]
    (piece : Z → Set M) (center : Z → M) (idx : M → Z) (hidx : Measurable idx)
    (hidxW : ∀ w, ∀ x ∈ piece w, idx x = w)
    (hPair : Pairwise (Function.onFun Disjoint piece))
    (hcenter : ∀ w, center w ∈ C.pesinSet τ)
    (hsize : ∀ w, piece w ⊆ C.localUnstable (center w) ρ)
    (hκ : ∀ w, ∀ᵐ x ∂κ w, x ∈ piece w)
    {K H : Set M} (hK : MeasurableSet K) (hCover : K = ⋃ w, piece w)
    (hdisint : ∀ A, MeasurableSet A → μ (A ∩ K) = ∫⁻ w, κ w A ∂ν)
    (hH : MeasurableSet H) {a b t : ℝ} (ht : 0 < t) (htε : t < ε) (hε₁ : ε ≤ 1)
    (hBudget : b + a / t < ε) (hMass : ENNReal.ofReal (1 - b) < μ K)
    (hExc : μ H < ENNReal.ofReal a) {p : Z → Prop} (hp : ∀ᵐ w ∂ν, p w) :
    ∃ (P : UnstablePieces C τ ε ρ) (lift : P.Ξ → Z) (q : P.K → P.Ξ),
      @Measurable _ _ _ P.mΞ q ∧ (∀ w, P.piece w = Subtype.val '' (q ⁻¹' {w})) ∧
      Function.Injective lift ∧
      (∀ w, P.piece w = piece (lift w)) ∧
      (∀ w, P.cond w = κ (lift w)) ∧
      ∀ w, P.cond w H < ENNReal.ofReal ε ∧ p (lift w) := by
  obtain ⟨s, hs, hKs, hMass', hGood, hdisint'⟩ :=
    exists_lemma51_retained_indices μ ν κ piece idx hidx hidxW hκ hK hdisint hH ht htε hε₁
      hBudget hMass hExc hp
  have hWK (w : Z) : piece w ⊆ K := by rw [hCover]; exact subset_iUnion piece w
  let P : UnstablePieces C τ ε ρ := {
    Ξ := s
    mΞ := inferInstance
    K := K ∩ idx ⁻¹' s
    measurableSet_K := hKs
    measure_K := hMass'
    piece := fun w => piece w
    piece_disjoint := fun _ _ h => hPair (fun hw => h (Subtype.ext hw))
    piece_subset_K := fun w x hx => ⟨hWK w hx, show idx x ∈ s by rw [hidxW w x hx]; exact w.2⟩
    center := fun w => center w
    center_mem := fun w => hcenter w
    piece_subset := fun w => hsize w
    ζ := ν.comap Subtype.val
    cond := κ.comap Subtype.val measurable_subtype_coe
    cond_isMarkov := inferInstance
    cond_piece := fun w => hκ w
    disint := hdisint' }
  let q (x : P.K) : P.Ξ := ⟨idx (x : M), x.2.2⟩
  have hq : @Measurable _ _ _ P.mΞ q := (hidx.comp measurable_subtype_coe).subtype_mk
  refine ⟨P, Subtype.val, q, hq, ?_, Subtype.val_injective, fun _ => rfl, fun _ => rfl,
    fun w => hGood w w.2⟩
  intro w
  ext x
  constructor
  · intro hx
    have hxK : x ∈ P.K := P.piece_subset_K w hx
    exact ⟨⟨x, hxK⟩, mem_singleton_iff.mpr (Subtype.ext (hidxW w x hx)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have hyK : (y : M) ∈ K := y.2.1
    rw [hCover] at hyK
    obtain ⟨w', hPiece⟩ := mem_iUnion.mp hyK
    have eq : idx (y : M) = (w : Z) := congrArg Subtype.val (mem_singleton_iff.mp hy)
    have heq := (hidxW w' y hPiece).symm.trans eq
    simpa only [heq] using hPiece

/-- Assemble the effective data from a provisional family of saturated cells.
The comparison for each plaque uses the masses of the fully crossing
components, and the resulting estimate applies to the full pullbacks. -/
theorem exists_lemma52Data_of_trimmed_cells [IsProbabilityMeasure μ]
    {Λ CB : ℝ} {ξ : ℕ → ℝ} {n : ℕ}
    (P : UnstablePieces C τ ε (Λ * ξ ⌊ε * n⌋₊)) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hT : Measurable (⇑T)) (J : Finset ℕ) (B : ℕ → Set M)
    (hB : ∀ j, MeasurableSet (B j)) (hBd : (J : Set ℕ).PairwiseDisjoint B)
    (candidate : P.Ξ → Finset ℕ) (Trim : P.Ξ → ℕ → Set M)
    (hCandidate : ∀ w, candidate w ⊆ J)
    (hCover : ∀ w, ENNReal.ofReal (1 - ε ^ 2 / 16) < μ (⋃ i ∈ candidate w, B i))
    (hSub : ∀ w i, i ∈ candidate w → Trim w i ⊆ (⇑T)^[⌊ε * n⌋₊] ⁻¹' B i)
    (hLower : ∀ w i, i ∈ candidate w → μ (B i) ≤ ENNReal.ofReal (1 + ε ^ 2 / 16) * P.cond w (Trim w i))
    (hUpper : ∀ w i, i ∈ candidate w → P.cond w (Trim w i) ≤ ENNReal.ofReal (1 + ε ^ 2 / 16) * μ (B i))
    (hSharp : ∀ i ∈ J, ∀ x ∈ B i, ∀ y ∈ B i, ∀ k ≤ n,
      dist ((⇑T)^[k] x) ((⇑T)^[k] y) ≤ CB * Real.exp (-(δ * n))) :
    ∃ D : Lemma52Data C τ ε Λ CB ξ n, D.toUnstablePieces = P ∧ D.J = J ∧ D.B = B := by
  let : MeasurableSpace P.Ξ := P.mΞ
  have : IsMarkovKernel P.cond := P.cond_isMarkov
  let Full (i : ℕ) : Set M := (⇑T)^[⌊ε * n⌋₊] ⁻¹' B i
  have hSelected (w : P.Ξ) : ∃ s ⊆ candidate w, ENNReal.ofReal (1 - ε) < μ (⋃ i ∈ s, B i) ∧
      ∀ i ∈ s, μ (B i) ≤ ENNReal.ofReal (1 + ε) * P.cond w (Full i) ∧
        P.cond w (Full i) ≤ ENNReal.ofReal (1 + ε) * μ (B i) := by
    have hBd' : (candidate w : Set ℕ).PairwiseDisjoint B := by
      intro i hi j hj hij
      exact hBd (hCandidate w hi) (hCandidate w hj) hij
    have hFullD : (candidate w : Set ℕ).PairwiseDisjoint Full := by
      intro i hi j hj hij
      exact (hBd' hi hj hij).preimage _
    exact select_equidistributed_sets_of_trimmed μ (P.cond w) (candidate w) B Full (Trim w) hε hε₁
      hBd' hFullD (fun i _ => hB i) (fun i _ => (hT.iterate _) (hB i))
      (hSub w) (hLower w) (hUpper w) (hCover w)
  let D : Lemma52Data C τ ε Λ CB ξ n := {
    toUnstablePieces := P
    J := J
    B := B
    measurableSet_B := hB
    B_disjoint := hBd
    J' := fun w => (hSelected w).choose
    J'_subset := fun w => (hSelected w).choose_spec.1.trans (hCandidate w)
    cover := fun w => (hSelected w).choose_spec.2.1
    equi_lower := fun w i hi => ((hSelected w).choose_spec.2.2 i hi).1
    equi_upper := fun w i hi => ((hSelected w).choose_spec.2.2 i hi).2
    sharp := hSharp }
  exact ⟨D, rfl, rfl, rfl⟩

/-- The effective data may be cut by an ambient conull set while retaining
their target cells, covering estimates and conditional comparisons. -/
theorem Lemma52Data.exists_cut_conull {Λ CB : ℝ} {ξ : ℕ → ℝ} {n : ℕ}
    (D : Lemma52Data C τ ε Λ CB ξ n) {G : Set M} (hG : MeasurableSet G) (hGnull : μ Gᶜ = 0) :
    ∃ D' : Lemma52Data C τ ε Λ CB ξ n, D'.K = D.K ∩ G ∧ D'.J = D.J ∧ D'.B = D.B := by
  let : MeasurableSpace D.Ξ := D.mΞ
  have : IsMarkovKernel D.cond := D.cond_isMarkov
  obtain ⟨s, _, _, hKG, hMass, hCond, hDisint⟩ := restrict_disintegration_to_conull μ D.ζ
    D.cond D.piece D.cond_piece D.measurableSet_K hG hGnull D.disint
  let P : UnstablePieces C τ ε (Λ * ξ ⌊ε * n⌋₊) := {
    Ξ := s
    mΞ := inferInstance
    K := D.K ∩ G
    measurableSet_K := hKG
    measure_K := by rw [hMass]; exact D.measure_K
    piece := fun w => D.piece w ∩ G
    piece_disjoint := fun _ _ h => (D.piece_disjoint (fun hw => h (Subtype.ext hw))).mono
      inter_subset_left inter_subset_left
    piece_subset_K := fun w => inter_subset_inter_left G (D.piece_subset_K w)
    center := fun w => D.center w
    center_mem := fun w => D.center_mem w
    piece_subset := fun w => inter_subset_left.trans (D.piece_subset w)
    ζ := D.ζ.comap Subtype.val
    cond := D.cond.comap Subtype.val measurable_subtype_coe
    cond_isMarkov := inferInstance
    cond_piece := hCond
    disint := hDisint }
  let D' : Lemma52Data C τ ε Λ CB ξ n := {
    toUnstablePieces := P
    J := D.J
    B := D.B
    measurableSet_B := D.measurableSet_B
    B_disjoint := D.B_disjoint
    J' := fun w => D.J' w
    J'_subset := fun w => D.J'_subset w
    cover := fun w => D.cover w
    equi_lower := fun w => D.equi_lower w
    equi_upper := fun w => D.equi_upper w
    sharp := D.sharp }
  exact ⟨D', rfl, rfl, rfl⟩

end RenormalisationCLT.Pesin.Maldonado
