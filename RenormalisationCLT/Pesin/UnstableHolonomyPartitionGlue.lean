import RenormalisationCLT.Pesin.ProductPlaqueIndex

/-! Combining subordinate partitions on a countable disjoint chart cover. -/

open Set Function MeasureTheory

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

variable {M : Type*} [MeasurableSpace M]

/-- On a countable disjoint measurable cover, the local plaque indices can
be refined by the index of the chart. The new atoms are exactly the
restrictions of the local atoms to the disjoint sets. -/
theorem exists_glued_indices (S : ℕ → Set M) (hS : ∀ n, MeasurableSet (S n))
    (hDisjoint : Pairwise (Disjoint on S)) (P₀ : ℕ → MeasurablePartition M) :
    ∃ (P : MeasurablePartition M) (key : ℕ → (ℕ → Bool) → ℕ → Bool),
      (∀ n, MeasurableEmbedding (key n)) ∧
      (∀ n, P.index ⁻¹' range (key n) = S n) ∧
      ∀ n, ∀ x ∈ S n, P.index x = key n ((P₀ n).index x) ∧
        P.atom x = S n ∩ (P₀ n).atom x := by
  classical
  let tag (x : M) : ℕ := if hx : ∃ n, x ∈ S n then Nat.find hx + 1 else 0
  have hTag (x : M) (n : ℕ) : tag x = n + 1 ↔ x ∈ S n := by
    by_cases hx : ∃ i, x ∈ S i
    · have hIn : x ∈ S (Nat.find hx) := Nat.find_spec hx
      rw [show tag x = Nat.find hx + 1 from dite_eq_left hx, Nat.add_right_cancel_iff]
      refine ⟨fun he => he ▸ hIn, fun hn => ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (hDisjoint hne) hIn hn
    · rw [show tag x = 0 from dite_eq_right hx]
      exact ⟨fun he => (Nat.succ_ne_zero n he.symm).elim, fun hn => (hx ⟨n, hn⟩).elim⟩
  have hTag₀ (x : M) : tag x = 0 ↔ x ∉ ⋃ n, S n := by
    by_cases hx : ∃ i, x ∈ S i
    · obtain ⟨n, hn⟩ := hx
      simp [(hTag x n).mpr hn, mem_iUnion.mpr ⟨n, hn⟩]
    · rw [show tag x = 0 from dite_eq_right hx]
      simp only [true_iff, mem_iUnion]
      exact hx
  have hTagM : Measurable tag := by
    apply measurable_to_countable'
    intro n
    cases n with
    | zero =>
      have hEq : tag ⁻¹' {0} = (⋃ n, S n)ᶜ := Set.ext fun x => hTag₀ x
      rw [hEq]
      exact (MeasurableSet.iUnion hS).compl
    | succ n =>
      have hEq : tag ⁻¹' {n + 1} = S n := Set.ext fun x => hTag x n
      rw [hEq]
      exact hS n
  let codes (x : M) := (P₀ (tag x - 1)).index x
  have hCodes : Measurable codes := by
    intro U hU
    have hEq : codes ⁻¹' U = ⋃ n : ℕ, tag ⁻¹' {n} ∩ (P₀ (n - 1)).index ⁻¹' U := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨tag x, rfl, hx⟩
      · intro hx
        obtain ⟨n, ht, hn⟩ := mem_iUnion.mp hx
        change tag x = n at ht
        change (P₀ (tag x - 1)).index x ∈ U
        rw [ht]
        exact hn
    rw [hEq]
    exact MeasurableSet.iUnion fun n => (hTagM (measurableSet_singleton n)).inter
      ((P₀ (n - 1)).measurable_index hU)
  let Z := ℕ × (ℕ → Bool)
  let code (x : M) : Z := (tag x, codes x)
  have hCode : Measurable code := hTagM.prodMk hCodes
  let P : MeasurablePartition M :=
    { gen := fun n => code ⁻¹' MeasurableSpace.natGeneratingSequence Z n
      measurableSet_gen := fun n => hCode (MeasurableSpace.measurableSet_natGeneratingSequence n) }
  let codeMap := MeasurableSpace.mapNatBool Z
  have hMap := MeasurableSpace.measurable_mapNatBool Z
  have hMapInj := MeasurableSpace.injective_mapNatBool Z
  let key (n : ℕ) (u : ℕ → Bool) := codeMap (n + 1, u)
  have hIndex (x : M) : P.index x = codeMap (code x) := rfl
  have hCode' (n : ℕ) (y : M) (hy : y ∈ S n) : code y = (n + 1, (P₀ n).index y) := by
    have h := (hTag y n).mpr hy
    simp [code, codes, h]
  have hKey (n : ℕ) : MeasurableEmbedding (key n) := by
    apply (hMap.comp (measurable_prodMk_left (x := n + 1))).measurableEmbedding
    intro u v h
    exact congrArg Prod.snd (hMapInj h)
  refine ⟨P, key, hKey, ?_, ?_⟩
  · intro n
    ext x
    constructor
    · rintro ⟨a, ha⟩
      have h := ha.trans (hIndex x)
      exact (hTag x n).mp (congrArg Prod.fst (hMapInj h.symm))
    · intro hx
      exact ⟨(P₀ n).index x, by rw [hIndex, hCode' n x hx]⟩
  · intro n x hx
    refine ⟨by rw [hIndex, hCode' n x hx], ?_⟩
    ext y
    constructor
    · intro hy
      have he : P.index y = P.index x := hy
      rw [hIndex, hIndex, hCode' n x hx] at he
      have hcode := hMapInj he
      have hyS := (hTag y n).mp (congrArg Prod.fst hcode)
      refine ⟨hyS, ?_⟩
      rw [hCode' n y hyS] at hcode
      exact congrArg Prod.snd hcode
    · rintro ⟨hy, he⟩
      change P.index y = P.index x
      rw [hIndex, hIndex, hCode' n y hy, hCode' n x hx, show (P₀ n).index y = (P₀ n).index x from he]

end RenormalisationCLT.Pesin.MeasurablePartition
