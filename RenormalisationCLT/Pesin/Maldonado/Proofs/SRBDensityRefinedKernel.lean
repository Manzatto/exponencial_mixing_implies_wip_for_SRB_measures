import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityPartition

/-! Restrict a measurable plaque volume kernel to the atoms of the increasing join. -/

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

noncomputable section

namespace RenormalisationCLT.Pesin.MeasurablePartition

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]

/-- For each fine index, restrict the volume of the corresponding coarse
plaque to the fiber of that fine index. -/
def restrictReferenceKernel (K : Kernel A X) [IsSFiniteKernel K]
    (q : X → ℕ → Bool) (read : (ℕ → Bool) → A) (hRead : Measurable read) :
    Kernel (ℕ → Bool) X :=
  (K.comap read hRead).withDensity (fun a => (q ⁻¹' {a}).indicator 1)

instance (K : Kernel A X) [IsSFiniteKernel K]
    (q : X → ℕ → Bool) (read : (ℕ → Bool) → A) (hRead : Measurable read) :
    IsSFiniteKernel (restrictReferenceKernel K q read hRead) := by
  refine Kernel.IsSFiniteKernel.withDensity _ (fun a x => ?_)
  by_cases hx : x ∈ q ⁻¹' {a} <;> simp [hx]

theorem restrictReferenceKernel_apply (K : Kernel A X) [IsSFiniteKernel K]
    {q : X → ℕ → Bool} (hq : Measurable q)
    (read : (ℕ → Bool) → A) (hRead : Measurable read) (a : ℕ → Bool) :
    restrictReferenceKernel K q read hRead a = (K (read a)).restrict (q ⁻¹' {a}) := by
  classical
  have hM : MeasurableSet (q ⁻¹' {a}) := hq (measurableSet_singleton a)
  have hD : MeasurableSet {z : (ℕ → Bool) × X | q z.2 = z.1} :=
    measurableSet_eq_fun (hq.comp measurable_snd) measurable_fst
  have hWeight : Measurable (uncurry (fun a => (q ⁻¹' {a}).indicator (1 : X → ℝ≥0∞))) := by
    have he : uncurry (fun a => (q ⁻¹' {a}).indicator (1 : X → ℝ≥0∞)) =
        {z : (ℕ → Bool) × X | q z.2 = z.1}.indicator 1 := by
      funext z
      rfl
    rw [he]
    exact measurable_const.indicator hD
  rw [restrictReferenceKernel, Kernel.withDensity_apply _ hWeight, withDensity_indicator_one hM]
  rfl

/-- A seed plaque volume kernel gives a volume kernel on the atoms of the
increasing join. A measurable representative of the seed plaque remains a
measurable representative for evaluating the Jacobian weight. -/
theorem exists_backwardJoin_referenceKernel (P : MeasurablePartition X) (e : X ≃ᵐ X)
    (K : Kernel (ℕ → Bool) X) [IsSFiniteKernel K]
    {base : (ℕ → Bool) → X} (hBase : Measurable base) :
    ∃ (K' : Kernel (ℕ → Bool) X) (base' : (ℕ → Bool) → X),
      IsSFiniteKernel K' ∧ Measurable base' ∧ ∀ x,
        K' ((P.backwardJoin e).index x) =
          (K (P.index x)).restrict ((P.backwardJoin e).atom x) ∧
        base' ((P.backwardJoin e).index x) = base (P.index x) := by
  let q := (P.backwardJoin e).index
  let read (a : ℕ → Bool) (k : ℕ) := a (Nat.pair 0 k)
  have hRead : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
  have hCode (x : X) : read (q x) = P.index x := by
    funext k
    simp only [read, q, backwardJoin_index_pair, Function.iterate_zero_apply]
  refine ⟨restrictReferenceKernel K q read hRead, base ∘ read, inferInstance,
    hBase.comp hRead, fun x => ⟨?_, congrArg base (hCode x)⟩⟩
  rw [restrictReferenceKernel_apply K (P.backwardJoin e).measurable_index, hCode]
  rfl

/-- Select a past seed index from the increasing code. The family of
measures may be the plaque volumes transported forward from each return
time. Restrict the selected measure to the increasing atom. -/
theorem exists_backwardJoin_referenceKernel_of_past
    (P : MeasurablePartition X) (e : X ≃ᵐ X)
    {mark : (ℕ → Bool) → Bool} (hMark : Measurable mark)
    (K : ℕ → Kernel (ℕ → Bool) X) [∀ n, IsSFiniteKernel (K n)]
    {base : ℕ → (ℕ → Bool) → X} (hBase : ∀ n, Measurable (base n)) :
    ∃ (K' : Kernel (ℕ → Bool) X) (base' : (ℕ → Bool) → X) (past : (ℕ → Bool) → ℕ),
      IsSFiniteKernel K' ∧ Measurable base' ∧ Measurable past ∧ ∀ x,
        let a := (P.backwardJoin e).index x
        let n := past a
        let b := P.index ((⇑e.symm)^[n] x)
        K' a = (K n b).restrict ((P.backwardJoin e).atom x) ∧ base' a = base n b ∧
        ((∃ k : ℕ, mark (P.index ((⇑e.symm)^[k] x)) = true) → mark b = true) := by
  classical
  let q := (P.backwardJoin e).index
  let read (n : ℕ) (a : ℕ → Bool) (k : ℕ) := a (Nat.pair n k)
  have hRead (n : ℕ) : Measurable (read n) := Measurable.of_eval fun _ => measurable_pi_apply _
  have hCode (n : ℕ) (x : X) : read n (q x) = P.index ((⇑e.symm)^[n] x) :=
    funext (backwardJoin_index_pair P e x n)
  let elig (a : ℕ → Bool) (n : ℕ) := mark (read n a) = true
  let candidate (a : ℕ → Bool) (n : ℕ) := elig a n ∨ (n = 0 ∧ ¬∃ k, elig a k)
  have hExists (a : ℕ → Bool) : ∃ n, candidate a n := by
    by_cases h : ∃ n, elig a n
    · obtain ⟨n, hn⟩ := h
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr ⟨rfl, h⟩⟩
  have hElig (n : ℕ) : MeasurableSet {a | elig a n} :=
    measurableSet_eq_fun (hMark.comp (hRead n)) measurable_const
  have hBad : MeasurableSet {a | ¬∃ k, elig a k} := by
    rw [show {a | ¬∃ k, elig a k} = (⋃ k, {a | elig a k})ᶜ by
      ext a
      simp]
    exact (MeasurableSet.iUnion hElig).compl
  have hCandidate (n : ℕ) : MeasurableSet {a | candidate a n} := by
    by_cases hn : n = 0
    · simpa only [candidate, hn, true_and, Set.ofPred_or] using (hElig n).union hBad
    · simpa only [candidate, hn, false_and, or_false] using hElig n
  let past (a : ℕ → Bool) := Nat.find (hExists a)
  have hPast : Measurable past := measurable_find hExists hCandidate
  let H (n : ℕ) : Kernel (ℕ → Bool) X :=
    Kernel.piecewise (hPast (measurableSet_singleton n)) ((K n).comap (read n) (hRead n)) 0
  let : ∀ n, IsSFiniteKernel (H n) := fun n =>
    inferInstanceAs (IsSFiniteKernel (Kernel.piecewise (hPast (measurableSet_singleton n))
      ((K n).comap (read n) (hRead n)) 0))
  let K₀ := Kernel.sum H
  have hK₀ (a : ℕ → Bool) : K₀ a = K (past a) (read (past a) a) := by
    ext S hS
    rw [show K₀ a S = ∑' n, H n a S from Kernel.sum_apply' H a hS]
    rw [tsum_eq_single (past a)]
    · simp [H, Kernel.piecewise_apply']
    · intro n hn
      simp [H, Kernel.piecewise_apply', Ne.symm hn]
  let K' := restrictReferenceKernel K₀ q id measurable_id
  let base' (a : ℕ → Bool) := base (past a) (read (past a) a)
  have hBase' : Measurable base' :=
    Measurable.find (fun n => (hBase n).comp (hRead n)) hCandidate hExists
  refine ⟨K', base', past, inferInstance, hBase', hPast, fun x => ?_⟩
  have hEq : K' (q x) = (K (past (q x)) (read (past (q x)) (q x))).restrict
      ((P.backwardJoin e).atom x) := by
    unfold K'
    rw [restrictReferenceKernel_apply K₀ (P.backwardJoin e).measurable_index, id_eq, hK₀]
    rfl
  change K' (q x) = (K (past (q x)) (P.index ((⇑e.symm)^[past (q x)] x))).restrict
      ((P.backwardJoin e).atom x) ∧ base' (q x) = _ ∧ (_ → _)
  refine ⟨by simpa only [hCode] using hEq, ?_, ?_⟩
  · change base (past (q x)) (read (past (q x)) (q x)) =
      base (past (q x)) (P.index ((⇑e.symm)^[past (q x)] x))
    rw [hCode]
  · rintro ⟨k, hk⟩
    have hVisit : ∃ k, elig (q x) k := ⟨k, by
      change mark (read k (q x)) = true
      rwa [hCode]⟩
    have hUse : candidate (q x) (past (q x)) := Nat.find_spec (hExists (q x))
    have hMarked : mark (read (past (q x)) (q x)) = true :=
      hUse.resolve_right (fun h => h.2 hVisit)
    rwa [hCode] at hMarked

end RenormalisationCLT.Pesin.MeasurablePartition
