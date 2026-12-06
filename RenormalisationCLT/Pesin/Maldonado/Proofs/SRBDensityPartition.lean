import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityIdentification
import Mathlib.Data.Nat.Pairing

/-!
# Increasing partitions from a seed partition

Joining the nonnegative forward translates of a measurable partition gives
an increasing partition. A shrinking sequence of pulled-back seed atoms
suffices for the increasing partition to generate the ambient Borel structure.
-/

open Function Set MeasureTheory
open scoped ENNReal

namespace RenormalisationCLT.Pesin.MeasurablePartition

variable {X : Type*} [mX : MeasurableSpace X]

/-- Join the seed partition with all of its forward translates. -/
def backwardJoin (P : MeasurablePartition X) (e : X ≃ᵐ X) : MeasurablePartition X where
  gen j := ((⇑e.symm)^[j.unpair.1]) ⁻¹' P.gen j.unpair.2
  measurableSet_gen j := (e.symm.measurable.iterate j.unpair.1) (P.measurableSet_gen j.unpair.2)

@[simp]
theorem backwardJoin_index_pair (P : MeasurablePartition X) (e : X ≃ᵐ X)
    (x : X) (j k : ℕ) :
    (P.backwardJoin e).index x (Nat.pair j k) = P.index ((⇑e.symm)^[j] x) k := by
  classical
  unfold index
  apply Bool.decide_congr
  simp [backwardJoin, Nat.unpair_pair]

/-- An atom of the increasing partition is the intersection of the seed
atoms pulled back along the backward orbit. -/
theorem mem_backwardJoin_atom_iff (P : MeasurablePartition X) (e : X ≃ᵐ X) (x y : X) :
    y ∈ (P.backwardJoin e).atom x ↔ ∀ n : ℕ, (⇑e.symm)^[n] y ∈ P.atom ((⇑e.symm)^[n] x) := by
  change (P.backwardJoin e).index y = (P.backwardJoin e).index x ↔ _
  constructor
  · intro hy n
    change P.index ((⇑e.symm)^[n] y) = P.index ((⇑e.symm)^[n] x)
    funext k
    simpa only [backwardJoin_index_pair] using congrFun hy (Nat.pair n k)
  · intro hy
    funext j
    have h := congrFun (hy j.unpair.1 :
      P.index ((⇑e.symm)^[j.unpair.1] y) = P.index ((⇑e.symm)^[j.unpair.1] x)) j.unpair.2
    simpa only [backwardJoin_index_pair, Nat.pair_unpair] using
      ((P.backwardJoin_index_pair e y j.unpair.1 j.unpair.2).trans
        (h.trans (P.backwardJoin_index_pair e x j.unpair.1 j.unpair.2).symm))

/-- The pullbacks of the join through the forward iterates form a monotone
sequence of sigma-algebras. -/
theorem backwardJoin_comap_mono (P : MeasurablePartition X) (e : X ≃ᵐ X) :
    Monotone (fun n : ℕ => MeasurableSpace.comap
      ((P.backwardJoin e).pullback (e.measurable.iterate n)).index inferInstance) := by
  apply monotone_nat_of_le_succ
  intro n
  let shift (code : ℕ → Bool) (j : ℕ) := code (Nat.pair (j.unpair.1 + 1) j.unpair.2)
  have hshift : Measurable shift := Measurable.of_eval fun j => measurable_pi_apply _
  apply MeasurableSpace.comap_le_comap_of_eq_comp shift hshift
  funext x j
  simp only [index_pullback, comp_apply, shift, backwardJoin_index_pair]
  have hleft : (P.backwardJoin e).index ((⇑e)^[n] x) j =
      P.index ((⇑e.symm)^[j.unpair.1] ((⇑e)^[n] x)) j.unpair.2 := by
    simpa only [Nat.pair_unpair] using
      P.backwardJoin_index_pair e ((⇑e)^[n] x) j.unpair.1 j.unpair.2
  rw [hleft, Function.iterate_succ_apply (f := ⇑e.symm),
    Function.iterate_succ_apply' (f := ⇑e), e.symm_apply_apply]

/-- Shrinking the pulled-back seed atoms suffices for the increasing join to
be generating. -/
theorem iSup_comap_backwardJoin_eq_of_shrinking [StandardBorelSpace X] [MetricSpace X]
    (P : MeasurablePartition X) (e : X ≃ᵐ X)
    (h : ∀ x ε, 0 < ε → ∃ n : ℕ,
      ((⇑e)^[n]) ⁻¹' P.atom ((⇑e)^[n] x) ⊆ Metric.ball x ε) :
    (⨆ n : ℕ, MeasurableSpace.comap
      ((P.backwardJoin e).pullback (e.measurable.iterate n)).index inferInstance) = mX := by
  apply iSup_comap_index_eq_of_shrinking
  intro x ε hε
  obtain ⟨n, hn⟩ := h x ε hε
  refine ⟨n, fun y hy => hn ?_⟩
  have h₀ := ((P.mem_backwardJoin_atom_iff e _ _).mp hy) 0
  change (⇑e)^[n] y ∈ P.atom ((⇑e)^[n] x)
  simpa only [Function.iterate_zero_apply] using h₀

/-- A seed atom that contains a leaf neighborhood of tempered radius along
each backward iterate yields a leaf neighborhood in the increasing join.
Backward contraction is only required up to the local radius `R`. -/
theorem exists_pos_subset_backwardJoin_atom_of_tempered_le (P : MeasurablePartition X)
    (e : X ≃ᵐ X) (N : X → ℝ → Set X) (x : X) {A C κ δ R : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hδκ : δ ≤ κ) (hR : 0 < R) (hmono : ∀ z, Monotone (N z))
    (hseed : ∀ n : ℕ, N ((⇑e.symm)^[n] x) (A * Real.exp (-δ * n)) ⊆ P.atom ((⇑e.symm)^[n] x))
    (hback : ∀ n : ℕ, ∀ r ∈ Ioc 0 R,
      MapsTo ((⇑e.symm)^[n]) (N x r) (N ((⇑e.symm)^[n] x) (C * Real.exp (-κ * n) * r))) :
    ∃ r > 0, N x r ⊆ (P.backwardJoin e).atom x := by
  let r := min R (A / (C + 1))
  have hr : 0 < r := lt_min hR (div_pos hA (by linarith))
  have hCr : C * r ≤ A := by
    calc
      _ ≤ C * (A / (C + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC
      _ = A * (C / (C + 1)) := by ring
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hA.le
      _ = A := mul_one _
  refine ⟨r, hr, fun y hy => (P.mem_backwardJoin_atom_iff e x y).2 ?_⟩
  intro n
  apply hseed n
  refine hmono _ ?_ (hback n r ⟨hr, min_le_left _ _⟩ hy)
  have hexp : Real.exp (-κ * n) ≤ Real.exp (-δ * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hδκ) (Nat.cast_nonneg n))
  calc
    C * Real.exp (-κ * n) * r = C * r * Real.exp (-κ * n) := by ring
    _ ≤ A * Real.exp (-κ * n) := mul_le_mul_of_nonneg_right hCr (Real.exp_pos _).le
    _ ≤ A * Real.exp (-δ * n) := mul_le_mul_of_nonneg_left hexp hA.le

/-- A version of the neighborhood criterion with global backward contraction. -/
theorem exists_pos_subset_backwardJoin_atom_of_tempered (P : MeasurablePartition X)
    (e : X ≃ᵐ X) (N : X → ℝ → Set X) (x : X) {A C κ δ : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hδκ : δ ≤ κ) (hmono : ∀ z, Monotone (N z))
    (hseed : ∀ n : ℕ, N ((⇑e.symm)^[n] x) (A * Real.exp (-δ * n)) ⊆ P.atom ((⇑e.symm)^[n] x))
    (hback : ∀ n : ℕ, ∀ r > 0,
      MapsTo ((⇑e.symm)^[n]) (N x r) (N ((⇑e.symm)^[n] x) (C * Real.exp (-κ * n) * r))) :
    ∃ r > 0, N x r ⊆ (P.backwardJoin e).atom x :=
  P.exists_pos_subset_backwardJoin_atom_of_tempered_le e N x hA hC hδκ zero_lt_one hmono
    hseed (fun n r hr => hback n r hr.1)

open Filter in
/-- Summable probabilities of small boundary radii yield a positive tempered
lower radius along almost every orbit. The positivity assumption covers the
finitely many initial times before Borel–Cantelli applies. -/
theorem ae_exists_tempered_radius_of_summable_small_radius
    {T : X → X} {μ : Measure X} (hT : MeasurePreserving T μ μ)
    {radius : X → ℝ} (hRadius : Measurable radius)
    (hPos : ∀ᵐ x ∂μ, 0 < radius x) {δ : ℝ}
    (hSmall : (∑' n : ℕ, μ {x | radius x < Real.exp (-δ * n)}) ≠ ∞) :
    ∀ᵐ x ∂μ, ∃ a > 0, ∀ n : ℕ,
      a * Real.exp (-δ * n) ≤ radius (T^[n] x) := by
  let bad (n : ℕ) := {x | radius x < Real.exp (-δ * n)}
  let visit (n : ℕ) := (T^[n]) ⁻¹' bad n
  have hBad (n : ℕ) : MeasurableSet (bad n) := measurableSet_lt hRadius measurable_const
  have hMass (n : ℕ) : μ (visit n) = μ (bad n) :=
    (hT.iterate n).measure_preimage (hBad n).nullMeasurableSet
  have hSum : (∑' n : ℕ, μ (visit n)) ≠ ∞ := by
    simp_rw [hMass]
    exact hSmall
  have hEv := ae_eventually_notMem hSum
  have hPosOrbit : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < radius (T^[n] x) := by
    apply ae_all_iff.mpr
    intro n
    have hPos' := hPos
    rw [← (hT.iterate n).map_eq] at hPos'
    exact ae_of_ae_map (hT.iterate n).measurable.aemeasurable hPos'
  filter_upwards [hEv, hPosOrbit] with x he hx
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let r (n : ℕ) := radius (T^[n] x) / Real.exp (-δ * n)
  have hr (n : ℕ) : 0 < r n := div_pos (hx _) (Real.exp_pos _)
  have hLate (n : ℕ) (hn : N ≤ n) : 1 ≤ r n := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    rw [one_mul]
    exact le_of_not_gt (hN n hn)
  have hEarly (M : ℕ) : ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∀ n < M, a ≤ r n := by
    induction M with
    | zero => exact ⟨1, ⟨zero_lt_one, le_rfl⟩, fun n hn => (Nat.not_lt_zero n hn).elim⟩
    | succ M ih =>
      obtain ⟨a, ha, hSmall⟩ := ih
      refine ⟨min a (r M), ⟨lt_min ha.1 (hr M), (min_le_left _ _).trans ha.2⟩, ?_⟩
      intro n hn
      rcases (Nat.lt_succ_iff.mp hn).lt_or_eq with hlt | rfl
      · exact (min_le_left _ _).trans (hSmall n hlt)
      · exact min_le_right _ _
  obtain ⟨a, ha, hFirst⟩ := hEarly N
  refine ⟨a, ha.1, fun n => (le_div_iff₀ (Real.exp_pos _)).mp ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact hFirst n hn
  · exact ha.2.trans (hLate n hn)

end RenormalisationCLT.Pesin.MeasurablePartition
