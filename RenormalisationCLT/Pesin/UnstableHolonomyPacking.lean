import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Uniform overlap of nets in a compact region with local Euclidean metric comparisons. -/

open Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If at scale `4r` a compact set has coordinates with distortion at most two,
a finite `r`-net has uniformly bounded overlap when its balls are doubled.
The bound depends only on the coordinate space. -/
theorem exists_multiplicity_bound_of_local_bilipschitz_charts :
    ∃ m : ℕ, ∀ {X : Type*} [PseudoMetricSpace X] {K : Set X}, IsCompact K →
      ∀ ρ : ℝ≥0, 0 < ρ →
      (∀ c ∈ K, ∃ φ : X → E, ∀ a ∈ K ∩ ball c (4 * (ρ : ℝ)), ∀ b ∈ K ∩ ball c (4 * (ρ : ℝ)),
        dist a b / 2 ≤ dist (φ a) (φ b) ∧ dist (φ a) (φ b) ≤ 2 * dist a b) →
      ∃ S : Set X, S.Finite ∧ S ⊆ K ∧
        K ⊆ ⋃ z ∈ S, closedBall z (ρ : ℝ) ∧ ∀ x, (S ∩ ball x (2 * (ρ : ℝ))).ncard ≤ m := by
  classical
  obtain ⟨Q, _, hQfin, hQ⟩ := exists_finite_isCover_of_isCompact
    (ε := (1 / 8 : ℝ≥0)) (by norm_num) (isCompact_closedBall (0 : E) 8)
  refine ⟨Q.ncard, ?_⟩
  intro X _ K hK ρ hρ hChart
  have hρ' : 0 < (ρ : ℝ) := hρ
  obtain ⟨R, _, hRfin, hCover⟩ := exists_finite_isCover_of_isCompact
    (ε := ρ / 2) (div_ne_zero hρ.ne' two_ne_zero) hK
  have hP : packingNumber ρ K ≠ ⊤ := by
    have h := packingNumber_two_mul_le_externalCoveringNumber (ρ / 2) K
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    exact ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hRfin) (h.trans hCover.externalCoveringNumber_le_encard)
  let S := maximalSeparatedSet ρ K
  have hSK : S ⊆ K := maximalSeparatedSet_subset
  refine ⟨S, ?_, hSK, (isCover_maximalSeparatedSet hP).subset_iUnion_closedBall, ?_⟩
  · exact Set.encard_ne_top_iff.mp ((encard_maximalSeparatedSet hP).trans_ne hP)
  intro x
  let D := S ∩ ball x (2 * (ρ : ℝ))
  by_cases hD : D.Nonempty
  · obtain ⟨c, hc⟩ := hD
    have hIn (a : X) (ha : a ∈ D) : a ∈ K ∩ ball c (4 * (ρ : ℝ)) := by
      refine ⟨hSK ha.1, mem_ball.mpr ?_⟩
      exact (dist_triangle_right a c x).trans_lt (by linarith [mem_ball.mp ha.2, mem_ball.mp hc.2])
    obtain ⟨φ, hφ⟩ := hChart c (hSK hc.1)
    let f (a : X) := (ρ : ℝ)⁻¹ • (φ a - φ c)
    have hNorm (a : X) (ha : a ∈ D) : f a ∈ closedBall (0 : E) 8 := by
      rw [mem_closedBall, dist_zero_right]
      change ‖(ρ : ℝ)⁻¹ • (φ a - φ c)‖ ≤ 8
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ'.le), inv_mul_le_iff₀ hρ', ← dist_eq_norm]
      have hDist := (hφ a (hIn a ha) c (hIn c hc)).2
      linarith [mem_ball.mp (hIn a ha).2]
    have hSep (a : X) (ha : a ∈ D) (b : X) (hb : b ∈ D) (hne : a ≠ b) : 1 / 2 < dist (f a) (f b) := by
      have hs := (isSeparated_maximalSeparatedSet (ε := ρ) (A := K)) ha.1 hb.1 hne
      have hs' : (ρ : ℝ) < dist a b := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ρ.coe_nonneg).mp
        (by simpa only [edist_dist, ENNReal.ofReal_coe_nnreal] using hs)
      have hφ' := (hφ a (hIn a ha) b (hIn b hb)).1
      rw [dist_eq_norm, show f a - f b = (ρ : ℝ)⁻¹ • (φ a - φ b) from by
        dsimp [f]
        rw [← smul_sub]
        congr 1
        abel]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ'.le), lt_inv_mul_iff₀ hρ', ← dist_eq_norm]
      linarith only [hs', hφ']
    have hSelect (a : X) (ha : a ∈ D) : ∃ z ∈ Q, dist (f a) z ≤ 1 / 8 := by
      obtain ⟨z, hz, hd⟩ := mem_iUnion₂.mp (hQ.subset_iUnion_closedBall (hNorm a ha))
      exact ⟨z, hz, by simpa using (mem_closedBall.mp hd)⟩
    choose sel hsel hdist using hSelect
    let chooseQ (a : D) : Q := ⟨sel a a.2, hsel a a.2⟩
    let : Finite Q := hQfin.to_subtype
    change Nat.card D ≤ Nat.card Q
    refine Nat.card_le_card_of_injective chooseQ fun a b heq => ?_
    apply Subtype.ext
    by_contra hne
    have h := hSep a a.2 b b.2 hne
    have hsame : sel a a.2 = sel b b.2 := congrArg Subtype.val heq
    have hTri := dist_triangle_right (f a) (f b) (sel a a.2)
    rw [hsame] at hTri
    have ha' := hdist a a.2
    rw [hsame] at ha'
    linarith [ha', hdist b b.2]
  · change D.ncard ≤ Q.ncard
    rw [Set.not_nonempty_iff_eq_empty.mp hD, Set.ncard_empty]
    exact Nat.zero_le _

end RenormalisationCLT.Pesin
