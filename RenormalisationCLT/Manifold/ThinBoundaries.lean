import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Linear bounds on the measure of thin bands around selected levels. -/

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace RenormalisationCLT.Manifold

variable {X : Type*} [MeasurableSpace X]

/-- In every open interval one can choose a level whose bands have mass at most linear
in their thickness. The measure may be singular and may have atoms away from the level. -/
theorem exists_level_thin_bands (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, ∃ K ≥ (0 : ℝ), ∀ t > 0,
      μ {x | |f x - r| < t} ≤ ENNReal.ofReal (K * t) := by
  let F := fun r => μ.real (f ⁻¹' Iio r)
  have hF : Monotone F := fun r s hrs =>
    measureReal_mono (preimage_mono (Iio_subset_Iio hrs))
  have habμ : (volume : Measure ℝ) (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (sub_pos.mpr hab)
  obtain ⟨r, hr, hd⟩ := (volume : Measure ℝ).exists_mem_of_measure_ne_zero_of_ae habμ
    (ae_restrict_of_ae hF.ae_differentiableAt)
  obtain ⟨D, hD⟩ := hd.hasDerivAt.isBigO_sub.bound
  obtain ⟨δ, hδ, hlocal⟩ := Metric.mem_nhds_iff.mp hD
  let K := 2 * max D 0 + μ.real univ / δ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨r, hr, K, hK, fun t ht => ?_⟩
  have hBand : {x | |f x - r| < t} ⊆ (f ⁻¹' Iio (r + t)) \ (f ⁻¹' Iio (r - t)) := by
    intro x hx
    have hh : -t < f x - r ∧ f x - r < t := abs_lt.mp hx
    exact ⟨show f x < r + t by linarith [hh.2], show ¬ f x < r - t by linarith [hh.1]⟩
  have hNorm : μ.real {x | |f x - r| < t} ≤ K * t := by
    by_cases htδ : t < δ
    · have hdist₁ : r + t ∈ ball r δ := by
        rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht]
        exact htδ
      have hdist₂ : r - t ∈ ball r δ := by
        rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht]
        exact htδ
      have h₁ : |F (r + t) - F r| ≤ D * t := by
        simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos ht] using
          (show ‖F (r + t) - F r‖ ≤ D * ‖r + t - r‖ from hlocal hdist₁)
      have h₂ : |F (r - t) - F r| ≤ D * t := by
        simpa only [Real.norm_eq_abs, sub_sub_cancel_left, abs_neg, abs_of_pos ht] using
          (show ‖F (r - t) - F r‖ ≤ D * ‖r - t - r‖ from hlocal hdist₂)
      have hDiff := measureReal_sdiff (μ := μ)
        (preimage_mono (Iio_subset_Iio (show r - t ≤ r + t by linarith))) (hf measurableSet_Iio)
        (measure_ne_top μ _)
      have hμ := measureReal_mono (μ := μ) hBand
      rw [hDiff] at hμ
      change μ.real {x | |f x - r| < t} ≤ F (r + t) - F (r - t) at hμ
      have hLocal : μ.real {x | |f x - r| < t} ≤ 2 * D * t := by
        nlinarith only [hμ, (le_abs_self (F (r + t) - F r)).trans h₁,
          (neg_le_abs (F (r - t) - F r)).trans h₂]
      refine hLocal.trans (mul_le_mul_of_nonneg_right ?_ ht.le)
      have hdiv : 0 ≤ μ.real univ / δ := div_nonneg ENNReal.toReal_nonneg hδ.le
      exact (mul_le_mul_of_nonneg_left (le_max_left D (0 : ℝ)) (by norm_num)).trans
        (le_add_of_nonneg_right hdiv)
    · have htot := measureReal_mono (μ := μ) (subset_univ {x | |f x - r| < t})
      have hδt : δ ≤ t := le_of_not_gt htδ
      have h0 : 0 ≤ μ.real univ / δ := div_nonneg ENNReal.toReal_nonneg hδ.le
      refine htot.trans ?_
      calc
        μ.real univ = (μ.real univ / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ (μ.real univ / δ) * t := mul_le_mul_of_nonneg_left hδt h0
        _ ≤ K * t := mul_le_mul_of_nonneg_right (by dsimp [K]; exact le_add_of_nonneg_left (by positivity)) ht.le
  have hh := ENNReal.ofReal_le_ofReal hNorm
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using hh


/-- A finite cover by balls admits a measurable choice of a covering ball with a
quantitative distance over which the choice is unchanged. One can perturb the radii
inside prescribed collars, and the small values of the clearance have a linear mass bound. -/
theorem exists_ball_cover_selection [MetricSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {ι : Type*}
    [Fintype ι] [Nonempty ι] [LinearOrder ι] [MeasurableSpace ι]
    (c : ι → X) (lo hi : ι → ℝ) (hlo : ∀ i, lo i < hi i)
    (hcover : ∀ x : X, ∃ i, x ∈ ball (c i) (lo i)) :
    ∃ (r : ι → ℝ) (pick : X → ι) (w : X → ℝ) (K : ℝ),
      (∀ i, r i ∈ Ioo (lo i) (hi i)) ∧ Measurable pick ∧ (∀ x, x ∈ ball (c (pick x)) (r (pick x))) ∧
      Measurable w ∧ 0 ≤ K ∧ (∀ t > 0, μ {x | w x < t} ≤ ENNReal.ofReal (K * t)) ∧
      ∀ x y, dist y x < w x → pick y = pick x := by
  classical
  choose r hr k hk hbands using fun i =>
    exists_level_thin_bands μ (fun x => dist x (c i)) (continuous_id.dist (continuous_const (y := c i))).measurable (hlo i)
  let available := fun x : X => Finset.univ.filter fun i => x ∈ ball (c i) (r i)
  have hAvail (x : X) : (available x).Nonempty := by
    obtain ⟨i, hi⟩ := hcover x
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ball_subset_ball (hr i).1.le hi⟩⟩
  let pick := fun x => (available x).min' (hAvail x)
  have hPick (x : X) : x ∈ ball (c (pick x)) (r (pick x)) :=
    (Finset.mem_filter.mp (Finset.min'_mem (available x) (hAvail x))).2
  have hidx (x : X) (i : ι) :
      pick x = i ↔ x ∈ ball (c i) (r i) ∧ ∀ j, j < i → x ∉ ball (c j) (r j) := by
    change (available x).min' (hAvail x) = i ↔ _
    rw [Finset.min'_eq_iff]
    simp only [available, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ => ⟨fun h j hji hj => not_le_of_gt hji (h j hj),
      fun h j hj => le_of_not_gt fun hij => h j hij hj⟩
  have hPickm : Measurable pick := by
    apply measurable_to_countable'
    intro i
    have hset : pick ⁻¹' {i} = ball (c i) (r i) ∩ ⋂ j : ι,
        if j < i then (ball (c j) (r j))ᶜ else univ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, hidx, mem_inter_iff, mem_iInter]
      apply and_congr_right
      intro _
      constructor
      · intro h j
        by_cases hji : j < i
        · simpa only [ite_eq_left hji, mem_compl_iff] using h j hji
        · simp [hji]
      · intro h j hj
        simpa only [ite_eq_left hj, mem_compl_iff] using h j
    rw [hset]
    exact isOpen_ball.measurableSet.inter (MeasurableSet.iInter fun j => by
      split_ifs
      · exact isOpen_ball.measurableSet.compl
      · exact MeasurableSet.univ)
  let w := fun x : X => ⨅ i : ι, |dist x (c i) - r i|
  have hw : Measurable w := Measurable.iInf fun i => continuous_abs.measurable.comp ((continuous_id.dist (continuous_const (y := c i))).measurable.sub_const _)
  have hwle (x : X) (i : ι) : w x ≤ |dist x (c i) - r i| :=
    ciInf_le ⟨0, fun _ ⟨j, hj⟩ => hj ▸ abs_nonneg _⟩ i
  refine ⟨r, pick, w, ∑ i, k i, hr, hPickm, hPick, hw, Finset.sum_nonneg (fun i _ => hk i), ?_, ?_⟩
  · intro t ht
    have hsub : {x | w x < t} ⊆ ⋃ i : ι, {x | |dist x (c i) - r i| < t} := by
      intro x hx
      by_contra h
      rw [mem_iUnion, not_exists] at h
      have hge : t ≤ w x := le_ciInf fun i => le_of_not_gt (h i)
      exact (not_lt_of_ge hge) hx
    calc
      μ {x | w x < t} ≤ μ (⋃ i : ι, {x | |dist x (c i) - r i| < t}) := measure_mono hsub
      _ ≤ ∑' i : ι, μ {x | |dist x (c i) - r i| < t} := measure_iUnion_le _
      _ ≤ ∑' i : ι, ENNReal.ofReal (k i * t) := tsum_le_tsum fun i => hbands i t ht
      _ = ENNReal.ofReal ((∑ i, k i) * t) := by
        rw [tsum_fintype, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hk i) ht.le)]
  · intro x y hxy
    have hmem (i : ι) : y ∈ ball (c i) (r i) ↔ x ∈ ball (c i) (r i) := by
      simp only [mem_ball]
      have hgap := hxy.trans_le (hwle x i)
      have hdist := abs_le.mp (abs_dist_sub_le y x (c i))
      constructor
      · intro hy
        by_contra! hx
        have habs := abs_of_nonneg (sub_nonneg.mpr hx)
        linarith
      · intro hx
        by_contra! hy
        have habs := abs_of_nonpos (sub_nonpos.mpr hx.le)
        linarith
    have hSet : available y = available x := by
      ext i
      simpa only [available, Finset.mem_filter, Finset.mem_univ, true_and] using hmem i
    change (available y).min' (hAvail y) = pick x
    rw [Finset.min'_eq_iff, hSet]
    exact (Finset.min'_eq_iff (available x) (hAvail x) (pick x)).mp rfl

end RenormalisationCLT.Manifold
