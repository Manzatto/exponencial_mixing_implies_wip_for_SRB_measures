import RenormalisationCLT.MainTheoremC
import RenormalisationCLT.ZeroStartPaths
import RenormalisationCLT.CitedProofs.TightnessGeneral

/-! Theorem C with third moments and an asymptotic variance. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

noncomputable section

namespace RenormalisationCLT

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem polygonal_double (T : M ≃ₜ M) (f : M → ℝ) (m : ℕ) (hm : 1 ≤ m) (x : M) :
    polygonal T f (2 * m) (T.symm^[m] x) = concat (polygonal T f m (T.symm^[m] x), polygonal T f m x) := by
  set y := T.symm^[m] x with hy
  have hTy : (⇑T)^[m] y = x :=
    Function.LeftInverse.iterate (g := (⇑T)) (f := T.symm) (fun z => T.apply_symm_apply z) m x
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  ext t
  have eU : ev (polygonal T f m (T.symm^[m] x)) (2 * (t : ℝ)) =
      (∑ i ∈ Finset.range m, f ((⇑T)^[i] y) * clamp01 (m * (2 * (t : ℝ)) - i)) /
        Real.sqrt m := by
    simp only [ev]
    rw [polygonal_apply]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [clamp01_projIcc m i (Finset.mem_range.mp hi)]
  have eV : ev (polygonal T f m x) (2 * (t : ℝ) - 1) =
      (∑ i ∈ Finset.range m, f ((⇑T)^[i] x) * clamp01 (m * (2 * (t : ℝ) - 1) - i)) /
        Real.sqrt m := by
    simp only [ev]
    rw [polygonal_apply]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      rw [clamp01_projIcc m i (Finset.mem_range.mp hi)]
  have e0 : polygonal T f m x 0 = 0 := polygonal_zero _ _ _ _
  have eW : polygonal T f (2 * m) y t =
      (∑ i ∈ Finset.range m, f ((⇑T)^[i] y) * clamp01 (m * (2 * (t : ℝ)) - i) +
        ∑ i ∈ Finset.range m, f ((⇑T)^[i] x) * clamp01 (m * (2 * (t : ℝ) - 1) - i)) /
        Real.sqrt (2 * m : ℕ) := by
    rw [polygonal_apply, show Finset.range (2 * m) = Finset.range (m + m) by rw [two_mul],
      Finset.sum_range_add]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      push_cast
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_comm m i, Function.iterate_add_apply, hTy]
      congr 2
      push_cast
      ring
  show polygonal T f (2 * m) y t =
    (ev (polygonal T f m (T.symm^[m] x)) (2 * (t : ℝ)) + ev (polygonal T f m x) (2 * (t : ℝ) - 1) - polygonal T f m x 0) / Real.sqrt 2
  rw [eW, eU, eV, e0, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul zero_le_two, sub_zero,
    ← add_div, div_div, mul_comm (Real.sqrt m)]

omit [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem polygonal_odd_dist (T : M → M) (f : M → ℝ)
    (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (ha : ∀ y, |f y| ≤ a) :
    ∀ x, dist (polygonal T f n x) (polygonal T f (2 * (n / 2)) x) ≤ 2 * a / Real.sqrt n := by
  set n' := 2 * (n / 2) with hn'
  have hn'1 : 1 ≤ n' := by omega
  have hn'n : n' ≤ n := by omega
  have hnn' : n ≤ n' + 1 := by omega
  change ∀ x, dist (polygonal T f n x) (polygonal T f n' x) ≤ 2 * a / Real.sqrt n
  intro x
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha x)
  rw [ContinuousMap.dist_le (by positivity)]
  intro t
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hn'nR : (n' : ℝ) ≤ n := by exact_mod_cast hn'n
  have hnn'R : (n : ℝ) ≤ n' + 1 := by exact_mod_cast hnn'
  have hn'1R : (1 : ℝ) ≤ n' := by exact_mod_cast hn'1
  rw [polygonal_apply, polygonal_apply, Real.dist_eq]
  set c : ℕ → ℝ := fun i => f (T^[i] x) with hc
  have hc' : ∀ i, |c i| ≤ a := fun i => ha _
  have hs1 : (n' : ℝ) * t ≤ n' := mul_le_of_le_one_right (Nat.cast_nonneg _) ht1
  have hs2 : (n : ℝ) * t ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) ht1
  have hext : ∑ i ∈ Finset.range n', c i * clamp01 (n' * (t : ℝ) - i) =
      ∑ i ∈ Finset.range n, c i * clamp01 (n' * (t : ℝ) - i) := by
    rw [sum_clamp_eq c (by positivity) hs1, sum_clamp_eq c (by positivity) (hs1.trans hn'nR)]
  rw [hext]
  set A := ∑ i ∈ Finset.range n, c i * clamp01 (n * (t : ℝ) - i) with hA
  set B := ∑ i ∈ Finset.range n, c i * clamp01 (n' * (t : ℝ) - i) with hB
  have hAB : |A - B| ≤ a := by
    have h := abs_sum_clamp_sub_le c a hc' n (s := n * (t : ℝ)) (s' := n' * (t : ℝ))
      (by positivity) hs2 (by positivity) (hs1.trans hn'nR)
    have h' : |(n : ℝ) * t - n' * t| ≤ 1 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hn'nR), abs_of_nonneg ht0]
      nlinarith
    calc |A - B| ≤ a * |(n : ℝ) * t - n' * t| := h
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left h' ha0
      _ = a := mul_one a
  have hBb : |B| ≤ a * n' := by
    have h := abs_sum_clamp_sub_le c a hc' n (s := n' * (t : ℝ)) (s' := 0)
      (by positivity) (hs1.trans hn'nR) le_rfl (Nat.cast_nonneg n)
    have h0 : ∑ i ∈ Finset.range n, c i * clamp01 (0 - i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [clamp01_of_nonpos (by simp), mul_zero]
    rw [h0, sub_zero, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n' * t)] at h
    calc |B| ≤ a * (n' * t) := h
      _ ≤ a * n' := mul_le_mul_of_nonneg_left hs1 ha0
  have hp : 0 < Real.sqrt n' := Real.sqrt_pos.mpr (by linarith)
  have hq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hp2 : Real.sqrt n' ^ 2 = n' := Real.sq_sqrt (by positivity)
  have hq2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
  have hpq : Real.sqrt n' ≤ Real.sqrt n := Real.sqrt_le_sqrt hn'nR
  set p := Real.sqrt n'
  set q := Real.sqrt n
  have key : p * (q - p) ≤ 1 := by nlinarith [sq_nonneg (p - q)]
  have e : A / q - B / p = (A - B) / q + B * (p - q) / (p * q) := by
    field_simp
    ring
  rw [e]
  have hpq' : 0 < p * q := mul_pos hp hq
  have t1 : |(A - B) / q| ≤ a / q := by
    rw [abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right hAB hq.le
  have t2 : |B * (p - q) / (p * q)| ≤ a / q := by
    rw [abs_div, abs_mul, abs_of_nonpos (by linarith : p - q ≤ 0), abs_of_pos hpq',
      div_le_div_iff₀ hpq' hq]
    have : |B| * -(p - q) ≤ a * p ^ 2 * (q - p) := by
      rw [hp2]
      exact mul_le_mul hBb (by linarith) (by linarith) (by positivity)
    calc |B| * -(p - q) * q ≤ a * p ^ 2 * (q - p) * q := mul_le_mul_of_nonneg_right this hq.le
      _ = (a * p * q) * (p * (q - p)) := by ring
      _ ≤ (a * p * q) * 1 := mul_le_mul_of_nonneg_left key (by positivity)
      _ = a * (p * q) := by ring
  calc _ ≤ |(A - B) / q| + |B * (p - q) / (p * q)| := abs_add_le _ _
    _ ≤ a / q + a / q := add_le_add t1 t2
    _ = 2 * a / q := by ring

private theorem abs_cube_of_fourth (z : ℝ) : (z ^ 4) ^ (3 / 4 : ℝ) = |z| ^ 3 := by
  rw [← Even.pow_abs (by decide : Even 4), ← Real.rpow_natCast_mul (abs_nonneg _)]
  norm_num

private theorem sqrt_cube (z : ℝ) (hz : 0 ≤ z) : (Real.sqrt z) ^ 3 = z ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hz]
  congr 1
  norm_num

omit [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem pointwise_cube (T : M → M) (f : M → ℝ) (n : ℕ) (x : M) {a : ℝ}
    (ha₀ : 0 ≤ a) (ha : ∀ y, |f y| ≤ a) {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ n) :
    |tightPolyG T f n x q - tightPolyG T f n x p| ^ 3 ≤
      (27 : ℝ) ^ (3 / 4 : ℝ) *
        ((2 : ℝ) ^ (3 / 4 : ℝ) * (a ^ 3 * (Real.sqrt (q - p)) ^ 3) +
          |birkhoffSum T f (⌊q⌋₊ - ⌈p⌉₊) (T^[⌈p⌉₊] x)| ^ 3) := by
  have h := tightPolyG_sub_pow_four_le T f n x ha hp hpq hq
  have h' := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 3 / 4)
  rw [abs_cube_of_fourth, Real.mul_rpow (by positivity) (by positivity)] at h'
  refine h'.trans (le_trans (mul_le_mul_of_nonneg_left (Real.rpow_add_le_add_rpow
    (p := 3 / 4) (by positivity) (by positivity) (by norm_num) (by norm_num)) (by positivity)) ?_)
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (by positivity),
    Real.mul_rpow (by positivity : 0 ≤ a ^ 4) (by positivity), abs_cube_of_fourth a,
    abs_of_nonneg ha₀, ← Real.rpow_natCast_mul (sub_nonneg.mpr hpq), sqrt_cube _ (sub_nonneg.mpr hpq),
    abs_cube_of_fourth]
  norm_num

variable (T : M ≃ₜ M) (μ : Measure M) [IsProbabilityMeasure μ] (f : M → ℝ)

omit [CompactSpace M] [IsProbabilityMeasure μ] in
private theorem integral_shifted_cube (hInv : MeasurePreserving T μ μ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ n ≥ 1, ∫ x, |birkhoffSum T f n x / Real.sqrt n| ^ 3 ∂μ ≤ C) (k j : ℕ) :
    ∫ x, |birkhoffSum T f k (T^[j] x)| ^ 3 ∂μ ≤ max C 0 * (Real.sqrt k) ^ 3 := by
  have hc : Continuous (fun x => |birkhoffSum T f k x| ^ 3) :=
    (by simpa using tight_continuous_birkhoffSum_iterate T.continuous hf k 0 :
      Continuous (fun x => birkhoffSum T f k x)).abs.pow 3
  rw [← integral_map (T.continuous.iterate j).measurable.aemeasurable hc.aestronglyMeasurable,
    (hInv.iterate j).map_eq]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := hC k hk
    simp_rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_pow, integral_div] at h
    have hden : 0 < (Real.sqrt k) ^ 3 := by positivity
    exact ((div_le_iff₀ hden).mp h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hden.le)

private theorem polygonal_increment_cube (hInv : MeasurePreserving T μ μ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ n ≥ 1, ∫ x, |birkhoffSum T f n x / Real.sqrt n| ^ 3 ∂μ ≤ C)
    (a : ℝ) (ha₀ : 0 ≤ a) (ha : ∀ x, |f x| ≤ a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ∀ s t : I, s ≤ t →
      ∫ x, |polygonal T f n x t - polygonal T f n x s| ^ 3 ∂μ ≤
        D * (Real.sqrt ((t : ℝ) - s)) ^ 3 := by
  let G : ℝ := (27 : ℝ) ^ (3 / 4 : ℝ)
  let A : ℝ := (2 : ℝ) ^ (3 / 4 : ℝ) * a ^ 3
  refine ⟨G * (A + max C 0), by positivity, fun n s t hst => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [polygonal] using (show 0 ≤ G * (A + max C 0) * (Real.sqrt ((t : ℝ) - s)) ^ 3 by positivity)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hst
  let p : ℝ := n * s
  let q : ℝ := n * t
  let k : ℕ := ⌊q⌋₊ - ⌈p⌉₊
  let j : ℕ := ⌈p⌉₊
  have hp : 0 ≤ p := mul_nonneg hn'.le s.2.1
  have hpq : p ≤ q := mul_le_mul_of_nonneg_left hst hn'.le
  have hqn : q ≤ n := mul_le_of_le_one_right hn'.le t.2.2
  have hDiff : q - p = n * ((t : ℝ) - s) := by dsimp [q, p]; ring
  have hk : (k : ℝ) ≤ q - p := by
    by_cases h : ⌈p⌉₊ ≤ ⌊q⌋₊
    · dsimp [k]
      rw [Nat.cast_sub h]
      linarith [Nat.floor_le (hp.trans hpq), Nat.le_ceil p]
    · have : k = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      simp [this, sub_nonneg.mpr hpq]
  have hb (x : M) :
      |tightPolyG T f n x q - tightPolyG T f n x p| ^ 3 ≤
        G * (A * (Real.sqrt (q - p)) ^ 3 + |birkhoffSum T f k (T^[j] x)| ^ 3) := by
    simpa only [G, A, mul_assoc, k, j] using pointwise_cube T f n x ha₀ ha hp hpq hqn
  have hc : Continuous (fun x => |birkhoffSum T f k (T^[j] x)| ^ 3) :=
    (tight_continuous_birkhoffSum_iterate T.continuous hf k j).abs.pow 3
  have hi : Integrable (fun x => |birkhoffSum T f k (T^[j] x)| ^ 3) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSqrt : (Real.sqrt (q - p)) ^ 3 =
      (Real.sqrt n) ^ 3 * (Real.sqrt ((t : ℝ) - s)) ^ 3 := by
    rw [hDiff, Real.sqrt_mul hn'.le, mul_pow]
  have hk' : (Real.sqrt k) ^ 3 ≤ (Real.sqrt (q - p)) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hk) _
  have hden : 0 < (Real.sqrt n) ^ 3 := by positivity
  simp_rw [polygonal_apply_eq_tightPolyG, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow, integral_div]
  rw [div_le_iff₀ hden]
  calc
    ∫ x, |tightPolyG T f n x q - tightPolyG T f n x p| ^ 3 ∂μ
      ≤ ∫ x, G * (A * (Real.sqrt (q - p)) ^ 3 + |birkhoffSum T f k (T^[j] x)| ^ 3) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
          (((integrable_const _).add hi).const_mul _) (Eventually.of_forall hb)
    _ = G * (A * (Real.sqrt (q - p)) ^ 3 + ∫ x, |birkhoffSum T f k (T^[j] x)| ^ 3 ∂μ) := by
      rw [integral_const_mul, integral_add (integrable_const _) hi, integral_const]
      simp
    _ ≤ G * (A * (Real.sqrt (q - p)) ^ 3 + max C 0 * (Real.sqrt (q - p)) ^ 3) := by
      exact mul_le_mul_of_nonneg_left (add_le_add_right
        ((integral_shifted_cube T μ f hInv hf C hC k j).trans
          (mul_le_mul_of_nonneg_left hk' (le_max_right _ _))) _) (by positivity)
    _ = G * (A + max C 0) * (Real.sqrt ((t : ℝ) - s)) ^ 3 * (Real.sqrt n) ^ 3 := by
      rw [hSqrt]
      ring

private theorem polygonal_compact (hInv : MeasurePreserving T μ μ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ n ≥ 1, ∫ x, |birkhoffSum T f n x / Real.sqrt n| ^ 3 ∂μ ≤ C)
    (a : ℝ) (ha₀ : 0 ≤ a) (ha : ∀ x, |f x| ≤ a) :
    IsCompact (closure (range fun n => law μ (polygonal T f n))) := by
  obtain ⟨D, _, hD⟩ := polygonal_increment_cube T μ f hInv hf C hC a ha₀ ha
  let L : ℝ := max D 1
  have hL : 1 ≤ L := le_max_right _ _
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hc n := continuous_polygonal T f T.continuous hf n
  apply isCompact_closure_of_isTightMeasureSet
  suffices hTight : IsTightMeasureSet (range fun n => μ.map (polygonal T f n)) by
    convert hTight using 1
    ext ν
    simp
  refine CitedProofs.Theorem_4_4 _ (fun t => L * t) (continuous_const.mul continuous_subtype_val)
    (fun _ _ h => mul_le_mul_of_nonneg_left h hL₀) (κ := 3) (θ := 3 / 2) (by norm_num) (by norm_num) ?_ ?_
  · have hi (n : ℕ) : (μ.map (polygonal T f n)).map (fun w => w 0) = Measure.dirac (0 : ℝ) := by
      rw [Measure.map_map (continuous_eval_const (0 : I)).measurable (hc n).measurable]
      have : ((fun w : PathSpace => w 0) ∘ polygonal T f n) = fun _ => (0 : ℝ) :=
        funext (polygonal_zero T f n)
      rw [this, Measure.map_const]
      simp
    simpa only [hi, range_const] using (isTightMeasureSet_singleton (μ := Measure.dirac (0 : ℝ)))
  · have forward (n : ℕ) (s t : I) (hst : s ≤ t) (l : ℝ) (hl : 0 < l) :
        (μ.map (polygonal T f n)) {w | l ≤ |w t - w s|} ≤
          ENNReal.ofReal (l ^ (-(3 : ℝ)) * |L * (t : ℝ) - L * s| ^ (3 / 2 : ℝ)) := by
      have hev : Continuous (fun w : PathSpace => |w t - w s|) :=
        ((continuous_eval_const t).sub (continuous_eval_const s)).abs
      have hmeas := (isClosed_le continuous_const hev : IsClosed {w : PathSpace | l ≤ |w t - w s|}).measurableSet
      rw [Measure.map_apply (hc n).measurable hmeas]
      have hset : polygonal T f n ⁻¹' {w : PathSpace | l ≤ |w t - w s|} =
          {x | l ^ 3 ≤ |polygonal T f n x t - polygonal T f n x s| ^ 3} := by
        ext x
        exact (pow_le_pow_iff_left₀ hl.le (abs_nonneg _) (by decide : (3 : ℕ) ≠ 0)).symm
      rw [hset, ← ofReal_measureReal]
      apply ENNReal.ofReal_le_ofReal
      have hcont : Continuous (fun x => |polygonal T f n x t - polygonal T f n x s| ^ 3) :=
        (hev.comp (hc n)).pow 3
      have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (f := fun x => |polygonal T f n x t - polygonal T f n x s| ^ 3)
        (Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) 3)
        (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (l ^ 3)
      have hd : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hst
      have hpow : l ^ (3 : ℝ) = l ^ (3 : ℕ) := by norm_num
      rw [Real.rpow_neg hl.le, hpow, ← mul_sub, abs_of_nonneg (mul_nonneg hL₀ hd),
        Real.mul_rpow hL₀ hd, ← sqrt_cube _ hd, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      have hLD : D ≤ L ^ (3 / 2 : ℝ) := by
        calc D ≤ L := le_max_left _ _
          _ = L ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ L ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      exact (by simpa only [mul_comm (l ^ 3)] using hmk : _ ≤ _)
        |>.trans ((hD n s t hst).trans (mul_le_mul_of_nonneg_right hLD (by positivity)))
    intro n s t l hl
    rcases le_total s t with h | h
    · exact forward n s t h l hl
    · simpa only [abs_sub_comm] using forward n t s h l hl

private theorem integral_birkhoffSum_zero (hInv : MeasurePreserving T μ μ) (hf : Continuous f)
    (hMean : ∫ x, f x ∂μ = 0) (n : ℕ) : ∫ x, birkhoffSum T f n x ∂μ = 0 := by
  unfold birkhoffSum
  have hi (i : ℕ) (_ : i ∈ Finset.range n) : Integrable (fun x => f (T^[i] x)) μ :=
    (hf.comp (T.continuous.iterate i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ hi]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hmp := hInv.iterate i
  rw [← integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable, hmp.map_eq, hMean]

/-- Theorem C for centered continuous observables with uniformly bounded third absolute moments
of the normalized sums and a limiting normalized variance. -/
theorem Remark_4_14
    (hInv : MeasurePreserving T μ μ) (hf : Continuous f) (hMean : ∫ x, f x ∂μ = 0)
    (hThird : ∃ C : ℝ, ∀ n ≥ 1, ∫ x, |birkhoffSum T f n x / Real.sqrt n| ^ 3 ∂μ ≤ C)
    {v : ℝ} (hVar : Tendsto (fun n : ℕ => ∫ x, (birkhoffSum T f n x / Real.sqrt n) ^ 2 ∂μ)
      atTop (𝓝 v)) :
    let W := polygonalZeroStart T f
    (Tendsto (fun m : ℕ => dBLProdSumSeparate (μ.map fun x => (W m (T.symm^[m] x), W m x))
      ((μ.map (W m)).prod (μ.map (W m)))) atTop (𝓝 0)) ↔
    (∃ Q : ProbabilityMeasure ZeroStartPath, IsBrownianLawZeroStart (Real.sqrt v) (Q : Measure ZeroStartPath) ∧
      Tendsto (fun n : ℕ => law μ (W n)) atTop (𝓝 Q)) := by
  dsimp only
  rw [tendsto_dBLProdSumSeparate_iff]
  have hZero := asymptoticIndependence_zeroStart_iff T μ f hf
  dsimp only at hZero
  rw [hZero, wip_zeroStart_iff_of_scale T μ f T.continuous hf]
  let W := polygonal T f
  let P (n : ℕ) := law μ (W n)
  let pair (m : ℕ) (x : M) := (W m (T.symm^[m] x), W m x)
  let J (m : ℕ) := law μ (pair m)
  have hc n : Continuous (W n) := continuous_polygonal T f T.continuous hf n
  have hp m : Measurable (pair m) :=
    ((hc m).measurable.comp (T.symm.continuous.measurable.iterate m)).prodMk (hc m).measurable
  have hMetric :
      (Tendsto (fun m => dBLProdSum (J m : Measure (PathSpace × PathSpace)) ((P m).prod (P m) : Measure (PathSpace × PathSpace))) atTop (𝓝 0)) ↔
        PathHalvesIndependent P J := by
    unfold PathHalvesIndependent
    constructor
    · intro h
      refine squeeze_zero (fun _ => dBL_nonneg _ _) (fun m => ?_) (by simpa using h.const_mul (2 : ℝ))
      exact (dBLNormOne_bounds _ _).2.trans
        (mul_le_mul_of_nonneg_left (dBLProdSum_bounds _ _).1 (by norm_num))
    · intro h
      refine squeeze_zero (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _) (fun m => ?_)
        (by simpa using h.const_mul (2 : ℝ))
      exact (dBLProdSum_bounds _ _).2.trans
        (mul_le_mul_of_nonneg_left (dBLNormOne_bounds _ _).1 (by norm_num))
  refine hMetric.trans (pathHalvesIndependent_iff_brownian P J ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · obtain ⟨C, hC⟩ := hThird
    obtain ⟨a, ha⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    exact polygonal_compact T μ f hInv hf C hC (max a 0) (le_max_right _ _)
      (fun x => (by simpa [Real.norm_eq_abs] using ha x (mem_univ x) : |f x| ≤ a).trans (le_max_left _ _))
  · intro n
    change ∀ᵐ w ∂(μ.map (W n)), w 0 = 0
    rw [ae_map_iff (hc n).measurable.aemeasurable
      (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet]
    exact Eventually.of_forall (polygonal_zero T f n)
  · intro m
    change ∀ᵐ z ∂(μ.map (pair m)), z.2 0 = 0
    have hclosed : IsClosed {z : PathSpace × PathSpace | z.2 0 = 0} :=
      isClosed_eq ((continuous_eval_const 0).comp continuous_snd) continuous_const
    rw [ae_map_iff (hp m).aemeasurable hclosed.measurableSet]
    exact Eventually.of_forall (polygonal_zero T f m)
  · intro m hm
    apply ProbabilityMeasure.toMeasure_injective
    change μ.map (W (2 * m)) = (μ.map (pair m)).map concat
    rw [Measure.map_map continuous_concat.measurable (hp m)]
    have heq : concat ∘ pair m = W (2 * m) ∘ T.symm^[m] :=
      funext fun x => (polygonal_double T f m hm x).symm
    have hmp : MeasurePreserving T.symm μ μ :=
      MeasurePreserving.symm T.toMeasurableEquiv hInv
    rw [heq, ← Measure.map_map (hc (2 * m)).measurable (hmp.iterate m).measurable,
      (hmp.iterate m).map_eq]
  · obtain ⟨a, ha⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    have ha' (x : M) : |f x| ≤ a := by simpa [Real.norm_eq_abs] using ha x (mem_univ x)
    have ht : Tendsto (fun n : ℕ => 2 * a / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ => dBL_nonneg _ _) ?_ ht
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    change dBL (μ.map (W (2 * (n / 2)))) (μ.map (W n)) ≤ _
    rw [dBL_comm]
    have hint : Integrable (fun x => dist (W n x) (W (2 * (n / 2)) x)) μ :=
      ((hc n).dist (hc (2 * (n / 2)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact (Lemma_2_2_c μ _ _ (hc n).measurable.aemeasurable (hc _).measurable.aemeasurable hint).trans
      (by simpa using integral_mono hint (integrable_const _) (polygonal_odd_dist T f n hn a ha'))
  · obtain ⟨C, hC⟩ := hThird
    refine ⟨max C 0, fun n => ?_⟩
    have he : Continuous (fun w : PathSpace => |w 1| ^ 3) := ident_continuous_eval_one.abs.pow 3
    change Integrable _ (μ.map (W n)) ∧ _
    constructor
    · rw [integrable_map_measure he.aestronglyMeasurable (hc n).measurable.aemeasurable]
      exact (he.comp (hc n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · change (∫ w : PathSpace, |w 1| ^ 3 ∂(μ.map (W n))) ≤ max C 0
      rw [integral_map (hc n).measurable.aemeasurable he.aestronglyMeasurable]
      simp only [W, polygonal_one]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact (hC n hn).trans (le_max_left _ _)
  · intro n
    change (∫ w : PathSpace, w 1 ∂(μ.map (W n))) = 0
    rw [integral_map (hc n).measurable.aemeasurable ident_continuous_eval_one.aestronglyMeasurable]
    simp only [W, polygonal_one, integral_div, integral_birkhoffSum_zero T μ f hInv hf hMean, zero_div]
  · exact ge_of_tendsto' hVar fun _ => integral_nonneg fun _ => sq_nonneg _
  · refine hVar.congr fun n => ?_
    change _ = ∫ w : PathSpace, (w 1) ^ 2 ∂(μ.map (W n))
    have he : Continuous (fun w : PathSpace => (w 1) ^ 2) := ident_continuous_eval_one.pow 2
    rw [integral_map (hc n).measurable.aemeasurable he.aestronglyMeasurable]
    simp only [W, polygonal_one]

end RenormalisationCLT
