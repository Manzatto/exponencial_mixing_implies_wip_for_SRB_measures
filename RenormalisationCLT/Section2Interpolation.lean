import RenormalisationCLT.Section2EM

/-! Quantitative interpolation of exponential mixing between Hölder exponents in `(0,1]`. -/

open Filter MeasureTheory Set
open scoped NNReal

noncomputable section

namespace RenormalisationCLT

private theorem exists_lipschitz_approx_holder {X : Type*} [PseudoMetricSpace X]
    {β A r : ℝ} {u : X → ℝ} (hβ : 0 < β) (hr : 0 < r) (hu : HolderNormLE β u A) :
    ∃ v : X → ℝ, LipschitzWith (Real.toNNReal (2 * A / r)) v ∧
      (∀ x, |v x| ≤ A) ∧ (∀ x, |u x - v x| ≤ A * r ^ β) := by
  obtain ⟨a, h, ha, hh, hsum, hu, hHol⟩ := hu
  have hA : 0 ≤ A := by linarith
  have haA : a ≤ A := by linarith
  have hhA : h ≤ A := by linarith
  let K := 2 * A / r
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let values (x : X) := range fun y : X => u y + K * dist x y
  let v (x : X) := sInf (values x)
  have hlower (x y : X) : -A ≤ u y + K * dist x y := by
    have hy := (abs_le.mp (hu y)).1
    linarith [mul_nonneg hK (dist_nonneg (x := x) (y := y))]
  have hbdd (x : X) : BddBelow (values x) := by
    refine ⟨-A, ?_⟩
    intro w hw
    obtain ⟨y, hy⟩ := hw
    exact hy ▸ hlower x y
  have hnon (x : X) : (values x).Nonempty := ⟨_, ⟨x, rfl⟩⟩
  have hvle (x y : X) : v x ≤ u y + K * dist x y := csInf_le (hbdd x) (mem_range_self y)
  have hle_u (x : X) : v x ≤ u x := by simpa using hvle x x
  have hLip (x y : X) : v x - K * dist x y ≤ v y := by
    apply le_csInf (hnon y)
    rintro _ ⟨z, rfl⟩
    have htriangle := mul_le_mul_of_nonneg_left (dist_triangle x y z) hK
    rw [mul_add] at htriangle
    linarith [hvle x z]
  refine ⟨v, LipschitzWith.of_dist_le_mul (fun x y => ?_), fun x => ?_, fun x => ?_⟩
  · rw [Real.coe_toNNReal _ hK, Real.dist_eq, abs_le]
    have hyx := hLip y x
    rw [dist_comm y x] at hyx
    exact ⟨by linarith, by linarith [hLip x y]⟩
  · refine abs_le.mpr ⟨le_csInf (hnon x) ?_,
      (hle_u x).trans ((abs_le.mp (hu x)).2.trans haA)⟩
    intro w hw
    obtain ⟨y, hy⟩ := hw
    exact hy ▸ hlower x y
  · rw [abs_of_nonneg (sub_nonneg.mpr (hle_u x))]
    refine sub_le_comm.mp (le_csInf (hnon x) ?_)
    rintro _ ⟨y, rfl⟩
    by_cases hd : dist x y ≤ r
    · have hxy : u x - u y ≤ A * r ^ β := calc
        _ ≤ |u x - u y| := le_abs_self _
        _ ≤ h * dist x y ^ β := hHol _ _
        _ ≤ A * r ^ β :=
          mul_le_mul hhA (Real.rpow_le_rpow dist_nonneg hd hβ.le)
            (Real.rpow_nonneg dist_nonneg _) hA
      linarith [mul_nonneg hK (dist_nonneg (x := x) (y := y))]
    · have hfar : 2 * A ≤ K * dist x y := by
        calc
          2 * A = K * r := (div_mul_cancel₀ _ hr.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hd) hK
      linarith [(abs_le.mp (hu x)).2, (abs_le.mp (hu y)).1,
        mul_nonneg hA (Real.rpow_nonneg hr.le β)]

private theorem abs_mul_sub_mul_le_of_bounds {a a' b b' A B e : ℝ}
    (hA : |a'| ≤ A) (hB : |b| ≤ B)
    (ha : |a - a'| ≤ A * e) (hb : |b - b'| ≤ B * e) :
    |a * b - a' * b'| ≤ 2 * (A * B * e) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  calc
    |a * b - a' * b'| = |(a - a') * b + a' * (b - b')| := by ring_nf
    _ ≤ |a - a'| * |b| + |a'| * |b - b'| := by
      simpa only [abs_mul] using abs_add_le ((a - a') * b) (a' * (b - b'))
    _ ≤ (A * e) * B + A * (B * e) :=
      add_le_add (mul_le_mul ha hB (abs_nonneg _) ((abs_nonneg _).trans ha))
        (mul_le_mul hA hb (abs_nonneg _) hA0)
    _ = _ := by ring

private theorem abs_integral_le_of_abs_le {M : Type*} [MeasurableSpace M]
    {μ : Measure M} [IsProbabilityMeasure μ] {f : M → ℝ} {A : ℝ}
    (h : ∀ x, |f x| ≤ A) : |∫ x, f x ∂μ| ≤ A := by
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := μ) (f := f)
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using h x))

/-- Uniform perturbations of two bounded observables control the change in
their covariance. -/
theorem covariance_error {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] {S : M → M} (hS : Measurable S)
    {g g' h h' : M → ℝ} {A B e : ℝ}
    (hgm : Measurable g) (hg'm : Measurable g') (hhm : Measurable h) (hh'm : Measurable h')
    (hg : ∀ x, |g x| ≤ A) (hg' : ∀ x, |g' x| ≤ A)
    (hh : ∀ x, |h x| ≤ B) (hh' : ∀ x, |h' x| ≤ B)
    (heg : ∀ x, |g x - g' x| ≤ A * e) (heh : ∀ x, |h x - h' x| ≤ B * e) :
    |((∫ x, g x * h (S x) ∂μ) - (∫ x, g x ∂μ) * (∫ x, h x ∂μ)) -
      ((∫ x, g' x * h' (S x) ∂μ) - (∫ x, g' x ∂μ) * (∫ x, h' x ∂μ))| ≤
      4 * (A * B * e) := by
  have intBound {f : M → ℝ} {C : ℝ} (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) :
      Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have hpint {f k : M → ℝ} {C D : ℝ} (hf : Measurable f) (hk : Measurable k)
      (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |k x| ≤ D) :
      Integrable (fun x => f x * k (S x)) μ := by
    refine intBound (C := C * D) (hf.mul (hk.comp hS)) fun x => ?_
    rw [abs_mul]
    exact mul_le_mul (hC x) (hD (S x)) (abs_nonneg _) ((abs_nonneg _).trans (hC x))
  have hmean {f f' : M → ℝ} {C : ℝ} (hfm : Measurable f) (hf'm : Measurable f')
      (hf : ∀ x, |f x| ≤ C) (hf' : ∀ x, |f' x| ≤ C) (hdf : ∀ x, |f x - f' x| ≤ C * e) :
      |(∫ x, f x ∂μ) - ∫ x, f' x ∂μ| ≤ C * e := by
    rw [← integral_sub (intBound hfm hf) (intBound hf'm hf')]
    exact abs_integral_le_of_abs_le hdf
  have hmeanProd :
      |(∫ x, g x ∂μ) * (∫ x, h x ∂μ) - (∫ x, g' x ∂μ) * (∫ x, h' x ∂μ)| ≤
        2 * (A * B * e) :=
    abs_mul_sub_mul_le_of_bounds (abs_integral_le_of_abs_le hg') (abs_integral_le_of_abs_le hh)
      (hmean hgm hg'm hg hg' heg) (hmean hhm hh'm hh hh' heh)
  have hProd :
      |(∫ x, g x * h (S x) ∂μ) - ∫ x, g' x * h' (S x) ∂μ| ≤ 2 * (A * B * e) := by
    rw [← integral_sub (hpint hgm hhm hg hh) (hpint hg'm hh'm hg' hh')]
    exact abs_integral_le_of_abs_le fun x =>
      abs_mul_sub_mul_le_of_bounds (hg' x) (hh (S x)) (heg x) (heh (S x))
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

/-- Lemma 2.5 for Hölder exponents in `(0,1]`. Lipschitz envelopes at scale
`exp (-c * n / 4)` balance the approximation error and the exponential mixing bound. -/
theorem ExpMixing.holder_interpolate {M : Type*} [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {α β : ℝ} {T : M → M} {μ : Measure M}
    [IsProbabilityMeasure μ] (hT : Measurable T) (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hmix : ExpMixing α T μ) :
    ExpMixing β T μ := by
  obtain ⟨C, c, hc, hC⟩ := hmix
  refine ⟨9 * max C 0 + 4, c * β / 4, by positivity, ?_⟩
  intro g h A B hg hh n hn
  have holder_nonneg {u : M → ℝ} {D : ℝ} (hu : HolderNormLE β u D) : 0 ≤ D := by
    obtain ⟨a, b, ha, hb, hab, _, _⟩ := hu
    linarith
  have hA := holder_nonneg hg
  have hB := holder_nonneg hh
  let r := Real.exp (-c * (n : ℝ) / 4)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_nonneg hc.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      (by norm_num))
  obtain ⟨g', hg'Lip, hg'Bound, hg'Err⟩ := exists_lipschitz_approx_holder hβ hr hg
  obtain ⟨h', hh'Lip, hh'Bound, hh'Err⟩ := exists_lipschitz_approx_holder hβ hr hh
  have holder_bound {u : M → ℝ} {D : ℝ} (hu : HolderNormLE β u D) (x : M) : |u x| ≤ D := by
    obtain ⟨a, b, _, hb, hab, hu, _⟩ := hu
    exact (hu x).trans (by linarith)
  have herror := covariance_error μ (hT.iterate n)
    (isHolder_continuous hβ ⟨A, hg⟩).measurable hg'Lip.continuous.measurable
    (isHolder_continuous hβ ⟨B, hh⟩).measurable hh'Lip.continuous.measurable
    (holder_bound hg) hg'Bound (holder_bound hh) hh'Bound hg'Err hh'Err
  have hreg := hC.lipschitz hα hα1 hA hB hg'Bound hh'Bound hg'Lip hh'Lip hn
  have hsize {D : ℝ} (hD : 0 ≤ D) : D + max (2 * D / r) (2 * D) ≤ 3 * D / r := by
    have hD_le : D ≤ D / r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hD hr1)
    have h2D_le : 2 * D ≤ 2 * D / r :=
      (le_div_iff₀ hr).mpr (mul_le_of_le_one_right (by positivity) hr1)
    rw [max_eq_left h2D_le]
    rw [show 3 * D / r = 2 * D / r + D / r by ring]
    linarith
  rw [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * A / r),
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * B / r)] at hreg
  have hrpow : r ^ β = Real.exp (-(c * β / 4) * n) := by
    rw [show r = Real.exp (-c * (n : ℝ) / 4) from rfl, ← Real.exp_mul]
    congr 1
    ring
  have hrate : Real.exp (-c * (n : ℝ)) * (3 * A / r) * (3 * B / r) ≤
      9 * (A * B * r ^ β) := by
    have hexp : Real.exp (-c * (n : ℝ)) = Real.exp (-c * (n : ℝ) / 2) * r * r := by
      dsimp [r]
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hexp, show Real.exp (-c * (n : ℝ) / 2) * r * r * (3 * A / r) * (3 * B / r) =
        9 * (A * B * Real.exp (-c * n / 2)) by field_simp [hr.ne']; ring, hrpow]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (mul_nonneg hA hB)
    have hcn : 0 ≤ c * (n : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hβ1 hcn]
  have hreg' : |(∫ x, g' x * h' (T^[n] x) ∂μ) -
      (∫ x, g' x ∂μ) * (∫ x, h' x ∂μ)| ≤ 9 * max C 0 * (A * B * r ^ β) := by
    refine hreg.trans ?_
    calc
      _ ≤ max C 0 * (Real.exp (-c * (n : ℝ)) * (3 * A / r) * (3 * B / r)) := by
        rw [← mul_assoc, ← mul_assoc]
        gcongr
        · exact le_max_left _ _
        · exact hsize hA
        · exact hsize hB
      _ ≤ _ := by
        rw [show 9 * max C 0 * (A * B * r ^ β) = max C 0 * (9 * (A * B * r ^ β)) by ring]
        exact mul_le_mul_of_nonneg_left hrate (le_max_right _ _)
  let U : ℝ := (∫ x, g x * h (T^[n] x) ∂μ) - (∫ x, g x ∂μ) * (∫ x, h x ∂μ)
  let V : ℝ := (∫ x, g' x * h' (T^[n] x) ∂μ) - (∫ x, g' x ∂μ) * (∫ x, h' x ∂μ)
  change |U| ≤ _
  calc
    |U| ≤ |U - V| + |V| := by simpa only [sub_add_cancel] using abs_add_le (U - V) V
    _ ≤ 4 * (A * B * r ^ β) + 9 * max C 0 * (A * B * r ^ β) := add_le_add herror hreg'
    _ = _ := by rw [hrpow]; ring

end RenormalisationCLT
