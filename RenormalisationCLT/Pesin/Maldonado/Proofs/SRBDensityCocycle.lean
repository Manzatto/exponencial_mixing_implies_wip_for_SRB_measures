import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityDynamics
import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityAux

/-!
# Backward Jacobian weights

The logarithmic distortion gives a convergent backward sum. Its exponential
multiplies under a change of base point and obeys the one-step Jacobian rule.
Weighted reference measures on two successive plaques therefore agree after
transport and renormalization. This is the reference-measure construction of
Ledrappier–Young, Part I, §6.1.
-/

open Filter Function MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {X : Type*}

/-- The difference of the log Jacobians at a pair of backward iterates. -/
def backwardLogJacTerm (g : X → X) (φ : X → ℝ) (x y : X) (n : ℕ) : ℝ :=
  φ (g^[n + 1] x) - φ (g^[n + 1] y)

/-- The backward Jacobian ratio used as a plaque density before normalization. -/
def backwardJacWeight (g : X → X) (φ : X → ℝ) (x y : X) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑' n, backwardLogJacTerm g φ x y n))

theorem measurable_backwardJacWeight [MeasurableSpace X] {g : X → X} (hg : Measurable g) {φ : X → ℝ}
    (hφ : Measurable φ) (x : X) : Measurable (backwardJacWeight g φ x) :=
  (ENNReal.measurable_ofReal.comp Real.continuous_exp.measurable).comp
    (Measurable.tsum fun n => measurable_const.sub (hφ.comp (hg.iterate (n + 1))))

theorem backwardJacWeight_ne_zero (g : X → X) (φ : X → ℝ) (x y : X) :
    backwardJacWeight g φ x y ≠ 0 := by
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

theorem backwardJacWeight_ne_top (g : X → X) (φ : X → ℝ) (x y : X) :
    backwardJacWeight g φ x y ≠ ∞ :=
  ENNReal.ofReal_ne_top

@[simp]
theorem backwardJacWeight_self (g : X → X) (φ : X → ℝ) (x : X) :
    backwardJacWeight g φ x x = 1 := by
  simp [backwardJacWeight, backwardLogJacTerm]

/-- The Jacobian weight on the same plaque is independent of base point up to
multiplication by a constant. -/
theorem backwardJacWeight_mul {g : X → X} {φ : X → ℝ} {x y z : X}
    (hxy : Summable (backwardLogJacTerm g φ x y)) (hyz : Summable (backwardLogJacTerm g φ y z)) :
    backwardJacWeight g φ x y * backwardJacWeight g φ y z = backwardJacWeight g φ x z := by
  have heq : (fun n => backwardLogJacTerm g φ x y n + backwardLogJacTerm g φ y z n) =
      backwardLogJacTerm g φ x z := by
    funext n
    simp only [backwardLogJacTerm]
    ring
  rw [backwardJacWeight, backwardJacWeight, backwardJacWeight,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← hxy.tsum_add hyz, heq]

/-- The exponential distortion bound gives the summability and the two-sided
bounds needed to normalize the reference measure of a plaque. -/
theorem backwardJacWeight_comparison {g : X → X} {φ : X → ℝ} {x y : X} {K ζ D : ℝ}
    (hζ : 0 < ζ)
    (h : ∀ n : ℕ, |backwardLogJacTerm g φ x y n| ≤ K * Real.exp (-ζ * n) * D) :
    let B := K * D / (1 - Real.exp (-ζ))
    Summable (backwardLogJacTerm g φ x y) ∧
      ENNReal.ofReal (Real.exp (-B)) ≤ backwardJacWeight g φ x y ∧
      backwardJacWeight g φ x y ≤ ENNReal.ofReal (Real.exp B) := by
  obtain ⟨hs, hb⟩ := summable_abs_tsum_le_of_geom hζ h
  obtain ⟨hlo, hhi⟩ := abs_le.mp hb
  exact ⟨hs, ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hlo),
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hhi)⟩

set_option maxHeartbeats 500000 in
/-- A forward step inserts the present one-step Jacobian ratio into the
backward product. -/
theorem backwardJacWeight_step [MeasurableSpace X] (e : X ≃ᵐ X) (φ : X → ℝ) (x y : X)
    (hxy : Summable (backwardLogJacTerm e.symm φ x y)) :
    backwardJacWeight e.symm φ (e x) (e y) =
      ENNReal.ofReal (Real.exp (φ x - φ y)) * backwardJacWeight e.symm φ x y := by
  have hshift (n : ℕ) : (⇑e.symm)^[n + 1] (e x) = (⇑e.symm)^[n] x := by
    rw [Function.iterate_succ_apply, e.symm_apply_apply]
  have hshift' (n : ℕ) : (⇑e.symm)^[n + 1] (e y) = (⇑e.symm)^[n] y := by
    rw [Function.iterate_succ_apply, e.symm_apply_apply]
  have ht : (fun n => backwardLogJacTerm e.symm φ (e x) (e y) (n + 1)) =
      backwardLogJacTerm e.symm φ x y := by
    funext n
    simp only [backwardLogJacTerm, hshift, hshift']
  have hsum : Summable (fun n => backwardLogJacTerm e.symm φ (e x) (e y) (n + 1)) :=
    ht.symm ▸ hxy
  have h0 : backwardLogJacTerm e.symm φ (e x) (e y) 0 = φ x - φ y := by
    simp only [backwardLogJacTerm, hshift, hshift', Function.iterate_zero_apply]
  rw [backwardJacWeight, tsum_eq_zero_add' hsum, h0, ht, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  rfl

/-- The canonical densities computed on successive plaques differ after
pushforward only by the Jacobian at the base point. -/
theorem map_withDensity_backwardJacWeight [MeasurableSpace X] (e : X ≃ᵐ X) {φ : X → ℝ}
    (hφ : Measurable φ) (x : X) (m m' : Measure X)
    (hpush : (m.withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e = m')
    (hs : ∀ᵐ y ∂m, Summable (backwardLogJacTerm e.symm φ x y)) :
    (m.withDensity (backwardJacWeight e.symm φ x)).map e =
      ENNReal.ofReal (Real.exp (-φ x)) •
        m'.withDensity (backwardJacWeight e.symm φ (e x)) := by
  have hJac : Measurable (fun y => ENNReal.ofReal (Real.exp (φ y))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hφ)
  have hmeas := measurable_backwardJacWeight e.symm.measurable hφ x
  have hpos : ∀ᵐ y ∂m, ENNReal.ofReal (Real.exp (φ y)) ≠ 0 ∧
      ENNReal.ofReal (Real.exp (φ y)) ≠ ∞ :=
    Eventually.of_forall fun _ => ⟨(ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne',
      ENNReal.ofReal_ne_top⟩
  have h' : ∀ᵐ y ∂m', Summable (backwardLogJacTerm e.symm φ x (e.symm y)) := by
    rw [← hpush]
    have hback : ∀ᵐ y ∂(m.withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))),
        Summable (backwardLogJacTerm e.symm φ x (e.symm (e y))) := by
      have hM : m.withDensity (fun y => ENNReal.ofReal (Real.exp (φ y))) ≪ m :=
        withDensity_absolutelyContinuous m _
      have hE : ∀ᵐ y ∂(m.withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))),
          Summable (backwardLogJacTerm e.symm φ x y) := hM.ae_le hs
      filter_upwards [hE] with y hy
      simpa only [e.symm_apply_apply] using hy
    exact e.measurableEmbedding.ae_map_iff.mpr hback
  rw [map_withDensity_div_jacobian e m m' hJac hmeas hpos hpush,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  filter_upwards [h'] with y hy
  have ht := backwardJacWeight_step e φ x (e.symm y) hy
  rw [e.apply_symm_apply] at ht
  change _ = ENNReal.ofReal (Real.exp (-φ x)) * backwardJacWeight e.symm φ (e x) y
  rw [ht, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show -φ x + (φ x - φ (e.symm y)) = -φ (e.symm y) by ring, Real.exp_neg]
  rw [ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

/-- Iterated change of variables transports the canonical weight up to the
product of the Jacobians at the orbit of the base point. -/
theorem map_withDensity_backwardJacWeight_iterate [MeasurableSpace X] (e : X ≃ᵐ X)
    {φ : X → ℝ} (hφ : Measurable φ) (x : X) (m : ℕ → Measure X) (n : ℕ)
    (hpush : ∀ i < n, ((m i).withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e =
      m (i + 1))
    (hs : ∀ i < n, ∀ᵐ y ∂m i,
      Summable (backwardLogJacTerm e.symm φ ((⇑e)^[i] x) y)) :
    ((m 0).withDensity (backwardJacWeight e.symm φ x)).map ((⇑e)^[n]) =
      ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range n, -φ ((⇑e)^[i] x))) •
        (m n).withDensity (backwardJacWeight e.symm φ ((⇑e)^[n] x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := hpush n (Nat.lt_succ_self n)
    have hsum := hs n (Nat.lt_succ_self n)
    have ih' := ih
      (fun i hi => hpush i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      (fun i hi => hs i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    have hmap : ((m n).withDensity (backwardJacWeight e.symm φ ((⇑e)^[n] x))).map e =
        ENNReal.ofReal (Real.exp (-φ ((⇑e)^[n] x))) •
          (m (n + 1)).withDensity (backwardJacWeight e.symm φ (e ((⇑e)^[n] x))) :=
      map_withDensity_backwardJacWeight e hφ ((⇑e)^[n] x) (m n) (m (n + 1)) hp hsum
    rw [Function.iterate_succ', ← Measure.map_map e.measurable (e.measurable.iterate n), ih',
      Measure.map_smul _ e.measurable.aemeasurable, hmap, smul_smul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_range_succ]
    rfl

/-- Normalize a finite nonzero reference measure by its mass. The formula is
also defined for measures of mass zero or infinity. -/
def normalizeReference [MeasurableSpace X] (m : Measure X) : Measure X :=
  (m Set.univ)⁻¹ • m

/-- Normalization commutes with measurable pushforward. -/
theorem map_normalizeReference [MeasurableSpace X] {f : X → X} (hf : Measurable f) (m : Measure X) :
    (normalizeReference m).map f = normalizeReference (m.map f) := by
  unfold normalizeReference
  rw [Measure.map_smul _ hf.aemeasurable, Measure.map_apply hf MeasurableSet.univ,
    Set.preimage_univ]

/-- A positive finite scalar cancels on normalization. -/
theorem normalizeReference_smul [MeasurableSpace X] (m : Measure X) {c : ℝ≥0∞}
    (hc : c ≠ 0) (hct : c ≠ ∞) :
    normalizeReference (c • m) = normalizeReference m := by
  unfold normalizeReference
  rw [_root_.smul_apply, smul_eq_mul, ENNReal.mul_inv (Or.inl hc) (Or.inl hct), smul_smul,
    mul_right_comm, ENNReal.inv_mul_cancel hc hct, one_mul]

/-- Multiplying a reference measure by a positive finite scalar does not change
any of its normalized restrictions. -/
theorem normalizeReference_restrict_smul [MeasurableSpace X] (m : Measure X) (S : Set X)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hct : c ≠ ∞) :
    normalizeReference ((c • m).restrict S) = normalizeReference (m.restrict S) := by
  rw [Measure.restrict_smul, normalizeReference_smul _ hc hct]

/-- The normalized canonical reference conditionals are transported exactly over
a finite orbit segment whenever the underlying leaf volumes transform with
the appropriate Jacobians. -/
theorem map_normalizeReference_backwardJacWeight_iterate [MeasurableSpace X] (e : X ≃ᵐ X)
    {φ : X → ℝ} (hφ : Measurable φ) (x : X) (m : ℕ → Measure X) (n : ℕ)
    (hpush : ∀ i < n, ((m i).withDensity (fun y => ENNReal.ofReal (Real.exp (φ y)))).map e =
      m (i + 1))
    (hs : ∀ i < n, ∀ᵐ y ∂m i, Summable (backwardLogJacTerm e.symm φ ((⇑e)^[i] x) y)) :
    (normalizeReference ((m 0).withDensity (backwardJacWeight e.symm φ x))).map ((⇑e)^[n]) =
      normalizeReference ((m n).withDensity (backwardJacWeight e.symm φ ((⇑e)^[n] x))) := by
  rw [map_normalizeReference (e.measurable.iterate n),
    map_withDensity_backwardJacWeight_iterate e hφ x m n hpush hs,
    normalizeReference_smul _ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
