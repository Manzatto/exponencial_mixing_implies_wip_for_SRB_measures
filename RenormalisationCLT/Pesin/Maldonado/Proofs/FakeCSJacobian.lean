import RenormalisationCLT.Pesin.Maldonado.ChartLemmas

/-! Summation of the projected Jacobian distortion along a fake centre-stable leaf. -/

open Set MeasureTheory Finset

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

private def jacobianMemory (q : ℝ) (d : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, q ^ (j - 1 - i) * d i

private theorem jacobianMemory_nonneg {q : ℝ} (hq : 0 ≤ q) {d : ℕ → ℝ}
    (hd : ∀ i, 0 ≤ d i) (j : ℕ) : 0 ≤ jacobianMemory q d j :=
  sum_nonneg fun i _ => mul_nonneg (pow_nonneg hq _) (hd i)

private theorem jacobianMemory_succ (q : ℝ) (d : ℕ → ℝ) (j : ℕ) :
    jacobianMemory q d (j + 1) = q * jacobianMemory q d j + d j := by
  unfold jacobianMemory
  rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hij := mem_range.mp hi
  have he : j - i = (j - 1 - i) + 1 := by omega
  rw [he, pow_succ']
  ring

private theorem sum_jacobianMemory_identity (q : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    (1 - q) * (∑ j ∈ range n, jacobianMemory q d j) + jacobianMemory q d n =
      ∑ j ∈ range n, d j := by
  induction n with
  | zero => simp [jacobianMemory]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, jacobianMemory_succ]
    linarith only [ih]

/-- The total memory term from the earlier slope evaluations is bounded by the
sum of the orbit errors times the geometric-series constant. -/
theorem sum_jacobianMemory_le {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) {d : ℕ → ℝ}
    (hd : ∀ i, 0 ≤ d i) (n : ℕ) :
    (∑ j ∈ range n, ∑ i ∈ range j, q ^ (j - 1 - i) * d i) ≤
      (∑ j ∈ range n, d j) / (1 - q) := by
  have h := sum_jacobianMemory_identity q d n
  have hn := jacobianMemory_nonneg hq hd n
  change (∑ j ∈ range n, jacobianMemory q d j) ≤ _
  rw [le_div_iff₀ (sub_pos.mpr hq'), mul_comm]
  linarith

/-- An exponentially increasing orbit separation gives the explicit geometric
error bound used in the proof of the holonomy Jacobian estimate. -/
theorem sum_orbitDistance_rpow_le {α c K r : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (n : ℕ) (s : ℕ → ℝ)
    (hs : ∀ j, 0 ≤ s j) (hDist : ∀ j < n, s j ≤ K * r * Real.exp (c * j)) :
    (∑ j ∈ range n, s j ^ α) ≤ (K * (r * Real.exp (c * n))) ^ α / (Real.exp (c * α) - 1) := by
  let q := Real.exp (c * α)
  have hq : 1 < q := Real.one_lt_exp_iff.mpr (mul_pos hc hα)
  have hpow (j : ℕ) : q ^ j = (Real.exp (c * (j : ℝ))) ^ α := by
    rw [← Real.exp_nat_mul, ← Real.exp_mul]
    congr 1
    ring
  rw [le_div_iff₀ (sub_pos.mpr hq)]
  change _ * (q - 1) ≤ _
  calc
    _ ≤ (∑ j ∈ range n, (K * r) ^ α * q ^ j) * (q - 1) := by
      apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hq.le)
      refine sum_le_sum fun j hj => (Real.rpow_le_rpow (hs j) (hDist j (mem_range.mp hj)) hα.le).trans_eq ?_
      rw [Real.mul_rpow (mul_nonneg hK hr) (Real.exp_pos _).le, hpow]
    _ = (K * r) ^ α * (q ^ n - 1) := by
      rw [← mul_sum, mul_assoc, geom_sum_mul]
    _ ≤ (K * r) ^ α * q ^ n :=
      mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Real.rpow_nonneg (mul_nonneg hK hr) _)
    _ = _ := by rw [hpow, ← Real.mul_rpow (mul_nonneg hK hr) (Real.exp_pos _).le, mul_assoc]

variable {M : Type*} [MetricSpace M] [MeasurableSpace M]

/-- A uniform log-distortion bound for two projected unstable Jacobians. The
first term comes from the separation of the points and the second from the
difference of their initial graph slopes. -/
theorem usefulJac_le_of_subexp_separation (lam : ℝ) (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Set.Ioo 0 δ₁, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), ∀ x ∈ C.reg, ∀ (z z' : Coord du ds) (n : ℕ)
      (L L' : Eu du →L[ℝ] Eu ds), ‖L‖ ≤ 1 → ‖L'‖ ≤ 1 →
      ∀ {K r c : ℝ}, 0 ≤ K → 0 ≤ r → 0 < c →
      (∀ j < n, ‖C.fwd x j z - C.fwd x j z'‖ ≤ K * r * Real.exp (c * j)) →
      let A := Real.exp (lam - δ) - δ
      let q := (Real.exp δ + 2 * δ) / A
      |Real.log (projJac (fderiv ℝ (C.fwd x n) z) L) -
        Real.log (projJac (fderiv ℝ (C.fwd x n) z') L')| ≤
          du / A * δ * ((1 + (2 * δ / A) / (1 - q)) *
            ((K * (r * Real.exp (c * n))) ^ C.α₂ / (Real.exp (c * C.α₂) - 1)) +
              ‖L - L'‖ / (1 - q)) := by
  obtain ⟨δ₁, hδ₁, hJac⟩ := useful_jac (M := M) lam hlam
  refine ⟨min δ₁ (min (lam / 2) (1 / 2)), by positivity, ?_⟩
  intro δ hδ T μ du ds C x hx z z' n L L' hL hL' K r c hK hr hc hDist
  have hδJac := hδ.2.trans_le (min_le_left _ _)
  have hδlam : δ < lam / 2 :=
    hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδhalf : δ < 1 / 2 :=
    hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let A := Real.exp (lam - δ) - δ
  let q := (Real.exp δ + 2 * δ) / A
  let b := ‖L - L'‖
  let d j := ‖C.fwd x j z - C.fwd x j z'‖ ^ C.α₂
  let B := (K * (r * Real.exp (c * n))) ^ C.α₂ / (Real.exp (c * C.α₂) - 1)
  have hA : 0 < A := by
    have he := Real.one_lt_exp_iff.mpr (show 0 < lam - δ by linarith)
    dsimp [A]
    linarith
  have hq : 0 ≤ q := div_nonneg (add_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) hδ.1.le)) hA.le
  obtain ⟨hq', hbnd⟩ := hJac δ ⟨hδ.1, hδJac⟩ T μ du ds C x hx z z' n L L' hL hL'
  have hq' : q < 1 := hq'
  have hd j : 0 ≤ d j := Real.rpow_nonneg (norm_nonneg _) _
  have hB : (∑ j ∈ range n, d j) ≤ B :=
    sum_orbitDistance_rpow_le C.α₂_pos hc hK hr n _ (fun _ => norm_nonneg _) hDist
  have hmem : (∑ j ∈ range n, jacobianMemory q d j) ≤ (∑ j ∈ range n, d j) / (1 - q) :=
    sum_jacobianMemory_le hq hq' hd n
  have hgeom : (∑ j ∈ range n, q ^ j) ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ (sub_pos.mpr hq'), geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hq _)
  change _ ≤ du / A * δ * ((1 + (2 * δ / A) / (1 - q)) * B + b / (1 - q))
  apply hbnd.trans
  change du / A * (∑ j ∈ range n, (δ * d j +
      δ * (q ^ j * b + (2 * δ / A) * jacobianMemory q d j))) ≤ _
  have hnonneg : 0 ≤ (du : ℝ) / A * δ := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hA.le) hδ.1.le
  have hm : 0 ≤ 2 * δ / A := div_nonneg (mul_nonneg (by norm_num) hδ.1.le) hA.le
  have hq0 : 0 < 1 - q := sub_pos.mpr hq'
  have hsum : (∑ j ∈ range n, (δ * d j +
      δ * (q ^ j * b + (2 * δ / A) * jacobianMemory q d j))) =
        δ * ((∑ j ∈ range n, d j) + (∑ j ∈ range n, q ^ j) * b +
          (2 * δ / A) * (∑ j ∈ range n, jacobianMemory q d j)) := by
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul]
    ring
  rw [hsum, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hnonneg
  calc
    _ ≤ B + (1 / (1 - q)) * b + (2 * δ / A) * (B / (1 - q)) :=
      add_le_add (add_le_add hB (mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left (hmem.trans (div_le_div_of_nonneg_right hB hq0.le)) hm)
    _ = _ := by ring

/-- The chart separation rate used to sum Jacobian distortion holds on any
model leaf when the terminal slope is bounded by the chart precision. -/
theorem norm_fwd_sub_le_of_small_terminal_slope (lam : ℝ) (hlam : 0 < lam) (K₀ : ℝ) :
    ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ (T : M ≃ₜ M) (μ : Measure M) (du ds : ℕ)
      (C : LyapunovCharts T μ lam δ du ds), C.K ≤ K₀ →
      ∀ F : CSGraphFoliation du ds, (∀ y b, ‖fderiv ℝ (F.Φ y) b‖ ≤ δ) →
      ∀ w ∈ C.reg, ∀ n, ∀ x y z : Coord du ds,
        y ∈ C.fakeLeaf w n F x → z ∈ C.fakeLeaf w n F x → ∀ k ≤ n,
        ‖C.fwd w k y - C.fwd w k z‖ ≤ Real.exp (Real.sqrt δ * k) * ‖y - z‖ := by
  obtain ⟨_, δ₁, _, hδ₁, hG⟩ := fakeLeaf_graph (M := M) lam hlam
  obtain ⟨δ₂, hδ₂, hSub⟩ := subexp_chart (M := M) lam hlam K₀
  refine ⟨min (min δ₁ δ₂) (min 1 (lam ^ 2)), by positivity, ?_⟩
  intro δ hδ T μ du ds C hK F hF w hw n x y z hy hz
  have hδG := hδ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδS := hδ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₁ := hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδLam := hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let q := Real.exp (-lam + Real.sqrt δ)
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [(Real.sqrt_lt' hlam).mpr hδLam])
  have hqδ : q * δ ≤ δ / (1 - q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq₁)).mpr
    calc
      _ ≤ q * δ * 1 := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hq₀.le hδ.1.le)
      _ ≤ δ := by rw [mul_one]; exact mul_le_of_le_one_left hδ.1.le hq₁.le
  have hGraph (v : M) (hv : v ∈ C.reg) (j : ℕ) (p : Coord du ds) :
      ∃ η : Eu ds → Eu du, ContDiff ℝ 1 η ∧ C.fakeLeaf v j F p = {z | z.1 = η z.2} ∧
        ∀ b, ‖fderiv ℝ η b‖ ≤ 2 * δ / (1 - q) + q ^ j * δ := by
    obtain ⟨η, hη, hEq, hSlope⟩ := hG δ ⟨hδ.1, hδG⟩ T μ du ds C v hv j F δ hδ₁.le hF p
    refine ⟨η, hη, hEq, fun b => ?_⟩
    simpa only [q, ← Real.exp_nat_mul, mul_comm (j : ℝ)] using hSlope b
  exact norm_fwd_sub_le_of_fakeLeaf C hw q hq₀ hq₁ hδ.1.le δ hδ.1.le hqδ F hGraph
    (fun v hv p q => (hSub δ ⟨hδ.1, hδS⟩ T μ du ds C hK v hv p q).2) hy hz

end RenormalisationCLT.Pesin.Maldonado
