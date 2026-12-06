import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSSelection
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSHolonomy
import RenormalisationCLT.Pesin.Maldonado.Proofs.HolonomyJacBoundOn

/-! The ordinary vertical leaves used in (P8) for the source strip. -/

open Set Metric MeasureTheory
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ}
  {C : LyapunovCharts T μ lam δ du ds} {τ η D γ l r ξ : ℝ} {B : BoxFamily M du ds}

/-- Ordinary vertical leaves in one box, indexed by all the points in the box. -/
def ordinaryVerticals (B : BoxFamily M du ds) (C : LyapunovCharts T μ lam δ du ds)
    (ξ r : ℝ) (j : Fin B.N) : Set (Set M) := B.vertLeaf C ξ r j '' B.box C ξ r j

/-- Reading a point of the box in the chart defining it recovers box coordinates. -/
theorem symm_mem_hat_of_mem_box (hB : IsGoodBoxFamily C τ η D γ l r ξ B)
    {j : Fin B.N} {y : M} (hy : y ∈ B.box C ξ r j) :
    (C.chart (B.z j)).symm y ∈ B.hat ξ r j := by
  obtain ⟨q, hq, rfl⟩ := hy
  rw [(C.chart (B.z j)).left_inv
    (C.ball_subset_source _ (hB.center_mem j).1 (hB.hat_subset j hq))]
  exact hq

/-- The ordinary leaf in chart coordinates is the graph of a constant over
the full centre-stable coordinate cube. -/
theorem inChart_vertLeaf_eq_vGraph (hB : IsGoodBoxFamily C τ η D γ l r ξ B)
    {j : Fin B.N} {y : M} (hy : y ∈ B.box C ξ r j) :
    (C.chart (B.z j)).symm '' B.vertLeaf C ξ r j y =
      vGraph (B.c j) r (fun _ => ((C.chart (B.z j)).symm y).1) := by
  let f := C.chart (B.z j)
  have hY := symm_mem_hat_of_mem_box hB hy
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(symm_mem_hat_of_mem_box hB hw.2.1).2, hw.2.2⟩
  · intro hp
    have hpB : p ∈ B.hat ξ r j := ⟨hp.2.symm ▸ hY.1, hp.1⟩
    have hInv := f.left_inv (C.ball_subset_source _ (hB.center_mem j).1 (hB.hat_subset j hpB))
    refine ⟨f p, ⟨hy, ⟨p, hpB, rfl⟩, ?_⟩, hInv⟩
    change (f.symm (f p)).1 = _
    rw [hInv]
    exact hp.2

/-- The ordinary vertical family meets the geometric hypotheses of (P8). -/
theorem ordinaryVerticals_admissible (hB : IsGoodBoxFamily C τ η D γ l r ξ B)
    (hη : 0 ≤ η) (A : ℝ) (j : Fin B.N) :
    (∀ L ∈ B.ordinaryVerticals C ξ r j, L ⊆ B.box C ξ r j ∧
      IsMostlyVertical γ 1 (B.c j) ξ r ((C.chart (B.z j)).symm '' L)) ∧
    HolonomyJacBound (B.inChart C j (B.ordinaryVerticals C ξ r j)) γ A η (B.c j) ξ r := by
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨fun _ hw => hw.2.1, fun _ => ((C.chart (B.z j)).symm y).1, ?_,
      fun _ _ => (symm_mem_hat_of_mem_box hB hy).1, inChart_vertLeaf_eq_vGraph hB hy⟩
    refine ⟨contDiff_const, ?_, ?_⟩
    · intro a
      simpa only [fderiv_const_apply, norm_zero] using (zero_le_one : (0 : ℝ) ≤ 1)
    · intro a b
      simpa only [fderiv_const_apply, sub_zero, norm_zero, one_mul] using
        Real.rpow_nonneg (norm_nonneg (a - b)) γ
  · apply holonomyJacBound_of_vertical hη
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ p hp q hq
    change p ∈ (C.chart (B.z j)).symm '' B.vertLeaf C ξ r j y at hp
    change q ∈ (C.chart (B.z j)).symm '' B.vertLeaf C ξ r j y at hq
    rw [inChart_vertLeaf_eq_vGraph hB hy] at hp hq
    exact hp.2.trans hq.2.symm

/-- The ordinary verticals form a disjoint family. -/
theorem ordinaryVerticals_pairwiseDisjoint (j : Fin B.N) :
    (B.ordinaryVerticals C ξ r j).PairwiseDisjoint id := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  refine Set.disjoint_left.mpr ?_
  intro z hzx hzy
  have hLabel := hzx.2.2.symm.trans hzy.2.2
  apply hne
  ext p
  exact ⟨fun hp => ⟨hy, hp.2.1, hp.2.2.trans hLabel⟩,
    fun hp => ⟨hx, hp.2.1, hp.2.2.trans hLabel.symm⟩⟩

/-- Ordinary vertical holonomy preserves the unstable coordinate on any smooth
transversals. -/
theorem ordinaryVerticals_holonomyJacBoundOn (hB : IsGoodBoxFamily C τ η D γ l r ξ B)
    {η' : ℝ} (hη' : 0 ≤ η') (A : ℝ) (j : Fin B.N) :
    HolonomyJacBoundOn (B.inChart C j (B.ordinaryVerticals C ξ r j)) A η' (B.c j) ξ r := by
  intro _ _ _ _ _ _ _
  apply holonomyJacClose_of_vertical hη'
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ p hp q hq
  change p ∈ (C.chart (B.z j)).symm '' B.vertLeaf C ξ r j y at hp
  change q ∈ (C.chart (B.z j)).symm '' B.vertLeaf C ξ r j y at hq
  rw [inChart_vertLeaf_eq_vGraph hB hy] at hp hq
  exact hp.2.trans hq.2.symm

/-- Within the box, membership of the source core is decided by the unstable coordinate. -/
theorem mem_horizontalCoreBox_iff (hB : IsGoodBoxFamily C τ η D γ l r ξ B)
    (hξ : 0 ≤ ξ) {σ : ℝ} (hσ : 0 ≤ σ) {j : Fin B.N} {y : M} (hy : y ∈ B.box C ξ r j) :
    y ∈ B.horizontalCoreBox C ξ r σ j ↔
      ((C.chart (B.z j)).symm y).1 ∈ chartCube (B.c j).1 ((1 - σ) * ξ) := by
  let f := C.chart (B.z j)
  have hSrc : B.hat ξ r j ⊆ f.source :=
    (hB.hat_subset j).trans (C.ball_subset_source _ (hB.center_mem j).1)
  have hSmall : B.hat ((1 - σ) * ξ) r j ⊆ B.hat ξ r j :=
    prod_mono_left (chartCube_mono _ (mul_le_of_le_one_left hξ (by linarith)))
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [f.left_inv (hSrc (hSmall hp))]
    exact hp.1
  · intro h
    have hY : y ∈ f.target := by
      obtain ⟨p, hp, rfl⟩ := hy
      exact f.map_source (hSrc hp)
    exact ⟨f.symm y, ⟨h, (symm_mem_hat_of_mem_box hB hy).2⟩, f.right_inv hY⟩

/-- The complement of the source core inside the box is saturated by
the ordinary vertical leaves, as required by (P8). -/
theorem stripe_is_saturated_by_ordinaryVerticals
    (hB : IsGoodBoxFamily C τ η D γ l r ξ B) (hξ : 0 ≤ ξ) {σ : ℝ} (hσ : 0 ≤ σ) (j : Fin B.N) :
    ∃ 𝓛' ⊆ B.ordinaryVerticals C ξ r j,
      B.box C ξ r j \ B.horizontalCoreBox C ξ r σ j = ⋃₀ 𝓛' := by
  let S := B.box C ξ r j \ B.horizontalCoreBox C ξ r σ j
  refine ⟨B.vertLeaf C ξ r j '' S, image_mono sdiff_subset, ?_⟩
  ext y
  constructor
  · intro hy
    exact mem_sUnion.mpr ⟨B.vertLeaf C ξ r j y, ⟨y, hy, rfl⟩, ⟨hy.1, hy.1, rfl⟩⟩
  · intro hy
    obtain ⟨_, ⟨z, hz, rfl⟩, hVert⟩ := mem_sUnion.mp hy
    refine ⟨hVert.2.1, fun hInner => hz.2 ?_⟩
    apply (mem_horizontalCoreBox_iff hB hξ hσ hz.1).mpr
    rw [← hVert.2.2]
    exact (mem_horizontalCoreBox_iff hB hξ hσ hVert.2.1).mp hInner

/-- The two comparisons from (P8), on one typical plaque of the box, transfer
the relative Hausdorff size of the strip to its relative SRB mass. -/
theorem measureReal_stripe_le_of_approxMul [BorelSpace M] [IsFiniteMeasure μ]
    (j : Fin B.N) (σ : ℝ) (hη : 0 ≤ η) (ν : Measure M) {v : ℝ} (hv : 0 ≤ v)
    (hProduct : let S := B.box C ξ r j \ B.horizontalCoreBox C ξ r σ j
      let P := B.plaqueUnion C ξ r l τ j
      ApproxMul (1 + η) (μ (S ∩ P) / μ P) (ν S))
    (hVolume : let S := B.box C ξ r j \ B.horizontalCoreBox C ξ r σ j
      ApproxMul (1 + η) (μH[(du + ds : ℕ)] S / μH[(du + ds : ℕ)] (B.box C ξ r j)) (ν S))
    (hVolBound : μH[(du + ds : ℕ)] (B.box C ξ r j \ B.horizontalCoreBox C ξ r σ j) /
        μH[(du + ds : ℕ)] (B.box C ξ r j) ≤ ENNReal.ofReal v) :
    μ.real (B.plaqueUnion C ξ r l τ j \ B.horizontalCoreBox C ξ r σ j) ≤
      (1 + η) ^ 2 * v * μ.real (B.plaqueUnion C ξ r l τ j) := by
  let A := B.box C ξ r j
  let R := B.horizontalCoreBox C ξ r σ j
  let P := B.plaqueUnion C ξ r l τ j
  have hEq : (A \ R) ∩ P = P \ R := by
    ext x
    exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨plaqueUnion_subset_box j hx.1, hx.2⟩, hx.1⟩⟩
  have hFactor : 0 ≤ 1 + η := by positivity
  have hBound : μ ((A \ R) ∩ P) / μ P ≤ ENNReal.ofReal ((1 + η) ^ 2 * v) := by
    calc
      _ ≤ ENNReal.ofReal (1 + η) * ν (A \ R) := hProduct.1
      _ ≤ ENNReal.ofReal (1 + η) * (ENNReal.ofReal (1 + η) *
          (μH[(du + ds : ℕ)] (A \ R) / μH[(du + ds : ℕ)] A)) :=
        mul_le_mul_of_nonneg_left hVolume.2 bot_le
      _ ≤ ENNReal.ofReal (1 + η) * (ENNReal.ofReal (1 + η) * ENNReal.ofReal v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVolBound bot_le) bot_le
      _ = _ := by
        rw [pow_two, ENNReal.ofReal_mul (mul_nonneg hFactor hFactor), ENNReal.ofReal_mul hFactor, mul_assoc]
  by_cases h0 : μ P = 0
  · have hLoss : μ (P \ R) = 0 := measure_mono_null sdiff_subset h0
    change μ.real (P \ R) ≤ (1 + η) ^ 2 * v * μ.real P
    simp [Measure.real, hLoss, h0]
  · have hPos : 0 < μ.real P := ENNReal.toReal_pos h0 (measure_ne_top μ P)
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
    rw [hEq, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity)] at h
    exact (div_le_iff₀ hPos).mp h

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
