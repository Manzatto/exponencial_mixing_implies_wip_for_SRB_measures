import RenormalisationCLT.Pesin.Maldonado.Bridge
import RenormalisationCLT.Pesin.Maldonado.Lemma52Subordinate

/-! Propositions 4.7 and 4.8 on the same partition into whole plaques. -/

open Bundle Filter Manifold MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace H M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

attribute [local irreducible] bigN deltaOf

set_option maxHeartbeats 650000 in
/-- **Propositions 4.7 and 4.8.** For each small `q`, the same measurable
partition into whole connected plaques has vanishing intrinsic diameter,
carriers of mass at least `1 - 3q²`, and the exponential matched couplings.
Every plaque has a point at which its containing global leaf is parametrized. -/
theorem exists_connected_pieces_and_couplings {β α : ℝ}
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (hSRB : IsSRB I β T.toHomeomorph μ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hEM : ExpMixing α T μ) :
    ∃ (L : M → ImmersedLeaf I M β) (lam q₀ : ℝ),
      IsSmallestPositiveExponent I T μ lam ∧ q₀ ∈ Ioo (0 : ℝ) 1 ∧
      Tendsto (fun q : ℝ => 3 * q ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      ∀ q ∈ Ioo 0 q₀, 3 * q ^ 2 ∈ Ioo (0 : ℝ) 1 ∧
        ∃ (r : ℕ → ℝ) (m₀ : ℕ) (Cq cq : ℝ),
          (∀ m, 0 < r m) ∧ Tendsto r atTop (𝓝 0) ∧ 0 ≤ Cq ∧ 0 < cq ∧
            ∃ (du ds : ℕ) (C : LyapunovCharts T.toHomeomorph μ lam cq du ds)
              (τ Λ : ℝ) (ξ : ℕ → ℝ), ∀ m, m₀ ≤ m →
              ∃ D : Lemma52Data C τ (q ^ 2) Λ Cq ξ ⌊(m : ℝ) / q⌋₊,
                D.toUnstablePieces.HasMeasurableIndex ∧ μ D.Kᶜ ≤ ENNReal.ofReal (3 * q ^ 2) ∧
                (∀ w, IsPathConnected (D.piece w) ∧ ∃ x ∈ D.piece w,
                  IsUnstableLeaf I M T.toHomeomorph x (L x) ∧
                    D.piece w ⊆ range (L x).param ∧
                    (L x).intrinsicEDiam (D.piece w) ≤ ENNReal.ofReal (r m) ∧
                    IsPathConnected ((L x).param ⁻¹' D.piece w)) ∧
                (letI := D.mΞ
                  ∀ᵐ p ∂(D.ζ.prod D.ζ), ∃ Q : Measure (M × M),
                    IsProbabilityMeasure Q ∧ Q.map Prod.fst = D.cond p.1 ∧
                    Q.map Prod.snd = D.cond p.2 ∧
                    Q {z | ∀ i : ℕ, ⌊q * m⌋₊ ≤ i → i ≤ m →
                      dist (T.toHomeomorph^[i] z.1) (T.toHomeomorph^[i] z.2) ≤
                        Cq * Real.exp (-cq * m)}ᶜ ≤ ENNReal.ofReal (3 * q ^ 2)) := by
  have herg := hEM.ergodic hα hα₁ hμ
  obtain ⟨lam, hlam⟩ := exists_smallestPositiveExponent T.toDiffeomorph μ herg hSRB.1
  obtain ⟨C₀, c₀, hc₀, hCorr⟩ := hEM
  obtain ⟨C₁, hCorr₁⟩ := emBound_one_of_emBound hα₁ hCorr
  obtain ⟨L, ε₁, hε₁, hWhole⟩ :=
    maldonado_lemma52_effective_whole_subordinate T μ hμ herg hSRB c₀ C₁ hc₀ hCorr₁ lam hlam
  let b := c₀ / (4 * Module.finrank ℝ E + 2)
  have hb : 0 < b := div_pos hc₀ (by positivity)
  let q₀ := min (1 / 2) (min ε₁ (b / 3))
  have hq₀ : q₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (lt_min hε₁ (by positivity)), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hω : Tendsto (fun q : ℝ => 3 * q ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_pow 2).const_mul (3 : ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  refine ⟨L, lam, q₀, hlam, hq₀, hω, fun q hq => ?_⟩
  have hqPos : 0 < q := hq.1
  have hq₁ : q < 1 / 2 := hq.2.trans_le (min_le_left _ _)
  have hqε : q < ε₁ := hq.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hqb : q < b / 3 := hq.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨mul_pos (by norm_num) (sq_pos_of_pos hqPos),
    by nlinarith [mul_nonneg hqPos.le (sub_nonneg.mpr hq₁.le)]⟩, ?_⟩
  let δ := deltaOf (q ^ 2)
  have hqN : q ^ bigN ≤ q := pow_le_of_le_one hq.1.le (by linarith) bigN_pos.ne'
  have hqN₁ : q ^ bigN ≤ 1 := pow_le_one₀ hq.1.le (by linarith)
  have hqN₀ : 0 ≤ q ^ bigN := pow_nonneg hq.1.le _
  have hδeq : δ = (q ^ bigN) ^ 2 := by
    change deltaOf (q ^ 2) = (q ^ bigN) ^ 2
    rw [deltaOf, ← pow_mul, ← pow_mul, mul_comm]
  have hsqrt : Real.sqrt δ = q ^ bigN := by rw [hδeq, Real.sqrt_sq hqN₀]
  have hδ : 0 < δ := deltaOf_pos (sq_pos_of_pos hqPos)
  have hδq : δ ≤ q := by
    rw [hδeq]
    exact (pow_le_of_le_one hqN₀ hqN₁ (by decide : (2 : ℕ) ≠ 0)).trans hqN
  let s := δ + 2 * Real.sqrt δ
  have hsb : s < b := by dsimp [s]; rw [hsqrt]; linarith
  let a := (s + b) / 2
  have hsa : s < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a]; linarith
  have ha : 0 < a := by
    have hs₀ : 0 ≤ s := by dsimp [s]; positivity
    dsimp [a]
    linarith
  let ξ (k : ℕ) := Real.exp (-(a * k))
  obtain ⟨du, ds, C, _, _, τ, Λ, A, _, _, hA, n₀, hData⟩ :=
    hWhole (q ^ 2) ⟨sq_pos_of_pos hqPos, by nlinarith⟩ ξ (fun _ => Real.exp_pos _)
      (smallO_exp hab) (smallO_exp hsa)
  let n (m : ℕ) := ⌊(m : ℝ) / q⌋₊
  let n' (m : ℕ) := ⌊q ^ 2 * (n m : ℝ)⌋₊
  have hn : Tendsto n atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hq.1)
  have hn' : Tendsto n' atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop
      (sq_pos_of_pos hqPos))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hn.eventually_gt_atTop n₀)
  let r (m : ℕ) := 2 * (A * ξ (n' m))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [r, ξ, mul_zero, mul_assoc] using
      (tendsto_exp_neg_mul_nat ha hn').const_mul (2 * A)
  let Cq := 2 * τ⁻¹ ^ 2 + 1
  have hCq : 0 ≤ Cq := by dsimp [Cq]; positivity
  refine ⟨r, m₀, Cq, δ, fun m => by dsimp [r, ξ]; positivity, hr, hCq, hδ,
    du, ds, C, τ, Λ, ξ, fun m hm => ?_⟩
  obtain ⟨D, hIndex, hConnected, hGeom, _⟩ := hData (n m) (hm₀ m hm)
  refine ⟨D, hIndex, measure_compl_le_of_lt D.measurableSet_K (sq_nonneg q) D.measure_K, ?_, ?_⟩
  · intro w
    obtain ⟨x, hx, hLeaf, hBall, hDiam, hIntrinsicConnected⟩ := hGeom w
    exact ⟨hConnected w, x, hx, hLeaf, hBall.trans (image_subset_range _ _), hDiam, hIntrinsicConnected⟩
  · have hmn : m ≤ n m := Nat.le_floor
      (le_div_self (Nat.cast_nonneg _) hq.1 (by linarith))
    have hn'q : n' m ≤ ⌊q * m⌋₊ := Nat.floor_le_floor (by
      calc
        q ^ 2 * (n m : ℝ) ≤ q ^ 2 * ((m : ℝ) / q) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg (Nat.cast_nonneg _) hqPos.le)) (sq_nonneg _)
        _ = _ := by field_simp)
    exact conditional_couplings_of_lemma52 hq.1 hq₁.le D hδ.le hCq hmn hn'q

end RenormalisationCLT.Pesin.Maldonado
