import RenormalisationCLT.Pesin.Maldonado.Lemma52Subordinate

/-! Extending the effective equidistribution estimates to every positive tolerance. -/

open Bundle Filter Manifold MeasureTheory Metric ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

attribute [local irreducible] bigN deltaOf

private theorem lemma52_smallO_of_le_tolerance {η ε : ℝ} (hη : 0 ≤ η) (hηε : η ≤ ε)
    {ξ : ℕ → ℝ} (hξ : ∀ k, 0 < ξ k)
    (hSlow : SmallO ξ (fun k => Real.exp (-((deltaOf ε + 2 * Real.sqrt (deltaOf ε)) * k)))) :
    SmallO ξ (fun k => Real.exp (-((deltaOf η + 2 * Real.sqrt (deltaOf η)) * k))) := by
  have hδ : deltaOf η ≤ deltaOf ε := by
    simpa only [deltaOf] using pow_le_pow_left₀ hη hηε bigN
  have hRate : deltaOf η + 2 * Real.sqrt (deltaOf η) ≤ deltaOf ε + 2 * Real.sqrt (deltaOf ε) :=
    add_le_add hδ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ) zero_le_two)
  apply squeeze_zero (fun k => div_nonneg (hξ k).le (Real.exp_pos _).le) ?_ hSlow
  intro k
  exact div_le_div_of_nonneg_left (hξ k).le (Real.exp_pos _) (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg k))))

/-- A larger integer observation time at smaller tolerance preserves the
exact intermediate iterate used in the conditional comparisons. -/
private theorem eventually_exists_lemma52_retime {η ε : ℝ} (hη : 0 < η) (hη₁ : η < 1)
    (hηε : η < ε) : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ m ∧ ⌊η * (m : ℝ)⌋₊ = ⌊ε * (n : ℝ)⌋₊ := by
  have hTendsto := tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hηε)
  filter_upwards [hTendsto.eventually_ge_atTop 1] with n hn
  let j := ⌊ε * (n : ℝ)⌋₊
  let m := ⌈(j : ℝ) / η⌉₊
  have hlo : (j : ℝ) / η ≤ m := Nat.le_ceil _
  have hhi : (m : ℝ) < (j : ℝ) / η + 1 := Nat.ceil_lt_add_one (by positivity)
  have hjm : (j : ℝ) ≤ η * m := by simpa only [mul_comm] using (div_le_iff₀ hη).mp hlo
  have hmj : η * (m : ℝ) < j + η := by
    have h := mul_lt_mul_of_pos_left hhi hη
    rw [mul_add, mul_div_cancel₀ _ hη.ne', mul_one] at h
    exact h
  have heq : ⌊η * (m : ℝ)⌋₊ = j :=
    (Nat.floor_eq_iff (by positivity)).mpr ⟨hjm, hmj.trans (add_lt_add_right hη₁ _)⟩
  have hn' : η * (n : ℝ) < j := by
    have hj := Nat.lt_floor_add_one (ε * (n : ℝ))
    change 1 ≤ (ε - η) * (n : ℝ) at hn
    change ε * (n : ℝ) < (j : ℝ) + 1 at hj
    linarith only [hn, hj]
  have hnm : (n : ℝ) ≤ m := le_of_lt ((mul_lt_mul_iff_right₀ hη).mp (hn'.trans_le hjm))
  exact ⟨m, by exact_mod_cast hnm, heq⟩

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {β : ℝ}

/-- The measurable fibers and the four estimates of the equidistribution
theorem, expressed at the tolerance and time of the statement. -/
structure Lemma52ArticleData (T : M ≃ₜ M) (μ : Measure M) (L : M → ImmersedLeaf I M β)
    (ε A : ℝ) (ξ : ℕ → ℝ) (n : ℕ) where
  Ξ : Type u
  mΞ : MeasurableSpace Ξ
  K : Set M
  measurableSet_K : MeasurableSet K
  measure_K : 1 - ε < μ.real K
  index : K → Ξ
  measurable_index : @Measurable _ _ _ mΞ index
  piece : Ξ → Set M
  fiber : ∀ w, piece w = Subtype.val '' (index ⁻¹' {w})
  piece_disjoint : Pairwise (Function.onFun Disjoint piece)
  ζ : @Measure Ξ mΞ
  cond : @Kernel Ξ M mΞ _
  cond_isMarkov : @IsMarkovKernel Ξ M mΞ _ cond
  cond_piece : ∀ w, ∀ᵐ y ∂(cond w), y ∈ piece w
  disint : ∀ S, MeasurableSet S → μ (S ∩ K) = @lintegral Ξ mΞ ζ (fun w => cond w S)
  isPathConnected_piece : ∀ w, IsPathConnected (piece w)
  intrinsic_diam : ∀ w, ∃ x ∈ piece w, IsUnstableLeaf I M T x (L x) ∧
    piece w ⊆ globalUnstable T x ∧ (L x).intrinsicEDiam (piece w) ≤ ENNReal.ofReal (A * ξ ⌊ε * n⌋₊) ∧
    IsPathConnected ((L x).param ⁻¹' piece w)
  J : Finset ℕ
  B : ℕ → Set M
  measurableSet_B : ∀ j, MeasurableSet (B j)
  B_disjoint : (J : Set ℕ).PairwiseDisjoint B
  J' : Ξ → Finset ℕ
  J'_subset : ∀ w, J' w ⊆ J
  cover : ∀ w, 1 - ε < μ.real (⋃ j ∈ J' w, B j)
  equi_lower : ∀ w, ∀ j ∈ J' w,
    μ (B j) / ENNReal.ofReal (1 + ε) ≤ cond w ((⇑T)^[⌊ε * n⌋₊] ⁻¹' B j)
  equi_upper : ∀ w, ∀ j ∈ J' w,
    cond w ((⇑T)^[⌊ε * n⌋₊] ⁻¹' B j) ≤ ENNReal.ofReal (1 + ε) * μ (B j)
  orbit_close : ∀ j ∈ J, ∀ y ∈ B j, ∀ y' ∈ B j, ∀ k ≤ n,
    dist ((⇑T)^[k] y) ((⇑T)^[k] y') < ε

/-- The exact fibers cover the measurable carrier. -/
theorem Lemma52ArticleData.cover_pieces {T : M ≃ₜ M} {μ : Measure M}
    {L : M → ImmersedLeaf I M β} {ε A : ℝ} {ξ : ℕ → ℝ} {n : ℕ}
    (D : Lemma52ArticleData T μ L ε A ξ n) : D.K = ⋃ w, D.piece w := by
  ext x
  constructor
  · intro hx
    let p : D.K := ⟨x, hx⟩
    refine mem_iUnion.mpr ⟨D.index p, ?_⟩
    rw [D.fiber]
    exact ⟨p, mem_singleton _, rfl⟩
  · intro hx
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    rw [D.fiber] at hw
    obtain ⟨p, _, rfl⟩ := hw
    exact p.2

/-- The label measure is the pushforward of the mass on the carrier. -/
theorem Lemma52ArticleData.quotient_apply {T : M ≃ₜ M} {μ : Measure M}
    {L : M → ImmersedLeaf I M β} {ε A : ℝ} {ξ : ℕ → ℝ} {n : ℕ}
    (D : Lemma52ArticleData T μ L ε A ξ n) (s : Set D.Ξ) (hs : @MeasurableSet _ D.mΞ s) :
    D.ζ s = μ (Subtype.val '' (D.index ⁻¹' s)) := by
  classical
  let : MeasurableSpace D.Ξ := D.mΞ
  let : IsMarkovKernel D.cond := D.cond_isMarkov
  let S := Subtype.val '' (D.index ⁻¹' s)
  have hS : MeasurableSet S := (MeasurableEmbedding.subtype_coe D.measurableSet_K).measurableSet_image'
    (D.measurable_index hs)
  have hSK : S ⊆ D.K := fun _ ⟨p, _, hp⟩ => hp ▸ p.2
  have hCond (w : D.Ξ) : D.cond w S = s.indicator (fun _ => (1 : ℝ≥0∞)) w := by
    have hAE : S =ᵐ[D.cond w] (if w ∈ s then univ else ∅) := by
      filter_upwards [D.cond_piece w] with x hx
      have hFiber := D.fiber w
      rw [hFiber] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      have hLabel := mem_singleton_iff.mp hp
      have hMem : (p : M) ∈ S ↔ w ∈ s := by
        constructor
        · rintro ⟨q, hq, heq⟩
          have hqp : q = p := Subtype.ext heq
          simpa only [mem_preimage, hqp, hLabel] using hq
        · intro hw
          refine ⟨p, ?_, rfl⟩
          change D.index p ∈ s
          rwa [hLabel]
      rw [hMem]
      by_cases hw : w ∈ s <;> simp [hw]
    rw [measure_congr hAE]
    by_cases hw : w ∈ s <;> simp [hw]
  calc
    D.ζ s = ∫⁻ w, s.indicator (fun _ => (1 : ℝ≥0∞)) w ∂D.ζ := by
      rw [lintegral_indicator hs]
      simp
    _ = μ (S ∩ D.K) := by simp only [D.disint S hS, hCond]
    _ = _ := by rw [inter_eq_left.mpr hSK]

/-- The local neighbourhood clause of subordination on the carrier, with
respect to the very same fibers and the given fields of immersed leaves. -/
def Lemma52ArticleData.HasIntrinsicNeighborhoods {T : M ≃ₜ M} {μ : Measure M}
    {L : M → ImmersedLeaf I M β} {ε A : ℝ} {ξ : ℕ → ℝ} {n : ℕ}
    (D : Lemma52ArticleData T μ L ε A ξ n) : Prop :=
  ∀ᵐ x ∂(μ.restrict D.K), IsUnstableLeaf I M T x (L x) ∧
    ∀ w, x ∈ D.piece w → (L x).IsIntrinsicNhd (D.piece w)

/-- The diameter witnesses also locate every fiber in the unstable manifold
of any of its points. Together with the intrinsic neighbourhood clause this
gives subordination on the restricted measure. -/
theorem Lemma52ArticleData.ae_subordinate {T : M ≃ₜ M} {μ : Measure M}
    {L : M → ImmersedLeaf I M β} {ε A : ℝ} {ξ : ℕ → ℝ} {n : ℕ}
    (D : Lemma52ArticleData T μ L ε A ξ n) (hD : D.HasIntrinsicNeighborhoods) :
    ∀ᵐ x ∂(μ.restrict D.K), IsUnstableLeaf I M T x (L x) ∧
      ∀ w, x ∈ D.piece w → D.piece w ⊆ globalUnstable T x ∧ (L x).IsIntrinsicNhd (D.piece w) := by
  filter_upwards [hD] with x hx
  refine ⟨hx.1, fun w hxw => ⟨?_, hx.2 w hxw⟩⟩
  obtain ⟨y, _, _, hy, _⟩ := D.intrinsic_diam w
  exact fun z hz => mem_globalUnstable_trans (mem_globalUnstable_symm (hy hxw)) (hy hz)

set_option maxHeartbeats 900000 in
/-- Reuse the conditional probabilities and the exact fibers at a retimed
observation time. The tolerance increases, and the intermediate time stays fixed. -/
private def Lemma52Data.toArticleData {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ]
    {du ds : ℕ} {lam δ : ℝ} {C : LyapunovCharts T μ lam δ du ds}
    {τ η Λ CB A ε : ℝ} {ξ : ℕ → ℝ} {m n : ℕ} (D : Lemma52Data C τ η Λ CB ξ m)
    (q : D.K → D.Ξ) (hq : @Measurable _ _ _ D.mΞ q)
    (hFiber : ∀ w, D.piece w = Subtype.val '' (q ⁻¹' {w}))
    (hPath : ∀ w, IsPathConnected (D.piece w)) (L : M → ImmersedLeaf I M β)
    (hAnchors : ∀ w, ∃ y ∈ D.piece w, IsUnstableLeaf I M T y (L y) ∧
      D.piece w ⊆ (L y).ball (A * ξ ⌊η * m⌋₊) ∧
      (L y).intrinsicEDiam (D.piece w) ≤ ENNReal.ofReal (2 * (A * ξ ⌊η * m⌋₊)) ∧
      IsPathConnected ((L y).param ⁻¹' D.piece w))
    (hηε : η ≤ ε) (hnm : n ≤ m) (heq : ⌊η * (m : ℝ)⌋₊ = ⌊ε * (n : ℝ)⌋₊)
    (hClose : CB * Real.exp (-(δ * m)) < ε) : Lemma52ArticleData T μ L ε (2 * A) ξ n where
  Ξ := D.Ξ
  mΞ := D.mΞ
  K := D.K
  measurableSet_K := D.measurableSet_K
  measure_K := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ D.K)).mpr D.measure_K
    rw [ENNReal.toReal_ofReal'] at h
    exact ((sub_le_sub_left hηε 1).trans (le_max_left _ _)).trans_lt h
  index := q
  measurable_index := hq
  piece := D.piece
  fiber := hFiber
  piece_disjoint := D.piece_disjoint
  ζ := D.ζ
  cond := D.cond
  cond_isMarkov := D.cond_isMarkov
  cond_piece := D.cond_piece
  disint := D.disint
  isPathConnected_piece := hPath
  intrinsic_diam := fun w => by
    obtain ⟨y, hy, hL, hSub, hDiam, hConnected⟩ := hAnchors w
    refine ⟨y, hy, hL, hSub.trans ?_, ?_, hConnected⟩
    · rw [← hL.2]
      exact image_subset_range _ _
    · simpa only [heq, mul_assoc] using hDiam
  J := D.J
  B := D.B
  measurableSet_B := D.measurableSet_B
  B_disjoint := D.B_disjoint
  J' := D.J'
  J'_subset := D.J'_subset
  cover := fun w => by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).mpr (D.cover w)
    rw [ENNReal.toReal_ofReal'] at h
    exact ((sub_le_sub_left hηε 1).trans (le_max_left _ _)).trans_lt h
  equi_lower := fun w j hj => by
    rw [← heq]
    exact ENNReal.div_le_of_le_mul' ((D.equi_lower w j hj).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (add_le_add (le_refl 1) hηε)) _))
  equi_upper := fun w j hj => by
    rw [← heq]
    exact (D.equi_upper w j hj).trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (add_le_add (le_refl 1) hηε)) _)
  orbit_close := fun j hj y hy y' hy' k hk => (D.sharp j hj y hy y' hy' k (hk.trans hnm)).trans_lt hClose

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [BorelSpace M] [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

set_option maxHeartbeats 1100000 in
/-- Equidistribution at every positive tolerance, with the exact time
`⌊ε * n⌋`, subordinate connected pieces and intrinsic diameter bounds. -/
theorem maldonado_lemma52_effective_whole_any_epsilon
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (herg : Ergodic T μ)
    (hSRB : IsSRB I β T.toHomeomorph μ) (β₀ C₀ : ℝ) (hβ₀ : 0 < β₀)
    (hEM : EMBound 1 T μ C₀ β₀) (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam)
    (ε : ℝ) (hε : 0 < ε) (ξ : ℕ → ℝ) (hξ : ∀ k, 0 < ξ k)
    (hFast : SmallO (fun k => Real.exp (-(β₀ / (4 * Module.finrank ℝ E + 2) * k))) ξ)
    (hSlow : SmallO ξ (fun k => Real.exp (-((deltaOf ε + 2 * Real.sqrt (deltaOf ε)) * k)))) :
    ∃ L : M → ImmersedLeaf I M β, ∃ A > 0, ∃ n₀ : ℕ, ∀ n > n₀,
      ∃ D : Lemma52ArticleData T.toHomeomorph μ L ε A ξ n, D.HasIntrinsicNeighborhoods := by
  obtain ⟨L, ε₀, hε₀, hEffective⟩ := maldonado_lemma52_effective_whole_subordinate
    T μ hμ herg hSRB β₀ C₀ hβ₀ hEM lam hlam
  let η := min ε (min ε₀ 1) / 2
  have hmin : 0 < min ε (min ε₀ 1) := lt_min hε (lt_min hε₀ one_pos)
  have hη : 0 < η := half_pos hmin
  have hηε : η < ε := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hηε₀ : η < ε₀ := (half_lt_self hmin).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hη₁ : η < 1 := (half_lt_self hmin).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨du, ds, C, _, _, τ, Λ, A, _, _, hA, n₁, hData⟩ :=
    hEffective η ⟨hη, hηε₀⟩ ξ hξ hFast (lemma52_smallO_of_le_tolerance hη.le hηε.le hξ hSlow)
  have hδ : 0 < deltaOf η := deltaOf_pos hη
  have hExp : Tendsto (fun n : ℕ => Real.exp (-(deltaOf η * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
  have hCB : Tendsto (fun n : ℕ => (2 * τ⁻¹ ^ 2 + 1) * Real.exp (-(deltaOf η * n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hExp.const_mul (2 * τ⁻¹ ^ 2 + 1)
  obtain ⟨n₂, h₂⟩ := eventually_atTop.mp (hCB.eventually_lt_const hε)
  obtain ⟨n₃, h₃⟩ := eventually_atTop.mp (eventually_exists_lemma52_retime hη hη₁ hηε)
  refine ⟨L, 2 * A, by positivity, max n₁ (max n₂ n₃), ?_⟩
  intro n hn
  obtain ⟨m, hnm, heq⟩ := h₃ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn.le))
  obtain ⟨D, ⟨q, hq, hFiber⟩, hPath, hAnchors, hSub⟩ :=
    hData m (((le_max_left _ _).trans_lt hn).trans_le hnm)
  have hClose := h₂ m ((le_max_left _ _).trans ((le_max_right _ _).trans (hn.le.trans hnm)))
  refine ⟨D.toArticleData q hq hFiber hPath L hAnchors hηε.le hnm heq hClose, ?_⟩
  change ∀ᵐ x ∂μ.restrict D.K, IsUnstableLeaf I M T.toHomeomorph x (L x) ∧
    ∀ w, x ∈ D.piece w → (L x).IsIntrinsicNhd (D.piece w)
  exact hSub.mono fun _ hx => ⟨hx.1, fun w hw => (hx.2 w hw).2⟩

end RenormalisationCLT.Pesin.Maldonado
