import RenormalisationCLT.Pesin.Maldonado.Lemma52
import RenormalisationCLT.Pesin.Maldonado.Coupling
import RenormalisationCLT.Pesin.Unstable.PesinTheorem

/-!
# (e) Propositions 4.7 and 4.8 of the paper, and the bridge theorem

The construction uses the geometric results of the preceding sections and `pesin_unstable`.

* `piecesData_of_lemma52` — Proposition 4.7 (i)–(iii) and Step 2 of the proof of
  Proposition 4.8 (the couplings, via `exists_coupling_of_matched`), for one `(q, m)`.
* `Pesin.exists_srbMeasure` gives the abstract SRB input from the geometric data, with the
  parameter choices of the proof of Proposition 4.7: `ε = q²`, `n = ⌊m/q⌋`, `n' = ⌊εn⌋`,
  `ξ_k = e^{-ak}`, `ω(q) = 3q²`, `c_q = δ = ε^{100^{100}}`, `C_q = C_B`.

-/

open Set Filter Topology Manifold MeasureTheory ProbabilityTheory Bundle Metric
open scoped ContDiff ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open PesinUnstable

universe u

/-! ## Elementary lemmas -/

theorem smallO_exp {a b : ℝ} (h : a < b) :
    SmallO (fun k => Real.exp (-(b * k))) (fun k => Real.exp (-(a * k))) := by
  unfold SmallO
  have : (fun k : ℕ => Real.exp (-(b * k)) / Real.exp (-(a * k))) =
      fun k : ℕ => Real.exp (-((b - a) * k)) := by
    funext k; rw [← Real.exp_sub]; ring_nf
  rw [this]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 h))

theorem tendsto_exp_neg_mul_nat {a : ℝ} (ha : 0 < a) {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun m => Real.exp (-(a * f m))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop.comp hf).const_mul_atTop ha)

theorem LyapunovCharts.localUnstable_mono {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ} (C : LyapunovCharts T μ lam δ du ds)
    (x : M) {R R' : ℝ} (h : R ≤ R') : C.localUnstable x R ⊆ C.localUnstable x R' :=
  image_mono fun _ hp => ⟨hp.1, lt_of_lt_of_le hp.2 h⟩

/-- `μ Kᶜ ≤ 3ε` from `μ K > 1 - ε`. -/
theorem measure_compl_le_of_lt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {K : Set X} (hK : MeasurableSet K) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ENNReal.ofReal (1 - ε) < μ K) : μ Kᶜ ≤ ENNReal.ofReal (3 * ε) := by
  rw [prob_compl_eq_one_sub hK]
  refine (tsub_le_tsub_left h.le 1).trans (tsub_le_iff_right.2 ?_)
  rcases le_or_gt ε 1 with h1 | h1
  · rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.one_le_ofReal.2 (by linarith)
  · calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 * ε) := ENNReal.one_le_ofReal.2 (by linarith)
      _ ≤ _ := le_self_add

/-- The mass estimate of Step 2 of Proposition 4.8:
`1 - S/(1+ε) ≤ 3ε` when `S ≥ μ(X ∩ Y)` and `μ X, μ Y > 1 - ε`. -/
theorem mass_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) {x y s : ℝ≥0∞}
    (hx : ENNReal.ofReal (1 - ε) < x) (hy : ENNReal.ofReal (1 - ε) < y) (hs : x + y ≤ s + 1) :
    1 - s / ENNReal.ofReal (1 + ε) ≤ ENNReal.ofReal (3 * ε) := by
  have h1 : ENNReal.ofReal (1 - 2 * ε) ≤ s := by
    have h2 : ENNReal.ofReal (2 - 2 * ε) ≤ s + 1 := by
      calc ENNReal.ofReal (2 - 2 * ε) = ENNReal.ofReal (1 - ε) + ENNReal.ofReal (1 - ε) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
        _ ≤ x + y := add_le_add hx.le hy.le
        _ ≤ s + 1 := hs
    have h3 := tsub_le_iff_right.2 h2
    rwa [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
      show 2 - 2 * ε - 1 = 1 - 2 * ε by ring] at h3
  have hpos : (0 : ℝ) < 1 + ε := by linarith
  have h4 : ENNReal.ofReal ((1 - 2 * ε) / (1 + ε)) ≤ s / ENNReal.ofReal (1 + ε) := by
    rw [ENNReal.ofReal_div_of_pos hpos]; exact ENNReal.div_le_div_right h1 _
  refine (tsub_le_tsub_left h4 1).trans (tsub_le_iff_right.2 ?_)
  rw [← ENNReal.ofReal_add (by linarith) (div_nonneg (by linarith) hpos.le)]
  refine ENNReal.one_le_ofReal.2 ?_
  have h5 : (1 - 2 * ε) / (1 + ε) = 1 - 3 * ε / (1 + ε) := by field_simp; ring
  have h6 : 3 * ε / (1 + ε) ≤ 3 * ε := div_le_self (by linarith) (by linarith)
  linarith

/-! ## Propositions 4.7 and 4.8 for one pair `(q, m)` -/

/-- The matched couplings in Proposition 4.8 depend on the conditional
masses and time bounds of the effective lemma. -/
theorem conditional_couplings_of_lemma52 {M : Type u} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {T : M ≃ₜ M} {μ : Measure M} [IsProbabilityMeasure μ] {lam δ : ℝ}
    {du ds : ℕ} {C : LyapunovCharts T μ lam δ du ds} {τ Λ CB : ℝ} {ξ : ℕ → ℝ} {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1 / 2) {m n : ℕ} (Dn : Lemma52Data C τ (q ^ 2) Λ CB ξ n)
    (hδ : 0 ≤ δ) (hCB : 0 ≤ CB) (hmn : m ≤ n) (hn' : ⌊q ^ 2 * n⌋₊ ≤ ⌊q * m⌋₊) :
    letI := Dn.mΞ
    ∀ᵐ p ∂(Dn.ζ.prod Dn.ζ), ∃ Q : Measure (M × M),
      IsProbabilityMeasure Q ∧ Q.map Prod.fst = Dn.cond p.1 ∧ Q.map Prod.snd = Dn.cond p.2 ∧
      Q {z | ∀ i : ℕ, ⌊q * m⌋₊ ≤ i → i ≤ m →
          dist (T^[i] z.1) (T^[i] z.2) ≤ CB * Real.exp (-δ * m)}ᶜ ≤ ENNReal.ofReal (3 * q ^ 2) := by
    let _ := Dn.mΞ
    have := Dn.cond_isMarkov
    refine Eventually.of_forall fun p => ?_
    obtain ⟨w, w'⟩ := p
    set n' := ⌊q ^ 2 * (n : ℝ)⌋₊ with hn'def
    have hTm : Measurable (⇑T)^[n'] := (T.continuous.iterate n').measurable
    set A : ℕ → Set M := fun j => (⇑T)^[n'] ⁻¹' Dn.B j with hA
    set J := Dn.J' w ∩ Dn.J' w' with hJ
    have hJsub : J ⊆ Dn.J := Finset.inter_subset_left.trans (Dn.J'_subset w)
    have hAm : ∀ j, MeasurableSet (A j) := fun j => hTm (Dn.measurableSet_B j)
    have hAd : (J : Set ℕ).PairwiseDisjoint A := fun j hj k hk hjk =>
      (Dn.B_disjoint (hJsub hj) (hJsub hk) hjk).preimage _
    set a : ℕ → ℝ≥0∞ := fun j => μ (Dn.B j) / ENNReal.ofReal (1 + q ^ 2) with ha
    have hle : ∀ v, ∀ j ∈ Dn.J' v, a j ≤ Dn.cond v (A j) := fun v j hj =>
      ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact Dn.equi_lower v j hj)
    obtain ⟨Q, hQ, hfst, hsnd, hbad⟩ := exists_coupling_of_matched (Dn.cond w) (Dn.cond w') J A A
      hAm hAm hAd hAd a (fun j hj => hle w j (Finset.mem_inter.1 hj).1)
      (fun j hj => hle w' j (Finset.mem_inter.1 hj).2)
    refine ⟨Q, hQ, hfst, hsnd, le_trans (measure_mono (compl_subset_compl.2 ?_)) (hbad.trans ?_)⟩
    · -- coupled orbits are exponentially close (sharp (B2))
      intro z hz
      simp only [mem_iUnion, mem_prod] at hz
      obtain ⟨j, hj, hz1, hz2⟩ := hz
      intro i hi1 hi2
      have hn'i : n' ≤ i := hn'.trans hi1
      have hkn : i - n' ≤ n := (Nat.sub_le _ _).trans (hi2.trans hmn)
      have key := Dn.sharp j (hJsub hj) _ hz1 _ hz2 (i - n') hkn
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hn'i]
        at key
      refine key.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCB)
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      nlinarith
    · -- the mass of the complement is at most `3ε = ω(q)`
      set X := ⋃ j ∈ Dn.J' w, Dn.B j
      set Y := ⋃ j ∈ Dn.J' w', Dn.B j
      have hYm : MeasurableSet Y := Finset.measurableSet_biUnion _ fun j _ => Dn.measurableSet_B j
      have hXY : X ∩ Y ⊆ ⋃ j ∈ J, Dn.B j := by
        rintro y ⟨hy1, hy2⟩
        simp only [X, Y, mem_iUnion] at hy1 hy2
        obtain ⟨j, hj, hyj⟩ := hy1
        obtain ⟨k, hk, hyk⟩ := hy2
        have hjk : j = k := by
          by_contra hne
          exact Set.disjoint_left.1 (Dn.B_disjoint (Dn.J'_subset w hj) (Dn.J'_subset w' hk) hne)
            hyj hyk
        subst hjk
        exact mem_biUnion (Finset.mem_inter.2 ⟨hj, hk⟩) hyj
      have hsum : ∑ j ∈ J, a j = μ (⋃ j ∈ J, Dn.B j) / ENNReal.ofReal (1 + q ^ 2) := by
        show ∑ j ∈ J, μ (Dn.B j) / ENNReal.ofReal (1 + q ^ 2) = _
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, measure_biUnion_finset
          (fun j hj k hk hjk => Dn.B_disjoint (hJsub hj) (hJsub hk) hjk)
          (fun j _ => Dn.measurableSet_B j)]
      rw [hsum]
      refine mass_bound (sq_nonneg q) (by nlinarith) (Dn.cover w) (Dn.cover w') ?_
      calc μ X + μ Y = μ (X ∪ Y) + μ (X ∩ Y) := (measure_union_add_inter X hYm).symm
        _ ≤ 1 + μ (⋃ j ∈ J, Dn.B j) := add_le_add prob_le_one (measure_mono hXY)
        _ = _ := add_comm _ _

/-- **Propositions 4.7 and 4.8 for one `(q, m)`**, from the data of the effective Lemma 5.2 at
time `n ≥ m` with `ε = q²` and `n' = ⌊q² n⌋ ≤ ⌊q m⌋`, given that the pieces lie in the intrinsic
balls `Wu x rr` (which `exists_srbMeasure'` derives from (U2) and
`localUnstable_subset_leafBall`).  Proposition 4.7 (i)–(iii) are (U1) and the disintegration;
the couplings are Step 2 of the proof of Proposition 4.8. -/
def piecesData_of_lemma52 {M : Type u} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {T : M ≃ₜ M} {μ : Measure M} [IsProbabilityMeasure μ] (P : PesinData T μ) {lam δ : ℝ}
    {du ds : ℕ} {C : LyapunovCharts T μ lam δ du ds} {τ Λ CB : ℝ} {ξ : ℕ → ℝ} {q : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1 / 2) {m n : ℕ} (Dn : Lemma52Data C τ (q ^ 2) Λ CB ξ n)
    (hδ : 0 ≤ δ) (hCB : 0 ≤ CB) (hmn : m ≤ n) (hn' : ⌊q ^ 2 * n⌋₊ ≤ ⌊q * m⌋₊) (rr : ℝ)
    (hsub : ∀ w, ∀ x ∈ Dn.piece w, Dn.piece w ⊆ P.Wu x rr) :
    PiecesData T μ P (3 * q ^ 2) q rr CB δ m where
  Ξ := Dn.Ξ
  mΞ := Dn.mΞ
  K := Dn.K
  K_meas := Dn.measurableSet_K
  K_large := measure_compl_le_of_lt Dn.measurableSet_K (sq_nonneg q) Dn.measure_K
  piece := Dn.piece
  piece_disjoint := Dn.piece_disjoint
  piece_sub := hsub
  ζ := Dn.ζ
  cond := Dn.cond
  cond_isMarkov := Dn.cond_isMarkov
  cond_piece := Dn.cond_piece
  disint := Dn.disint
  coupling := conditional_couplings_of_lemma52 hq hq1 Dn hδ hCB hmn hn'

/-! ## The bridge -/

variable
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

attribute [local irreducible] bigN deltaOf

/-- **Propositions 4.7–4.8 and non-atomicity, for given Pesin data.**  If `L` is an a.e. family
of unstable leaves and `D : PesinData` has `D.Wu x r = W^u_r(x)` (intrinsic balls of `L x`), then
`D` extends to an `SRBMeasure` (this is the `hpieces` step of `Pesin.exists_srbMeasure`). -/
theorem exists_srbMeasure_of_pesinData {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (hSRB : IsSRB I β T.toHomeomorph μ)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hEM : ExpMixing α T μ) (L : M → ImmersedLeaf I M β)
    (lam : ℝ) (hlam : IsSmallestPositiveExponent I T μ lam)
    (hL : ∀ᵐ x ∂μ, IsUnstableLeaf I M T.toHomeomorph x (L x) ∧
      UniformUnstablePathLift I T.toHomeomorph x (lam / 4) (L x).param)
    (PD : PesinData T.toHomeomorph μ)
    (hPD : ∀ x r, PD.Wu x r = (L x).ball r) :
    ∃ S : SRBMeasure T.toHomeomorph μ, S.pesin = PD := by
  have herg : Ergodic T μ := hEM.ergodic hα hα1 hμ
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := by
    obtain ⟨g, hg, hm⟩ := (inferInstance :
      IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
    exact ⟨g, hg.continuous, hm⟩
  obtain ⟨C₀, c, hc, hEMb⟩ := hEM
  obtain ⟨C₁, hEM1⟩ := emBound_one_of_emBound hα1 hEMb
  let Good (x : M) := IsUnstableLeaf I M T.toHomeomorph x (L x) ∧
    UniformUnstablePathLift I T.toHomeomorph x (lam / 4) (L x).param
  let G : Set M := (toMeasurable μ {x | ¬ Good x})ᶜ
  have hGm : MeasurableSet G := (measurableSet_toMeasurable _ _).compl
  have hG0 : μ Gᶜ = 0 := by
    dsimp only [G]
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 hL
  have hGgood : ∀ x ∈ G, Good x := fun x hx => by
    by_contra h; exact hx (subset_toMeasurable _ _ h)
  -- the Maldonado input
  obtain ⟨δ₁, hδ₁, hbr⟩ := localUnstable_subset_leafBall T μ lam hlam.1
  obtain ⟨ε₁, hε₁, h52⟩ := maldonado_lemma52_effective T μ hμ herg hSRB c C₁ hc hEM1 lam hlam
  set b : ℝ := c / (4 * Module.finrank ℝ E + 2) with hb
  have hbpos : 0 < b := div_pos hc (by positivity)
  set q₀ : ℝ := min (1 / 2) (min δ₁ (min ε₁ (b / 3))) with hq₀
  have hq₀pos : 0 < q₀ := lt_min (by norm_num) (lt_min hδ₁ (lt_min hε₁ (by positivity)))
  have hq₀half : q₀ ≤ 1 / 2 := min_le_left _ _
  -- the construction for one `q`
  have perQ : ∀ q : ℝ, ∃ (r : ℕ → ℝ) (m₀ : ℕ) (Cq cq : ℝ), (∀ m, 0 < r m) ∧
      (0 < q → q < q₀ → Tendsto r atTop (𝓝 0) ∧ 0 < cq ∧
        ∀ m, m₀ ≤ m → Nonempty (PiecesData T.toHomeomorph μ PD (3 * q ^ 2) q (r m) Cq cq m)) := by
    intro q
    by_cases hq : 0 < q ∧ q < q₀
    swap
    · exact ⟨fun _ => 1, 0, 0, 0, fun _ => one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
    obtain ⟨hq0, hqq⟩ := hq
    have hq1 : q < 1 / 2 := lt_of_lt_of_le hqq hq₀half
    have hqδ : q < δ₁ := lt_of_lt_of_le hqq ((min_le_right _ _).trans (min_le_left _ _))
    have hqε : q < ε₁ := lt_of_lt_of_le hqq
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hqb : q < b / 3 := lt_of_lt_of_le hqq
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    -- `ε = q²`, `δ = ε^N`, `√δ = q^N`
    set δ := deltaOf (q ^ 2) with hδ
    have hN : bigN ≠ 0 := bigN_pos.ne'
    have hqN0 : 0 ≤ q ^ bigN := pow_nonneg hq0.le _
    have hqN : q ^ bigN ≤ q := pow_le_of_le_one hq0.le (by linarith) hN
    have hqN1 : q ^ bigN ≤ 1 := pow_le_one₀ hq0.le (by linarith)
    have hδeq : δ = (q ^ bigN) ^ 2 := by
      rw [hδ, deltaOf, ← pow_mul, ← pow_mul, mul_comm]
    have hsqrt : Real.sqrt δ = q ^ bigN := by rw [hδeq, Real.sqrt_sq hqN0]
    have hδpos : 0 < δ := deltaOf_pos (sq_pos_of_pos hq0)
    have hδle : δ ≤ q := by
      rw [hδeq]
      exact (pow_le_of_le_one hqN0 hqN1 (by decide : (2 : ℕ) ≠ 0)).trans hqN
    set s := δ + 2 * Real.sqrt δ with hs
    have hsb : s < b := by rw [hs, hsqrt]; linarith
    set a := (s + b) / 2 with ha
    have hsa : s < a := by linarith
    have hab : a < b := by linarith
    have hapos : 0 < a := by
      have : 0 ≤ s := by rw [hs, hsqrt]; positivity
      linarith
    set ξ : ℕ → ℝ := fun k => Real.exp (-(a * k)) with hξ
    obtain ⟨du, ds, C, hAffine, _, τ, Λ, CB, hτ, hCB, n₀, hdata⟩ :=
      h52 (q ^ 2) ⟨by positivity, by nlinarith⟩ ξ (fun k => Real.exp_pos _)
        (smallO_exp hab) (smallO_exp hsa) G hGm hG0
    obtain ⟨Θ, ρ₀, hρ₀, hball⟩ := hbr δ ⟨hδpos, lt_of_le_of_lt hδle hqδ⟩ du ds C hAffine τ hτ
    -- the times `n = ⌊m/q⌋`, `n' = ⌊q² n⌋`
    set nn : ℕ → ℕ := fun m => ⌊(m : ℝ) / q⌋₊ with hnn
    set n' : ℕ → ℕ := fun m => ⌊q ^ 2 * (nn m : ℝ)⌋₊ with hn'
    have hnn_t : Tendsto nn atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hq0)
    have hn'_t : Tendsto n' atTop atTop :=
      tendsto_nat_floor_atTop.comp
        ((tendsto_natCast_atTop_atTop.comp hnn_t).const_mul_atTop (by positivity))
    have hmn : ∀ m, m ≤ nn m := fun m => Nat.le_floor
      (le_div_self (Nat.cast_nonneg _) hq0 (by linarith))
    have hn'le : ∀ m, n' m ≤ ⌊q * m⌋₊ := fun m => Nat.floor_le_floor (by
      calc q ^ 2 * (nn m : ℝ) ≤ q ^ 2 * ((m : ℝ) / q) :=
            mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
        _ = q * m := by field_simp)
    set ρ : ℕ → ℝ := fun m => (|Λ| + 1) * ξ (n' m) with hρ
    have hρ_t : Tendsto ρ atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_mul_nat hapos hn'_t).const_mul (|Λ| + 1)
    have hρpos : ∀ m, 0 < ρ m := fun m => by positivity
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1
      ((hnn_t.eventually_gt_atTop n₀).and (hρ_t.eventually (Iic_mem_nhds hρ₀)))
    refine ⟨fun m => (|Θ| + 1) * ρ m, m₀, CB, δ, fun m => by positivity,
      fun _ _ => ⟨?_, hδpos, fun m hm => ?_⟩⟩
    · simpa using hρ_t.const_mul (|Θ| + 1)
    · obtain ⟨Dn, hK⟩ := hdata (nn m) (hm₀ m hm).1
      refine ⟨piecesData_of_lemma52 PD hq0 hq1.le Dn hδpos.le hCB (hmn m) (hn'le m) _ ?_⟩
      intro w x hx
      rw [hPD]
      have hsubρ : Dn.piece w ⊆ C.localUnstable (Dn.center w) (ρ m) :=
        (Dn.piece_subset w).trans (C.localUnstable_mono _ (mul_le_mul_of_nonneg_right
          ((le_abs_self Λ).trans (le_add_of_nonneg_right zero_le_one)) (Real.exp_pos _).le))
      have hxgood := hGgood x (hK (Dn.piece_subset_K w hx))
      refine hsubρ.trans ((hball (Dn.center w) (Dn.center_mem w) (ρ m) (hρpos m)
        (hm₀ m hm).2 x (hsubρ hx) (L x) hxgood.1.1 hxgood.2).trans ((L x).ball_mono ?_))
      exact mul_le_mul_of_nonneg_right
        ((le_abs_self Θ).trans (le_add_of_nonneg_right zero_le_one)) (hρpos m).le
  choose r m₀ Cq cq hrpos hrest using perQ
  have hω : Tendsto (fun q : ℝ => 3 * q ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun q : ℝ => 3 * q ^ 2) (𝓝 0) (𝓝 (3 * 0 ^ 2)) :=
      ((continuous_pow 2).const_mul 3).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  let S0 : SRBInput T.toHomeomorph μ :=
    { pesin := PD
      q₀ := q₀
      q₀_pos := hq₀pos
      q₀_lt_one := lt_of_le_of_lt hq₀half (by norm_num)
      «ω» := fun q => 3 * q ^ 2
      ω_pos := fun q hq _ => by positivity
      ω_lt_one := fun q hq hq' => by nlinarith
      ω_tendsto := hω
      r := r
      r_pos := hrpos
      r_tendsto := fun q hq hq' => (hrest q hq hq').1
      m₀ := m₀
      Cq := Cq
      cq := cq
      cq_pos := fun q hq hq' => (hrest q hq hq').2.1
      pieces := fun q hq hq' m hm => Classical.choice ((hrest q hq hq').2.2 m hm) }
  obtain ⟨hpos, L', Pp, hsubd, hac⟩ := hSRB
  have hdim := ae_dim_pos_of_unstableLeaf T μ hμ herg hpos L' (hsubd.mono fun _ hx => hx.1)
  exact ⟨{ S0 with noAtoms := nullSingletons_of_leaf_conditionals (I := I) μ L' Pp hdim hac },
    rfl⟩

/-- An exponentially mixing Riemannian SRB measure supplies the Pesin data and matched
couplings of Propositions 4.7 and 4.8, with the intrinsic balls of its unstable leaves. -/
theorem _root_.RenormalisationCLT.Pesin.exists_srbMeasure {β : ℝ} (T : C1PlusHolderDiffeo I M β) (μ : Measure M)
    [IsProbabilityMeasure μ] (hμ : MeasurePreserving T μ μ) (hSRB : IsSRB I β T.toHomeomorph μ)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hEM : ExpMixing α T μ) :
    ∃ (L : M → ImmersedLeaf I M β) (S : SRBMeasure T.toHomeomorph μ),
      (∀ᵐ x ∂μ, IsUnstableLeaf I M T.toHomeomorph x (L x)) ∧
      ∀ x r, S.pesin.Wu x r = (L x).ball r := by
  have herg : Ergodic T μ := hEM.ergodic hα hα1 hμ
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) := by
    obtain ⟨g, hg, hm⟩ := (inferInstance :
      IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)).exists_contMDiff
    exact ⟨g, hg.continuous, hm⟩
  obtain ⟨lam, hlam⟩ := exists_smallestPositiveExponent T.toDiffeomorph μ herg hSRB.1
  obtain ⟨L, hL, τ₀, hτ₀, P, ξ, C, hblock, hanti, hlim, -, hback⟩ :=
    pesin_unstable_with_path_lifts T μ hμ herg lam hlam
  obtain ⟨D, hD⟩ := exists_pesinData_of_compact_blocks T.toHomeomorph μ L
    hlam.1 hτ₀ P ξ C hblock hanti hlim hback
  obtain ⟨S, hS⟩ := exists_srbMeasure_of_pesinData T μ hμ hSRB α hα hα1 hEM L lam hlam hL D hD
  exact ⟨L, S, hL.mono (fun _ hx => hx.1), by simpa only [hS] using hD⟩

alias exists_srbMeasure' := RenormalisationCLT.Pesin.exists_srbMeasure

/-- The bridge in the form used by the Riemannian limit theorems. -/
theorem _root_.RenormalisationCLT.Pesin.nonempty_srbMeasure {β : ℝ}
    (T : C1PlusHolderDiffeo I M β) (μ : Measure M) [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving T μ μ) (hSRB : IsSRB I β T.toHomeomorph μ)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hEM : ExpMixing α T μ) :
    Nonempty (SRBMeasure T.toHomeomorph μ) := by
  obtain ⟨_, S, _⟩ := RenormalisationCLT.Pesin.exists_srbMeasure T μ hμ hSRB α hα hα1 hEM
  exact ⟨S⟩

end RenormalisationCLT.Pesin.Maldonado
