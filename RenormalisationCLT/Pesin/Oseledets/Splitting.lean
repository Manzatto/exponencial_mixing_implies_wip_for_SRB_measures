import Mathlib
import ErgodicTheory.TwoSided.SplittingAngle
import ErgodicTheory.MultiplicativeErgodic
/-!
# Oseledets theorem for the derivative cocycle of a `C¹` diffeomorphism

We derive the manifold forms of Theorem 4.1 from the vendored matrix-cocycle theorems
`ErgodicTheory.oseledets_splitting` and `ErgodicTheory.oseledets_filtration`.

* `Cover`: a measurable trivialisation of `TM` coming from a finite cover of the compact manifold
  by compact subsets of trivialisation domains (`exists_cover`); `Cover.Θ x : T_xM →L E` are the
  coordinates, with uniformly bounded distortion w.r.t. the Riemannian norms
  (`Cover.exists_distortion`).
* `Cover.mat S x`: the matrix of `D_xS` in these coordinates (in `ℝ^d` via a fixed `Φ : E ≃L ℝ^d`);
  it is measurable and bounded for `C¹` maps `S`, and its cocycle is the derivative of the iterates
  (`Cover.toCLM_cocycle`).
* `splitting`: the ergodic Oseledets splitting of `TM` (unfolded statement of
  `RenormalisationCLT.Pesin.oseledets_splitting_manifold`).
* `lyapunov_ergodic`: Theorem 4.1 in the paper's form, for an *ergodic* invariant probability.
-/

open Set Filter Topology Manifold MeasureTheory Bundle Metric
open scoped ContDiff

namespace RenormalisationCLT.Pesin.Oseledets

theorem measurable_of_pieces {X Y ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {f : X → Y} (p : X → ι) (hp : Measurable p) (g : ι → X → Y) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hg : ∀ i, ContinuousOn (g i) (U i)) (hmem : ∀ x, x ∈ U (p x))
    (hf : ∀ x, f x = g (p x) x) : Measurable f := by
  refine measurable_of_isOpen fun O hO => ?_
  have : f ⁻¹' O = ⋃ i, p ⁻¹' {i} ∩ (U i ∩ g i ⁻¹' O) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    constructor
    · intro hx; exact ⟨p x, rfl, hmem x, by rwa [← hf]⟩
    · rintro ⟨i, rfl, -, hx⟩; rwa [hf]
  rw [this]
  exact MeasurableSet.iUnion fun i => (hp (measurableSet_singleton i)).inter
    ((hg i).isOpen_inter_preimage (hU i) hO).measurableSet

theorem norm_le_mul_of_sphere {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] (L : F →ₗ[ℝ] G) {B : ℝ}
    (h : ∀ u, ‖u‖ = 1 → ‖L u‖ ≤ B) (w : F) : ‖L w‖ ≤ B * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have := h _ hu
  rw [map_smul, norm_smul, norm_inv, norm_norm] at this
  rw [mul_comm]
  have := mul_le_mul_of_nonneg_left this hn.le
  rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at this

theorem le_mul_norm_of_sphere {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G] (L : F →ₗ[ℝ] G) {B : ℝ}
    (h : ∀ u, ‖u‖ = 1 → 1 ≤ B * ‖L u‖) (w : F) : ‖w‖ ≤ B * ‖L w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have := h _ hu
  rw [map_smul, norm_smul, norm_inv, norm_norm] at this
  have := mul_le_mul_of_nonneg_left this hn.le
  rw [mul_one] at this
  calc ‖w‖ ≤ ‖w‖ * (B * (‖w‖⁻¹ * ‖L w‖)) := this
    _ = B * ‖L w‖ := by field_simp


theorem isInternal_comap_equiv {ι R V W : Type*} [DecidableEq ι] [Ring R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (ψ : V ≃ₗ[R] W) {F : ι → Submodule R W}
    (h : DirectSum.IsInternal F) :
    DirectSum.IsInternal (fun i => (F i).comap (ψ : V →ₗ[R] W)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  have he : ∀ K : Submodule R W, K.comap (ψ : V →ₗ[R] W) = (Submodule.orderIsoMapComap ψ).symm K :=
    fun K => rfl
  simp only [he]
  refine ⟨h.1.map_orderIso _, ?_⟩
  rw [← OrderIso.map_iSup, h.2, OrderIso.map_top]

theorem tendsto_log_of_comparable {y z : ℕ → ℝ} {K : ℝ} (hy : ∀ n, 0 < y n)
    (hz : ∀ n, 0 < z n) (hK : 0 < K) (h1 : ∀ n, z n ≤ K * y n) (h2 : ∀ n, y n ≤ K * z n) {l : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (y n)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (z n)) atTop (𝓝 l) := by
  have hd : ∀ n, |Real.log (z n) - Real.log (y n)| ≤ |Real.log K| := fun n => by
    have a1 : Real.log (z n) ≤ Real.log K + Real.log (y n) := by
      rw [← Real.log_mul hK.ne' (hy n).ne']; exact Real.log_le_log (hz n) (h1 n)
    have a2 : Real.log (y n) ≤ Real.log K + Real.log (z n) := by
      rw [← Real.log_mul hK.ne' (hz n).ne']; exact Real.log_le_log (hy n) (h2 n)
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log K), le_abs_self (Real.log K)]
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (Real.log (z n) - Real.log (y n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => |Real.log K| * (n : ℝ)⁻¹) (fun n => ?_) ?_
    · rw [norm_mul, norm_inv, Real.norm_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_right (hd n) (by positivity)
    · simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |Real.log K|
  have := h.add h0
  rw [add_zero] at this
  refine this.congr fun n => ?_
  ring

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The tangent-bundle trivialisation at `y`. -/
noncomputable abbrev triv (y : M) := trivializationAt E (TangentSpace I) y

variable (M) in
/-- A measurable choice of tangent-bundle trivialisations, from a finite cover of `M` by compact
subsets of trivialisation domains. -/
structure Cover [MeasurableSpace M] where
  pt : ℕ → M
  K : ℕ → Set M
  N : ℕ
  idx : M → ℕ
  isCompact_K : ∀ n, IsCompact (K n)
  K_sub : ∀ n, K n ⊆ (triv I (pt n)).baseSet
  mem_K : ∀ x, x ∈ K (idx x)
  idx_lt : ∀ x, idx x < N
  measurable_idx : Measurable idx

theorem exists_cover [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M] :
    Nonempty (Cover I M) := by
  classical
  have hr : ∀ y : M, ∃ r > 0, closedBall y r ⊆ (triv I y).baseSet := fun y => by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (triv I y).open_baseSet y
      (FiberBundle.mem_baseSet_trivializationAt' y)
    exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
  choose r hr0 hrsub using hr
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun y => ball y (r y))
    (fun y => ball_mem_nhds y (hr0 y))
  set l := t.toList
  set y0 : M := Classical.arbitrary M
  set pt : ℕ → M := fun n => l.getD n y0
  set K : ℕ → Set M := fun n => closedBall (pt n) (r (pt n))
  have hex : ∀ x, ∃ n, n < l.length ∧ x ∈ K n := fun x => by
    have hx : x ∈ ⋃ y ∈ t, ball y (r y) := by rw [ht]; trivial
    simp only [mem_iUnion] at hx
    obtain ⟨y, hyt, hxy⟩ := hx
    have hyl : y ∈ l := Finset.mem_toList.2 hyt
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hyl
    refine ⟨n, hn, ?_⟩
    have : pt n = l[n] := List.getD_eq_getElem _ _ hn
    simp only [K, this]
    exact ball_subset_closedBall hxy
  exact ⟨{
    pt := pt
    K := K
    N := l.length
    idx := fun x => Nat.find (hex x)
    isCompact_K := fun n => isCompact_closedBall _ _
    K_sub := fun n => hrsub _
    mem_K := fun x => (Nat.find_spec (hex x)).2
    idx_lt := fun x => (Nat.find_spec (hex x)).1
    measurable_idx := measurable_find hex fun n => by
      by_cases hn : n < l.length
      · simpa [hn] using (isClosed_closedBall (x := pt n) (ε := r (pt n))).measurableSet
      · simp [hn] }⟩


theorem continuous_riemannian_norm [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)] :
    Continuous (fun p : TangentBundle I M => ‖p.2‖) := by
  have : IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x) := by
    obtain ⟨g, hg, hg'⟩ := (inferInstance : IsContMDiffRiemannianBundle I ∞ E
      (fun (x : M) ↦ TangentSpace I x)).exists_contMDiff
    exact ⟨g, hg.continuous, hg'⟩
  have h : Continuous (fun p : TangentBundle I M => inner ℝ p.2 p.2) :=
    Continuous.inner_bundle (F := E) (b := TotalSpace.proj) (v := fun p => p.2)
      (w := fun p => p.2) continuous_id continuous_id
  refine h.sqrt.congr fun p => ?_
  exact (norm_eq_sqrt_real_inner p.2).symm

namespace Cover

variable {I} [MeasurableSpace M] (c : Cover I M)

/-- The trivialisation chosen at `x`. -/
noncomputable abbrev tr (x : M) := triv I (c.pt (c.idx x))

theorem mem_base (x : M) : x ∈ (c.tr x).baseSet := c.K_sub _ (c.mem_K x)

/-- Coordinates of `T_xM` in the chosen trivialisation. -/
noncomputable def Θ (x : M) : TangentSpace I x →L[ℝ] E := (c.tr x).continuousLinearMapAt ℝ x

/-- Inverse coordinates. -/
noncomputable def Θinv (x : M) : E →L[ℝ] TangentSpace I x := (c.tr x).symmL ℝ x

theorem Θinv_Θ (x : M) (v : TangentSpace I x) : c.Θinv x (c.Θ x v) = v :=
  Trivialization.symmL_continuousLinearMapAt _ (c.mem_base x) v

theorem Θ_Θinv (x : M) (w : E) : c.Θ x (c.Θinv x w) = w :=
  Trivialization.continuousLinearMapAt_symmL _ (c.mem_base x) w

theorem Θ_apply (p : TangentBundle I M) : c.Θ p.1 p.2 = (c.tr p.1 p).2 := by
  rw [Θ, Trivialization.continuousLinearMapAt_apply_of_mem ℝ (c.tr p.1) (c.mem_base p.1)]

theorem Θinv_apply (x : M) (w : E) : c.Θinv x w = (c.tr x).symm x w := by
  rw [Θinv, Trivialization.symmL_apply _ (c.mem_base x)]

variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)]
  [FiniteDimensional ℝ E]

theorem exists_distortion :
    ∃ C > 0, ∀ x (v : TangentSpace I x), ‖c.Θ x v‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C * ‖c.Θ x v‖ := by
  have key : ∀ n, ∃ B1 B2 : ℝ, ∀ x ∈ c.K n, ∀ u : E, ‖u‖ = 1 →
      ‖(triv I (c.pt n)).symmL ℝ x u‖ ≤ B1 ∧ 1 ≤ B2 * ‖(triv I (c.pt n)).symmL ℝ x u‖ := by
    intro n
    have hf : ContinuousOn (fun q : M × E => ‖(triv I (c.pt n)).symm q.1 q.2‖)
        (c.K n ×ˢ sphere (0 : E) 1) :=
      ((continuous_riemannian_norm I).comp_continuousOn
        (triv I (c.pt n)).continuousOn_symm).mono (prod_mono (c.K_sub n) (subset_univ _))
    have hval : ∀ q ∈ c.K n ×ˢ sphere (0 : E) 1,
        ‖(triv I (c.pt n)).symm q.1 q.2‖ = ‖(triv I (c.pt n)).symmL ℝ q.1 q.2‖ := by
      rintro ⟨x, u⟩ ⟨hx, -⟩
      rw [Trivialization.symmL_apply _ (c.K_sub n hx)]
    have hpos : ∀ q ∈ c.K n ×ˢ sphere (0 : E) 1, ‖(triv I (c.pt n)).symm q.1 q.2‖ ≠ 0 := by
      rintro ⟨x, u⟩ hq
      rw [hval _ hq, norm_ne_zero_iff]
      intro h0
      have := Trivialization.continuousLinearMapAt_symmL (triv I (c.pt n)) (R := ℝ)
        (c.K_sub n hq.1) u
      rw [h0, map_zero] at this
      have hu : ‖u‖ = 1 := by simpa using hq.2
      rw [← this, norm_zero] at hu
      exact zero_ne_one hu
    obtain ⟨B1, hB1⟩ :=
      ((c.isCompact_K n).prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hf
    obtain ⟨B2, hB2⟩ :=
      ((c.isCompact_K n).prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn
        (hf.inv₀ hpos)
    refine ⟨B1, B2, fun x hx u hu => ⟨?_, ?_⟩⟩
    · have hq : (x, u) ∈ c.K n ×ˢ sphere (0 : E) 1 := ⟨hx, by simpa using hu⟩
      have := hB1 _ hq
      rw [norm_norm, hval _ hq] at this
      exact this
    · have hq : (x, u) ∈ c.K n ×ˢ sphere (0 : E) 1 := ⟨hx, by simpa using hu⟩
      have h2 := hB2 _ hq
      have hp := hpos _ hq
      simp only [Pi.inv_apply] at h2 hp
      rw [hval _ hq] at h2 hp
      rw [norm_inv, norm_norm] at h2
      have hp' : 0 < ‖(triv I (c.pt n)).symmL ℝ x u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp)
      rw [inv_le_iff_one_le_mul₀' hp'] at h2
      linarith [mul_comm B2 ‖(triv I (c.pt n)).symmL ℝ x u‖]
  choose B1 B2 hB using key
  refine ⟨∑ n ∈ Finset.range c.N, (|B1 n| + |B2 n|) + 1, by positivity, fun x v => ?_⟩
  set n := c.idx x
  have hle1 : |B1 n| ≤ ∑ n ∈ Finset.range c.N, (|B1 n| + |B2 n|) :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun n => |B1 n| + |B2 n|) (fun i _ => by positivity)
        (Finset.mem_range.2 (c.idx_lt x)))
  have hle2 : |B2 n| ≤ ∑ n ∈ Finset.range c.N, (|B1 n| + |B2 n|) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans
      (Finset.single_le_sum (f := fun n => |B1 n| + |B2 n|) (fun i _ => by positivity)
        (Finset.mem_range.2 (c.idx_lt x)))
  have h1 := norm_le_mul_of_sphere ((triv I (c.pt n)).symmL ℝ x).toLinearMap
    (fun u hu => (hB n x (c.mem_K x) u hu).1) (c.Θ x v)
  have h2 := le_mul_norm_of_sphere ((triv I (c.pt n)).symmL ℝ x).toLinearMap
    (fun u hu => (hB n x (c.mem_K x) u hu).2) (c.Θ x v)
  simp only [ContinuousLinearMap.coe_coe] at h1 h2
  change ‖c.Θinv x (c.Θ x v)‖ ≤ _ at h1
  change _ ≤ _ * ‖c.Θinv x (c.Θ x v)‖ at h2
  rw [c.Θinv_Θ] at h1 h2
  constructor
  · calc ‖c.Θ x v‖ ≤ B2 n * ‖v‖ := h2
      _ ≤ (∑ n ∈ Finset.range c.N, (|B1 n| + |B2 n|) + 1) * ‖v‖ := by
        gcongr; linarith [le_abs_self (B2 n)]
  · calc ‖v‖ ≤ B1 n * ‖c.Θ x v‖ := h1
      _ ≤ (∑ n ∈ Finset.range c.N, (|B1 n| + |B2 n|) + 1) * ‖c.Θ x v‖ := by
        gcongr; linarith [le_abs_self (B1 n)]

end Cover

section Deriv

variable {I} [MeasurableSpace M]

/-- The derivative of `S` at `x` in the chosen coordinates. -/
noncomputable def Cover.D (c : Cover I M) (S : M → M) (x : M) : E →L[ℝ] E :=
  c.Θ (S x) ∘L mfderiv I I S x ∘L c.Θinv x

/-- Chart expression of `Cover.D` on a piece. -/
noncomputable def pieceMap (c : Cover I M) (S : M → M) (a b : ℕ) (q : M × E) : E :=
  (triv I (c.pt b) (tangentMap I I S ⟨q.1, (triv I (c.pt a)).symm q.1 q.2⟩)).2

theorem Cover.D_apply (c : Cover I M) (S : M → M) (x : M) (w : E) :
    c.D S x w = pieceMap c S (c.idx x) (c.idx (S x)) (x, w) := by
  simp only [Cover.D, ContinuousLinearMap.comp_apply, pieceMap, Cover.Θinv_apply]
  exact c.Θ_apply (tangentMap I I S ⟨x, (c.tr x).symm x w⟩)

theorem continuousOn_pieceMap (c : Cover I M) {S : M → M} (hS : ContMDiff I I 1 S) (a b : ℕ) :
    ContinuousOn (pieceMap c S a b)
      (((triv I (c.pt a)).baseSet ∩ S ⁻¹' (triv I (c.pt b)).baseSet) ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : M × E => (⟨q.1, (triv I (c.pt a)).symm q.1 q.2⟩ : TangentBundle I M))
      (((triv I (c.pt a)).baseSet ∩ S ⁻¹' (triv I (c.pt b)).baseSet) ×ˢ univ) :=
    (triv I (c.pt a)).continuousOn_symm.mono (prod_mono inter_subset_left subset_rfl)
  have h2 := (hS.continuous_tangentMap le_rfl).comp_continuousOn h1
  have h3 := (triv I (c.pt b)).continuousOn.comp h2 (by
    rintro ⟨x, w⟩ ⟨hx, -⟩
    exact (triv I (c.pt b)).mem_source.2 hx.2)
  exact continuous_snd.comp_continuousOn h3

theorem Cover.measurable_D_apply (c : Cover I M) {S : M → M} (hS : ContMDiff I I 1 S) (w : E)
    [BorelSpace M] [MeasurableSpace E] [BorelSpace E] :
    Measurable fun x => c.D S x w := by
  have hSm : Measurable S := hS.continuous.measurable
  refine measurable_of_pieces (fun x => (c.idx x, c.idx (S x)))
    (c.measurable_idx.prodMk (c.measurable_idx.comp hSm))
    (fun ab x => pieceMap c S ab.1 ab.2 (x, w))
    (fun ab => (triv I (c.pt ab.1)).baseSet ∩ S ⁻¹' (triv I (c.pt ab.2)).baseSet)
    (fun ab => (triv I (c.pt ab.1)).open_baseSet.inter
      ((triv I (c.pt ab.2)).open_baseSet.preimage hS.continuous))
    (fun ab => (continuousOn_pieceMap c hS ab.1 ab.2).comp (by fun_prop)
      (fun x hx => ⟨hx, mem_univ _⟩))
    (fun x => ⟨c.mem_base x, c.mem_base (S x)⟩)
    (fun x => c.D_apply S x w)

theorem Cover.exists_bound_D (c : Cover I M) {S : M → M} (hS : ContMDiff I I 1 S)
    [FiniteDimensional ℝ E] [T2Space M] : ∃ B, ∀ x, ‖c.D S x‖ ≤ B := by
  have key : ∀ a b, ∃ B : ℝ, ∀ x ∈ c.K a ∩ S ⁻¹' c.K b, ∀ u : E, ‖u‖ = 1 →
      ‖pieceMap c S a b (x, u)‖ ≤ B := by
    intro a b
    have hQ : IsCompact ((c.K a ∩ S ⁻¹' c.K b) ×ˢ sphere (0 : E) 1) :=
      ((c.isCompact_K a).inter_right ((c.isCompact_K b).isClosed.preimage hS.continuous)).prod
        (isCompact_sphere _ _)
    obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn ((continuousOn_pieceMap c hS a b).mono
      (prod_mono (inter_subset_inter (c.K_sub a) (preimage_mono (c.K_sub b))) (subset_univ _)))
    exact ⟨B, fun x hx u hu => hB (x, u) ⟨hx, by simpa using hu⟩⟩
  choose B hB using key
  refine ⟨∑ a ∈ Finset.range c.N, ∑ b ∈ Finset.range c.N, |B a b|, fun x => ?_⟩
  have hle : |B (c.idx x) (c.idx (S x))| ≤
      ∑ a ∈ Finset.range c.N, ∑ b ∈ Finset.range c.N, |B a b| := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b ∈ Finset.range c.N, |B a b|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (c.idx_lt x)))
    exact Finset.single_le_sum (f := fun b => |B (c.idx x) b|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (c.idx_lt (S x)))
  refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg _).trans hle) fun w => ?_
  have := norm_le_mul_of_sphere (c.D S x).toLinearMap (B := |B (c.idx x) (c.idx (S x))|)
    (fun u hu => by
      simp only [ContinuousLinearMap.coe_coe]
      rw [c.D_apply]
      exact (hB _ _ x ⟨c.mem_K x, c.mem_K (S x)⟩ u hu).trans (le_abs_self _)) w
  simp only [ContinuousLinearMap.coe_coe] at this
  exact this.trans (by gcongr)

theorem Cover.D_comp (c : Cover I M) {S S' : M → M} (x : M)
    (hS' : MDifferentiableAt I I S' (S x)) (hS : MDifferentiableAt I I S x) :
    c.D S' (S x) ∘L c.D S x = c.D (S' ∘ S) x := by
  ext w
  simp only [Cover.D, ContinuousLinearMap.comp_apply, Cover.Θinv_Θ, mfderiv_comp x hS' hS]
  rfl

theorem Cover.D_id (c : Cover I M) (x : M) : c.D id x = ContinuousLinearMap.id ℝ E := by
  ext w
  simp only [Cover.D, ContinuousLinearMap.comp_apply, mfderiv_id, ContinuousLinearMap.id_apply]
  exact c.Θ_Θinv x w

end Deriv

section Mat

open scoped Matrix.Norms.L2Operator

variable (E) in
/-- A fixed linear isomorphism of the model space with `ℝ^d`. -/
noncomputable def Φ [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

variable {I} [MeasurableSpace M] [FiniteDimensional ℝ E]

local notation "𝔼" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The derivative of `S` at `x` in coordinates, on `ℝ^d`. -/
noncomputable def Cover.L (c : Cover I M) (S : M → M) (x : M) : 𝔼 →L[ℝ] 𝔼 :=
  (Φ E : E →L[ℝ] 𝔼) ∘L c.D S x ∘L ((Φ E).symm : 𝔼 →L[ℝ] E)

/-- The matrix of `Cover.L`. -/
noncomputable def Cover.mat (c : Cover I M) (S : M → M) (x : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (c.L S x)

theorem Cover.toCLM_mat (c : Cover I M) (S : M → M) (x : M) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (c.mat S x) = c.L S x :=
  StarAlgEquiv.apply_symm_apply _ _

theorem Cover.L_comp (c : Cover I M) {S S' : M → M} (x : M)
    (hS' : MDifferentiableAt I I S' (S x)) (hS : MDifferentiableAt I I S x) :
    c.L S' (S x) ∘L c.L S x = c.L (S' ∘ S) x := by
  rw [Cover.L, Cover.L, Cover.L, ← c.D_comp x hS' hS]
  ext w
  simp

theorem Cover.L_id (c : Cover I M) (x : M) : c.L id x = ContinuousLinearMap.id ℝ 𝔼 := by
  ext w
  simp [Cover.L, c.D_id]

theorem Cover.toCLM_cocycle (c : Cover I M) {S : M → M} (hS : ContMDiff I I 1 S) (n : ℕ)
    (x : M) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (ErgodicTheory.cocycle (c.mat S) S n x) = c.L (S^[n]) x := by
  induction n generalizing x with
  | zero =>
    rw [ErgodicTheory.cocycle_zero, map_one, Function.iterate_zero, c.L_id]
    rfl
  | succ n ih =>
    rw [ErgodicTheory.cocycle_succ, map_mul, ih, c.toCLM_mat]
    exact c.L_comp x ((hS.iterate n).mdifferentiableAt one_ne_zero)
      (hS.mdifferentiableAt one_ne_zero)

theorem Cover.mat_apply (c : Cover I M) (S : M → M) (x : M) (a b : Fin (Module.finrank ℝ E)) :
    c.mat S x a b = (c.L S x (EuclideanSpace.single b 1)) a := by
  rw [← c.toCLM_mat]; simp

theorem Cover.measurable_mat [BorelSpace M] (c : Cover I M) {S : M → M}
    (hS : ContMDiff I I 1 S) : Measurable (c.mat S) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  simp_rw [c.mat_apply]
  exact (EuclideanSpace.proj a : 𝔼 →L[ℝ] ℝ).continuous.measurable.comp
    ((Φ E).continuous.measurable.comp (c.measurable_D_apply hS _))

theorem Cover.exists_bound_mat [T2Space M] (c : Cover I M) {S : M → M}
    (hS : ContMDiff I I 1 S) : ∃ B, ∀ x, ‖c.mat S x‖ ≤ B := by
  obtain ⟨B, hB⟩ := c.exists_bound_D hS
  refine ⟨‖(Φ E : E →L[ℝ] 𝔼)‖ * B * ‖((Φ E).symm : 𝔼 →L[ℝ] E)‖, fun x => ?_⟩
  rw [Matrix.cstar_norm_def, c.toCLM_mat, Cover.L]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc]
  gcongr
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hB x)

theorem integrableLogNorm_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {d : ℕ} {A : X → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) {B : ℝ}
    (hB : ∀ x, ‖A x‖ ≤ B) : ErgodicTheory.IntegrableLogNorm A μ := by
  refine Integrable.of_bound (C := Real.posLog B)
    (Real.continuous_posLog.measurable.comp (continuous_norm.measurable.comp hA)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.posLog_nonneg)]
  exact Real.posLog_le_posLog (by linarith [norm_nonneg (A x)]) (hB x)

theorem Cover.L_apply_Θ (c : Cover I M) (S : M → M) (x : M) (v : TangentSpace I x) :
    c.L S x (Φ E (c.Θ x v)) = Φ E (c.Θ (S x) (mfderiv I I S x v)) := by
  simp [Cover.L, Cover.D, c.Θinv_Θ]

variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)]

/-- Uniform comparison of Riemannian norms with the norms in `ℝ^d` coordinates. -/
theorem Cover.exists_compare (c : Cover I M) :
    ∃ K > 0, ∀ x (v : TangentSpace I x), ‖Φ E (c.Θ x v)‖ ≤ K * ‖v‖ ∧ ‖v‖ ≤ K * ‖Φ E (c.Θ x v)‖ := by
  obtain ⟨C, hC0, hC⟩ := c.exists_distortion
  refine ⟨C * (‖(Φ E : E →L[ℝ] 𝔼)‖ + ‖((Φ E).symm : 𝔼 →L[ℝ] E)‖ + 1), by positivity,
    fun x v => ⟨?_, ?_⟩⟩
  · calc ‖Φ E (c.Θ x v)‖ ≤ ‖(Φ E : E →L[ℝ] 𝔼)‖ * ‖c.Θ x v‖ :=
          (Φ E : E →L[ℝ] 𝔼).le_opNorm _
      _ ≤ ‖(Φ E : E →L[ℝ] 𝔼)‖ * (C * ‖v‖) := by gcongr; exact (hC x v).1
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm _ C]
        gcongr
        linarith [norm_nonneg ((Φ E).symm : 𝔼 →L[ℝ] E)]
  · have h1 : ‖c.Θ x v‖ ≤ ‖((Φ E).symm : 𝔼 →L[ℝ] E)‖ * ‖Φ E (c.Θ x v)‖ := by
      have := ((Φ E).symm : 𝔼 →L[ℝ] E).le_opNorm (Φ E (c.Θ x v))
      simpa using this
    calc ‖v‖ ≤ C * ‖c.Θ x v‖ := (hC x v).2
      _ ≤ C * (‖((Φ E).symm : 𝔼 →L[ℝ] E)‖ * ‖Φ E (c.Θ x v)‖) := by gcongr
      _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        linarith [norm_nonneg (Φ E : E →L[ℝ] 𝔼)]

omit [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)] in
theorem Cover.rate (c : Cover I M) {K : ℝ} (hK : 0 < K)
    (hcmp : ∀ x (v : TangentSpace I x), ‖Φ E (c.Θ x v)‖ ≤ K * ‖v‖ ∧ ‖v‖ ≤ K * ‖Φ E (c.Θ x v)‖)
    (S : ℕ → M → M) (x : M) (v : TangentSpace I x)
    (hinj : ∀ n, Function.Injective (c.L (S n) x)) (hv : v ≠ 0) {l : ℝ}
    (h : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖c.L (S n) x (Φ E (c.Θ x v))‖) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖mfderiv I I (S n) x v‖) atTop (𝓝 l) := by
  have hu : Φ E (c.Θ x v) ≠ 0 := by
    intro h0
    apply hv
    rw [← c.Θinv_Θ x v, ← (Φ E).symm_apply_apply (c.Θ x v), h0, map_zero, map_zero]
  have hy : ∀ n, 0 < ‖c.L (S n) x (Φ E (c.Θ x v))‖ := fun n =>
    norm_pos_iff.2 fun h0 => hu (hinj n (h0.trans (map_zero _).symm))
  have hy' := hy
  simp_rw [c.L_apply_Θ] at hy' h
  refine tendsto_log_of_comparable hy' (fun n => ?_) hK (fun n => (hcmp _ _).2)
    (fun n => (hcmp _ _).1) h
  have := (hcmp _ (mfderiv I I (S n) x v)).1
  by_contra hz
  have hz0 : ‖mfderiv I I (S n) x v‖ = 0 := le_antisymm (not_lt.1 hz) (norm_nonneg _)
  rw [hz0, mul_zero] at this
  linarith [hy' n]

end Mat

section Main

open scoped Matrix.Norms.L2Operator

variable {I} [MeasurableSpace M] [FiniteDimensional ℝ E]

local notation "𝔼" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Coordinates of `T_xM` as a linear equivalence with `ℝ^d`. -/
noncomputable def Cover.ψ (c : Cover I M) (x : M) : TangentSpace I x ≃ₗ[ℝ] 𝔼 :=
  (((c.tr x).continuousLinearEquivAt ℝ x (c.mem_base x)).trans (Φ E)).toLinearEquiv

theorem Cover.ψ_apply (c : Cover I M) (x : M) (v : TangentSpace I x) :
    c.ψ x v = Φ E (c.Θ x v) := by
  simp only [Cover.ψ, ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.trans_apply]
  congr 1
  exact congrFun (Trivialization.coe_continuousLinearEquivAt_eq _ (c.mem_base x)) v

theorem Cover.measurable_graph [BorelSpace M] (c : Cover I M)
    (F : M → Submodule ℝ 𝔼) (hF : ErgodicTheory.MeasurableSubspace F) :
    @MeasurableSet (TangentBundle I M) (borel _) {p | c.ψ p.1 p.2 ∈ F p.1} := by
  let _ : MeasurableSpace (TangentBundle I M) := borel _
  have _ : BorelSpace (TangentBundle I M) := ⟨rfl⟩
  have hproj : Measurable (fun p : TangentBundle I M => p.1) :=
    (FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).measurable
  have hg : Measurable (fun p : TangentBundle I M => c.ψ p.1 p.2) := by
    refine measurable_of_pieces (fun p : TangentBundle I M => c.idx p.1)
      (c.measurable_idx.comp hproj)
      (fun n p => Φ E ((triv I (c.pt n)) p).2) (fun n => (triv I (c.pt n)).source)
      (fun n => (triv I (c.pt n)).open_source)
      (fun n => (Φ E).continuous.comp_continuousOn
        (continuous_snd.comp_continuousOn (triv I (c.pt n)).continuousOn))
      (fun p => (triv I (c.pt (c.idx p.1))).mem_source.2 (c.mem_base p.1))
      (fun p => by rw [c.ψ_apply, c.Θ_apply])
  have hP : Measurable (fun p : TangentBundle I M =>
      Matrix.toEuclideanCLM (𝕜 := ℝ) (ErgodicTheory.orthProjMatrix (F p.1)) (c.ψ p.1 p.2)) := by
    have hm : Measurable (fun p : TangentBundle I M => Matrix.mulVec
        (ErgodicTheory.orthProjMatrix (F p.1)) (c.ψ p.1 p.2).ofLp) := ?_
    · exact (MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ E) → ℝ)).measurable.comp hm
    · refine measurable_pi_iff.2 fun a => ?_
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.measurable_sum _ fun b _ => ?_
      have h1 : Measurable fun p : TangentBundle I M => ErgodicTheory.orthProjMatrix (F p.1) :=
        hF.comp hproj
      have h2 : Measurable fun p : TangentBundle I M => ErgodicTheory.orthProjMatrix (F p.1) a b :=
        (measurable_pi_apply b).comp ((measurable_pi_apply a).comp h1)
      have h3 : Measurable fun p : TangentBundle I M => (c.ψ p.1 p.2).ofLp b :=
        (EuclideanSpace.proj b : 𝔼 →L[ℝ] ℝ).continuous.measurable.comp hg
      exact h2.mul h3
  have : {p : TangentBundle I M | c.ψ p.1 p.2 ∈ F p.1} =
      {p | Matrix.toEuclideanCLM (𝕜 := ℝ) (ErgodicTheory.orthProjMatrix (F p.1)) (c.ψ p.1 p.2)
        = c.ψ p.1 p.2} := by
    ext p
    simp only [ErgodicTheory.orthProjMatrix, StarAlgEquiv.apply_symm_apply]
    exact (Submodule.starProjection_eq_self_iff).symm
  rw [this]
  exact measurableSet_eq_fun hP hg

theorem Cover.injective_L_iterate (c : Cover I M) (T : M ≃ₘ^1⟮I, I⟯ M) (n : ℕ) (x : M) :
    Function.Injective (c.L ((⇑T)^[n]) x) ∧ Function.Injective (c.L ((⇑T.symm)^[n]) x) := by
  have hT := T.contMDiff.iterate n
  have hT' := T.symm.contMDiff.iterate n
  have h1 : c.L ((⇑T.symm)^[n]) ((⇑T)^[n] x) ∘L c.L ((⇑T)^[n]) x = ContinuousLinearMap.id ℝ 𝔼 := by
    rw [c.L_comp x (hT'.mdifferentiableAt one_ne_zero) (hT.mdifferentiableAt one_ne_zero)]
    have : (⇑T.symm)^[n] ∘ (⇑T)^[n] = id :=
      funext fun y => (Function.LeftInverse.iterate T.symm_apply_apply n) y
    rw [this, c.L_id]
  have h2 : c.L ((⇑T)^[n]) ((⇑T.symm)^[n] x) ∘L c.L ((⇑T.symm)^[n]) x =
      ContinuousLinearMap.id ℝ 𝔼 := by
    rw [c.L_comp x (hT.mdifferentiableAt one_ne_zero) (hT'.mdifferentiableAt one_ne_zero)]
    have : (⇑T)^[n] ∘ (⇑T.symm)^[n] = id :=
      funext fun y => (Function.LeftInverse.iterate T.apply_symm_apply n) y
    rw [this, c.L_id]
  refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
  · have := congrArg (c.L ((⇑T.symm)^[n]) ((⇑T)^[n] x)) hab
    simpa [← ContinuousLinearMap.comp_apply, h1] using this
  · have := congrArg (c.L ((⇑T)^[n]) ((⇑T.symm)^[n] x)) hab
    simpa [← ContinuousLinearMap.comp_apply, h2] using this

theorem Cover.toCLM_cocycle_inv (c : Cover I M) (T : M ≃ₘ^1⟮I, I⟯ M) (n : ℕ) (x : M) :
    Matrix.toEuclideanCLM (𝕜 := ℝ)
      (ErgodicTheory.cocycle (c.mat T) T n ((⇑T.symm)^[n] x))⁻¹ = c.L ((⇑T.symm)^[n]) x := by
  have hT := T.contMDiff.iterate n
  have hT' := T.symm.contMDiff.iterate n
  have hmul : ErgodicTheory.cocycle (c.mat T) T n ((⇑T.symm)^[n] x) *
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (c.L ((⇑T.symm)^[n]) x) = 1 := by
    refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℝ)) ?_
    rw [map_mul, map_one, c.toCLM_cocycle T.contMDiff, StarAlgEquiv.apply_symm_apply]
    change c.L ((⇑T)^[n]) ((⇑T.symm)^[n] x) ∘L c.L ((⇑T.symm)^[n]) x = _
    rw [c.L_comp x (hT.mdifferentiableAt one_ne_zero) (hT'.mdifferentiableAt one_ne_zero)]
    have : (⇑T)^[n] ∘ (⇑T.symm)^[n] = id :=
      funext fun y => (Function.LeftInverse.iterate T.apply_symm_apply n) y
    rw [this, c.L_id]
    rfl
  rw [Matrix.inv_eq_right_inv hmul, StarAlgEquiv.apply_symm_apply]

theorem Cover.mat_symm_mul (c : Cover I M) (T : M ≃ₘ^1⟮I, I⟯ M) (x : M) :
    c.mat T.symm (T x) * c.mat T x = 1 := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℝ)) ?_
  rw [map_mul, map_one, c.toCLM_mat, c.toCLM_mat]
  change c.L T.symm (T x) ∘L c.L T x = _
  rw [c.L_comp x (T.symm.contMDiff.mdifferentiableAt one_ne_zero)
    (T.contMDiff.mdifferentiableAt one_ne_zero)]
  have : ⇑T.symm ∘ ⇑T = id := funext fun y => T.symm_apply_apply y
  rw [this, c.L_id]
  rfl

variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun (x : M) ↦ TangentSpace I x)]

variable (I) in
/-- **Oseledets splitting of the derivative cocycle**, unfolded form of
`RenormalisationCLT.Pesin.oseledets_splitting_manifold`. -/
theorem splitting [BorelSpace M] [CompactSpace M] (T : M ≃ₘ^1⟮I, I⟯ M) (μ : Measure M)
    [IsProbabilityMeasure μ] (herg : Ergodic T μ) :
    ∃ (k : ℕ) (lam : Fin k → ℝ) (Esp : Fin k → (x : M) → Submodule ℝ (TangentSpace I x)),
      StrictAnti lam ∧
      (∀ i, @MeasurableSet (TangentBundle I M) (borel _) {p | p.2 ∈ Esp i p.1}) ∧
      ∀ᵐ x ∂μ,
        DirectSum.IsInternal (fun i => Esp i x) ∧ (∀ i, Esp i x ≠ ⊥) ∧
        (∀ i, (Esp i x).map (mfderiv I I T x : TangentSpace I x →ₗ[ℝ] TangentSpace I (T x)) =
          Esp i (T x)) ∧
        ∀ i, ∀ v ∈ Esp i x, v ≠ 0 →
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖mfderiv I I ((⇑T)^[n]) x v‖) atTop
            (𝓝 (lam i)) ∧
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖mfderiv I I ((⇑T.symm)^[n]) x v‖) atTop
            (𝓝 (-lam i)) := by
  have hne : Nonempty M := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := μ)
    rw [univ_eq_empty_iff.2 h, measure_empty] at this
    exact zero_ne_one this
  obtain ⟨c⟩ := exists_cover I (M := M)
  let Tm : M ≃ᵐ M := T.toHomeomorph.toMeasurableEquiv
  have herg' : Ergodic Tm μ := herg
  have hdet : ∀ x, (c.mat T x).det ≠ 0 := fun x => by
    have := congrArg Matrix.det (c.mat_symm_mul T x)
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact right_ne_zero_of_mul_eq_one this
  have hinv : ∀ x, (c.mat T x)⁻¹ = c.mat T.symm (T x) := fun x =>
    Matrix.inv_eq_left_inv (c.mat_symm_mul T x)
  obtain ⟨B, hB⟩ := c.exists_bound_mat T.contMDiff
  obtain ⟨B', hB'⟩ := c.exists_bound_mat T.symm.contMDiff
  have hint : ErgodicTheory.IntegrableLogNorm (c.mat T) μ :=
    integrableLogNorm_of_bound (c.measurable_mat T.contMDiff) hB
  have hint' : ErgodicTheory.IntegrableLogNorm (fun x => (c.mat T x)⁻¹) μ := by
    simp_rw [hinv]
    exact integrableLogNorm_of_bound
      ((c.measurable_mat T.symm.contMDiff).comp T.continuous.measurable) (fun x => hB' (T x))
  obtain ⟨k, lam, F, hlam, hmeas, hae⟩ := ErgodicTheory.oseledets_splitting herg' (c.mat T) hdet
    (c.measurable_mat T.contMDiff) hint hint'
  obtain ⟨K, hK, hcmp⟩ := c.exists_compare
  refine ⟨k, lam, fun i x => (F i x).comap (c.ψ x : TangentSpace I x →ₗ[ℝ] 𝔼), hlam,
    fun i => ?_, ?_⟩
  · have := c.measurable_graph (F i) (hmeas i)
    simpa only [Submodule.mem_comap, LinearEquiv.coe_coe] using this
  filter_upwards [hae] with x hx
  obtain ⟨hint_x, hne_x, hinv_x, hexp_x⟩ := hx
  have hinv_x : ∀ i, Submodule.map (Matrix.toEuclideanCLM (𝕜 := ℝ) (c.mat T x)).toLinearMap
      (F i x) = F i (T x) := hinv_x
  have hexp_x : ∀ i, ∀ v ∈ F i x, v ≠ 0 →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
        Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ErgodicTheory.cocycle (c.mat T) T n x) v‖)
        atTop (𝓝 (lam i)) ∧
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (ErgodicTheory.cocycle (c.mat T) T n ((⇑T.symm)^[n] x))⁻¹ v‖) atTop (𝓝 (-lam i)) :=
    hexp_x
  refine ⟨isInternal_comap_equiv (c.ψ x) hint_x, fun i h0 => hne_x i ?_, fun i => ?_,
    fun i v hv hv0 => ?_⟩
  · -- nontriviality
    rw [eq_bot_iff] at h0 ⊢
    intro u hu
    have : (c.ψ x).symm u ∈ (F i x).comap (c.ψ x : TangentSpace I x →ₗ[ℝ] 𝔼) := by
      simpa [Submodule.mem_comap] using hu
    have := h0 this
    rw [Submodule.mem_bot] at this ⊢
    simpa using congrArg (c.ψ x) this
  · -- invariance
    have hL : ∀ w : TangentSpace I x, c.ψ (T x) (mfderiv I I T x w) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (c.mat T x) (c.ψ x w) := fun w => by
      rw [c.toCLM_mat, c.ψ_apply, c.ψ_apply, c.L_apply_Θ]
    ext v
    simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe,
      ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hL, ← hinv_x i]
      exact Submodule.mem_map_of_mem hw
    · intro hv
      rw [← hinv_x i] at hv
      obtain ⟨u, hu, hu'⟩ := Submodule.mem_map.1 hv
      refine ⟨(c.ψ x).symm u, by simpa using hu, ?_⟩
      apply (c.ψ (T x)).injective
      rw [hL, LinearEquiv.apply_symm_apply]
      exact hu'
  · have hu : c.ψ x v ∈ F i x := hv
    have hu0 : c.ψ x v ≠ 0 := by simpa using hv0
    obtain ⟨hf, hb⟩ := hexp_x i _ hu hu0
    rw [c.ψ_apply] at hf hb
    refine ⟨c.rate hK hcmp (fun n => (⇑T)^[n]) x v
      (fun n => (c.injective_L_iterate T n x).1) hv0 ?_,
      c.rate hK hcmp (fun n => (⇑T.symm)^[n]) x v
      (fun n => (c.injective_L_iterate T n x).2) hv0 ?_⟩
    · simpa only [c.toCLM_cocycle T.contMDiff] using hf
    · simpa only [c.toCLM_cocycle_inv T] using hb

variable (I) in
/-- **Oseledets, Lyapunov-exponent form, ergodic case**: unfolded form of
`RenormalisationCLT.Pesin.oseledets_lyapunov` under the extra hypothesis that `μ` is ergodic
(then `k` and `χ` are constant). -/
theorem lyapunov_ergodic [BorelSpace M] [CompactSpace M] (T : M ≃ₘ^1⟮I, I⟯ M) (μ : Measure M)
    [IsProbabilityMeasure μ] (herg : Ergodic T μ) :
    ∃ (k : M → ℕ) (χ : M → ℕ → ℝ),
      Measurable k ∧ (∀ i, Measurable fun x => χ x i) ∧
      (∀ᵐ x ∂μ, k (T x) = k x ∧ ∀ i, χ (T x) i = χ x i) ∧
      ∀ᵐ x ∂μ, k x ≤ Module.finrank ℝ E ∧ StrictMonoOn (χ x) (Iio (k x)) ∧
        (∀ v : TangentSpace I x, v ≠ 0 → ∃ i < k x,
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖mfderiv I I ((⇑T)^[n]) x v‖) atTop
            (𝓝 (χ x i))) ∧
        (∀ i < k x, ∃ v : TangentSpace I x, v ≠ 0 ∧
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖mfderiv I I ((⇑T)^[n]) x v‖) atTop
            (𝓝 (χ x i))) := by
  have hne : Nonempty M := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := measure_univ (μ := μ)
    rw [univ_eq_empty_iff.2 h, measure_empty] at this
    exact zero_ne_one this
  obtain ⟨c⟩ := exists_cover I (M := M)
  have hdet : ∀ x, (c.mat T x).det ≠ 0 := fun x => by
    have := congrArg Matrix.det (c.mat_symm_mul T x)
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact right_ne_zero_of_mul_eq_one this
  have hinv : ∀ x, (c.mat T x)⁻¹ = c.mat T.symm (T x) := fun x =>
    Matrix.inv_eq_left_inv (c.mat_symm_mul T x)
  obtain ⟨B, hB⟩ := c.exists_bound_mat T.contMDiff
  obtain ⟨B', hB'⟩ := c.exists_bound_mat T.symm.contMDiff
  have hint : ErgodicTheory.IntegrableLogNorm (c.mat T) μ :=
    integrableLogNorm_of_bound (c.measurable_mat T.contMDiff) hB
  have hint' : ErgodicTheory.IntegrableLogNorm (fun x => (c.mat T x)⁻¹) μ := by
    simp_rw [hinv]
    exact integrableLogNorm_of_bound
      ((c.measurable_mat T.symm.contMDiff).comp T.continuous.measurable) (fun x => hB' (T x))
  obtain ⟨k, lam, V, hlam, -, hae⟩ := ErgodicTheory.oseledets_filtration herg (c.mat T) hdet
    (c.measurable_mat T.contMDiff) hint hint'
  obtain ⟨K, hK, hcmp⟩ := c.exists_compare
  let χ : ℕ → ℝ := fun j => if h : j < k then lam ⟨k - 1 - j, by omega⟩ else 0
  have hχ : ∀ i : Fin k, χ (k - 1 - i) = lam i := fun i => by
    simp only [χ, dite_eq_left (show k - 1 - (i : ℕ) < k by omega)]
    congr 1; ext; simp; omega
  refine ⟨fun _ => k, fun _ => χ, measurable_const, fun _ => measurable_const,
    Eventually.of_forall fun _ => ⟨rfl, fun _ => rfl⟩, ?_⟩
  filter_upwards [hae] with x hx
  obtain ⟨h0, hlast, hlt, -, hexp⟩ := hx
  have hrate : ∀ (i : Fin k) (v : TangentSpace I x), v ≠ 0 → c.ψ x v ∈ V i.castSucc x →
      c.ψ x v ∉ V i.succ x →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log ‖mfderiv I I ((⇑T)^[n]) x v‖) atTop
        (𝓝 (χ (k - 1 - i))) := fun i v hv0 h1 h2 => by
    rw [hχ]
    have hf := hexp i _ h1 h2
    rw [c.ψ_apply] at hf
    exact c.rate hK hcmp (fun n => (⇑T)^[n]) x v (fun n => (c.injective_L_iterate T n x).1) hv0
      (by simpa only [c.toCLM_cocycle T.contMDiff] using hf)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `k ≤ d`
    have hchain : ∀ j, j ≤ k → j ≤ Module.finrank ℝ (V ⟨k - j, by omega⟩ x) := by
      intro j hj
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have h1 := ih (by omega)
        have h2 := hlt ⟨k - (j + 1), by omega⟩
        have e1 : (⟨k - (j + 1), by omega⟩ : Fin k).succ = (⟨k - j, by omega⟩ : Fin (k + 1)) := by
          ext; simp; omega
        have e2 : (⟨k - (j + 1), by omega⟩ : Fin k).castSucc =
            (⟨k - (j + 1), by omega⟩ : Fin (k + 1)) := rfl
        rw [e1, e2] at h2
        have := Submodule.finrank_lt_finrank_of_lt h2
        omega
    have := hchain k le_rfl
    have e0 : (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 := by ext; simp
    rw [e0, h0, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at this
    exact this
  · intro a ha b hb hab
    simp only [mem_Iio] at ha hb
    simp only [χ, dite_eq_left ha, dite_eq_left hb]
    exact hlam (show (⟨k - 1 - b, by omega⟩ : Fin k) < ⟨k - 1 - a, by omega⟩ by
      simp only [Fin.mk_lt_mk]; omega)
  · intro v hv0
    have hu0 : c.ψ x v ≠ 0 := by simpa using hv0
    have hex : ∃ j, j ≤ k ∧ ∀ hj : j < k + 1, c.ψ x v ∉ V ⟨j, hj⟩ x :=
      ⟨k, le_rfl, fun hj h => hu0 (by
        have e : (⟨k, hj⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [e, hlast] at h; simpa using h)⟩
    classical
    set j := Nat.find hex with hjdef
    have hj := Nat.find_spec hex
    have hj0 : j ≠ 0 := by
      intro h
      apply hj.2 (by omega)
      have e : (⟨j, by omega⟩ : Fin (k + 1)) = 0 := by ext; simp [h]
      rw [e, h0]; trivial
    have hmem : c.ψ x v ∈ V ⟨j - 1, by omega⟩ x := by
      have := Nat.find_min hex (show j - 1 < j by omega)
      push Not at this
      exact (this (by omega)).2
    let i : Fin k := ⟨j - 1, by omega⟩
    refine ⟨k - 1 - i, by omega, hrate i v hv0 hmem ?_⟩
    have e : i.succ = ⟨j, by omega⟩ := by ext; simp [i]; omega
    rw [e]
    exact hj.2 _
  · intro a ha
    let i : Fin k := ⟨k - 1 - a, by omega⟩
    obtain ⟨u, hu1, hu2⟩ := IsConcreteLE.exists_of_lt (hlt i)
    refine ⟨(c.ψ x).symm u, fun h => hu2 ?_, ?_⟩
    · have : u = 0 := by simpa using congrArg (c.ψ x) h
      rw [this]; exact zero_mem _
    · have := hrate i ((c.ψ x).symm u) (fun h => hu2 (by
        have : u = 0 := by simpa using congrArg (c.ψ x) h
        rw [this]; exact zero_mem _)) (by simpa using hu1) (by simpa using hu2)
      have e : k - 1 - (i : ℕ) = a := by simp [i]; omega
      rwa [e] at this

end Main

end RenormalisationCLT.Pesin.Oseledets
