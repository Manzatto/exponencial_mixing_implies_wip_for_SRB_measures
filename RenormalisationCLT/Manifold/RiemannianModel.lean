import RenormalisationCLT.Basic
import RenormalisationCLT.Manifold.SmoothStep
import RenormalisationCLT.Manifold.GoodCharts

/-!
# A compact Riemannian manifold provides a `ManifoldModel`

Let `M` be a compact smooth manifold without boundary, modelled on a finite-dimensional real
inner product space `E` (with `E ≠ 0`), with a continuous Riemannian metric, endowed with its
Riemannian distance (`IsRiemannianManifold I M`; for a connected manifold such a metric space
structure is provided by `riemannianMetricSpace`, see `RiemannianDistance.lean`).

We build `riemannianManifoldModel I M : ManifoldModel M` with
* `dim = finrank ℝ E` (the dimension of `M`),
* `Smooth = {f : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ f}`,
* bump functions with the exact constants required by `ManifoldModel` (`1` on `B(z, ρ)`, `0`
  off `B(z, 2ρ)`, `2/ρ`-Lipschitz), built from almost isometric charts (`GoodCharts.lean`) and a
  radial smooth step of slope `(10/9)/(b-a)` (`SmoothStep.lean`);
* the packing bound, from a finite atlas of almost isometric charts and Euclidean volume packing.

We also record that `C¹` self-maps of `M` are Lipschitz for the Riemannian distance
(`exists_lipschitzWith_of_contMDiff_self`).
-/

open Set Filter Bundle Manifold Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal

set_option linter.unusedSectionVars false

noncomputable section

namespace RenormalisationCLT.Manifold

/-! ## Euclidean packing -/

section Packing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- A `δ`-separated finite subset of a ball of radius `R` in `E` has at most
`((R + δ/2) / (δ/2))^n` points. -/
theorem card_mul_le_of_separated (P : Finset E) (p₀ : E) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ)
    (hP : ∀ p ∈ P, ‖p - p₀‖ < R)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → δ ≤ ‖p - q‖) :
    (P.card : ℝ) * (δ / 2) ^ Module.finrank ℝ E ≤ (R + δ / 2) ^ Module.finrank ℝ E := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  set n := Module.finrank ℝ E
  have hdisj : (P : Set E).PairwiseDisjoint (fun p => ball p (δ / 2)) := by
    intro p hp q hq hpq
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    have := hsep p hp q hq hpq
    linarith
  have hsub : (⋃ p ∈ P, ball p (δ / 2)) ⊆ ball p₀ (R + δ / 2) := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨p, hp, hx⟩ := hx
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have := hP p hp
    calc ‖x - p₀‖ = ‖(x - p) + (p - p₀)‖ := by congr 1; abel
      _ ≤ ‖x - p‖ + ‖p - p₀‖ := norm_add_le _ _
      _ < δ / 2 + R := add_lt_add hx this
      _ = R + δ / 2 := by ring
  have hmeas := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun p _ => measurableSet_ball)] at hmeas
  simp only [Measure.addHaar_ball μ _ (by positivity : (0 : ℝ) ≤ δ / 2),
    Measure.addHaar_ball μ _ (by positivity : (0 : ℝ) ≤ R + δ / 2)] at hmeas
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas
  have hB0 : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hBt : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h2 := (ENNReal.mul_le_mul_iff_left hB0 hBt).1 hmeas
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

end Packing

/-! ## The manifold setting -/

section ManifoldSetting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Distance bound in a good chart. -/
theorem dist_extChartAt_symm_le {c : M} {A : E ≃L[ℝ] E} {s : ℝ}
    (hg : IsGoodChart (I := I) c A s) {q q' : E} (hq : q ∈ ball (extChartAt I c c) s)
    (hq' : q' ∈ ball (extChartAt I c c) s) :
    dist ((extChartAt I c).symm q) ((extChartAt I c).symm q') ≤ lam * ‖A (q' - q)‖ := by
  have h := riemannianEDist_extChartAt_symm_le hg hq hq'
  rw [← IsRiemannianManifold.out, edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by have := lam_pos; positivity)).1 h

/-- Lipschitz bound for the extension of a chart function. -/
theorem chartExt_lipschitz {c : M} {A : E ≃L[ℝ] E} {s : ℝ} (hg : IsGoodChart (I := I) c A s)
    {h : E → ℝ} {Kset : Set E} (hh : ContDiff ℝ ∞ h) (hK : IsCompact Kset)
    (hKs : Kset ⊆ ball (extChartAt I c c) s) (hzero : ∀ q ∉ Kset, h (A q) = 0) {K : ℝ}
    (hKpos : 0 < K) (hder : ∀ p, ‖fderiv ℝ h p‖ ≤ K) (x y : M) :
    |chartExt I c A h x - chartExt I c A h y| ≤ lam * K * dist x y := by
  have hsm := chartExt_contMDiff hg.ball_subset hh hK hKs hzero
  have hlam := lam_pos
  have hLK : 0 ≤ lam * K := by positivity
  have hL := lipschitzWith_of_norm_mfderiv_le (I := I) (J := 𝓘(ℝ)) (chartExt I c A h)
    (hsm.of_le (by simp)) (lam * K).toNNReal (Real.toNNReal_pos.2 (by positivity)).ne'
    (fun y => by
      rw [Real.coe_toNNReal _ hLK]
      exact norm_mfderiv_chartExt_le hg hh hK hKs hzero hKpos.le hder y)
  have := hL.dist_le_mul x y
  rwa [Real.dist_eq, Real.coe_toNNReal _ hLK] at this

omit [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ E] [I.Boundaryless] in
lemma chartExt_eq_of_mem {c : M} {A : E ≃L[ℝ] E} {h : E → ℝ} {y : M}
    (hy : y ∈ (extChartAt I c).source) : chartExt I c A h y = h (A (extChartAt I c y)) := by
  simp only [chartExt, hy, ↓reduceIte]

omit [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ E] [I.Boundaryless] in
lemma chartExt_eq_zero_of_notMem {c : M} {A : E ≃L[ℝ] E} {h : E → ℝ} {y : M}
    (hy : y ∉ (extChartAt I c).source) : chartExt I c A h y = 0 := by
  simp only [chartExt, hy, ↓reduceIte]

/-- The shrunken radius of a good chart, in the coordinates `A ∘ φ`. -/
def shrink (A : E ≃L[ℝ] E) (s : ℝ) : ℝ := s / (‖(A.symm : E →L[ℝ] E)‖ + 1)

lemma shrink_pos {A : E ≃L[ℝ] E} {s : ℝ} (hs : 0 < s) : 0 < shrink A s := by
  unfold shrink; positivity

/-- A radial bump in the coordinates `A ∘ φ`, centred at `A (φ z)` for `z` well inside the chart,
transported to `M`. -/
theorem chart_radialBump {c : M} {A : E ≃L[ℝ] E} {s : ℝ} (hg : IsGoodChart (I := I) c A s)
    {z : M} (hz : z ∈ (extChartAt I c).source)
    (hzc : ‖A (extChartAt I c z) - A (extChartAt I c c)‖ < shrink A s / 2)
    {ρ : ℝ} (hρs : ρ ≤ shrink A s / 4) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 2 * ρ) :
    let f := chartExt I c A (radialBump a b (A (extChartAt I c z)))
    ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ y, 0 ≤ f y ∧ f y ≤ 1) ∧ f z = 1 ∧
    (∀ y, f y ≠ 0 → y ∈ (extChartAt I c).source ∧
        ‖A (extChartAt I c y) - A (extChartAt I c z)‖ < b) ∧
    (∀ y ∈ (extChartAt I c).source, ‖A (extChartAt I c y) - A (extChartAt I c z)‖ ≤ a → f y = 1) ∧
    (∀ x y, |f x - f y| ≤ lam * (10 / 9 / (b - a)) * dist x y) := by
  intro f
  simp only [f]
  set p := A (extChartAt I c z)
  have hin : ∀ p' : E, ‖p' - p‖ ≤ 2 * ρ → A.symm p' ∈ ball (extChartAt I c c) s := by
    intro p' hp'
    apply mem_ball_of_mem_ball_symm hg.pos
    change ‖p' - A (extChartAt I c c)‖ < shrink A s
    calc ‖p' - A (extChartAt I c c)‖ = ‖(p' - p) + (p - A (extChartAt I c c))‖ := by
          congr 1; abel
      _ ≤ ‖p' - p‖ + ‖p - A (extChartAt I c c)‖ := norm_add_le _ _
      _ < 2 * ρ + shrink A s / 2 := by linarith
      _ ≤ shrink A s := by linarith
  set Kset := A.symm '' closedBall p b
  have hK : IsCompact Kset := (isCompact_closedBall p b).image A.symm.continuous
  have hKs : Kset ⊆ ball (extChartAt I c c) s := by
    rintro _ ⟨p', hp', rfl⟩
    apply hin
    rw [mem_closedBall, dist_eq_norm] at hp'
    linarith
  have hzero : ∀ q ∉ Kset, radialBump a b p (A q) = 0 := by
    intro q hq
    apply radialBump_eq_zero hab
    by_contra hlt
    apply hq
    refine ⟨A q, ?_, by simp⟩
    rw [mem_closedBall, dist_eq_norm]
    linarith
  have hcd := radialBump_contDiff (p₀ := p) ha hab
  refine ⟨chartExt_contMDiff hg.ball_subset hcd hK hKs hzero, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ (extChartAt I c).source
    · rw [chartExt_eq_of_mem hy]; exact radialBump_mem hab _
    · rw [chartExt_eq_zero_of_notMem hy]; exact ⟨le_rfl, zero_le_one⟩
  · rw [chartExt_eq_of_mem hz]
    exact radialBump_eq_one hab (by simp [p, ha.le])
  · intro y hy
    by_cases hys : y ∈ (extChartAt I c).source
    · refine ⟨hys, ?_⟩
      by_contra hge
      apply hy
      rw [chartExt_eq_of_mem hys]
      exact radialBump_eq_zero hab (not_lt.1 hge)
    · exact absurd (chartExt_eq_zero_of_notMem hys) hy
  · intro y hys hya
    rw [chartExt_eq_of_mem hys]
    exact radialBump_eq_one hab hya
  · intro x y
    exact chartExt_lipschitz hg hcd hK hKs hzero (by have := hab; positivity)
      (norm_fderiv_radialBump_le hab) x y

/-- The bump of `ManifoldModel`, built in one good chart. -/
theorem chart_bump {c : M} {A : E ≃L[ℝ] E} {s : ℝ} (hg : IsGoodChart (I := I) c A s)
    {z : M} (hz : z ∈ (extChartAt I c).source)
    (hzc : ‖A (extChartAt I c z) - A (extChartAt I c c)‖ < shrink A s / 2)
    {ρ : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ shrink A s / 4) :
    ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧
      (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ (∀ y ∈ Metric.ball z ρ, φ y = 1) ∧
      (∀ y ∉ Metric.ball z (2 * ρ), φ y = 0) ∧ ∀ x y, |φ x - φ y| ≤ 2 / ρ * dist x y := by
  -- auxiliary bump, used to show that `B(z, ρ)` lies in a small coordinate ball
  obtain ⟨-, -, hG1, hGsupp, -, hGlip⟩ := chart_radialBump hg hz hzc hρs
    (a := ρ / 100) (b := ρ / 100 + 7 / 6 * ρ) (by positivity) (by linarith) (by linarith)
  obtain ⟨hf, hf01, -, hfsupp, hf1, hflip⟩ := chart_radialBump hg hz hzc hρs
    (a := ρ / 100 + 7 / 6 * ρ) (b := 40 / 21 * ρ) (by positivity) (by linarith) (by linarith)
  refine ⟨_, hf, hf01, ?_, ?_, ?_⟩
  · intro y hy
    rw [mem_ball] at hy
    have hlip := hGlip y z
    rw [hG1] at hlip
    have hconst : lam * (10 / 9 / (ρ / 100 + 7 / 6 * ρ - ρ / 100)) = 1 / ρ := by
      unfold lam; field_simp; ring
    rw [hconst] at hlip
    have hlt : 1 / ρ * dist y z < 1 := by
      rw [one_div, inv_mul_lt_iff₀ hρ]; linarith
    have hne : chartExt I c A (radialBump (ρ / 100) (ρ / 100 + 7 / 6 * ρ)
        (A (extChartAt I c z))) y ≠ 0 := by
      intro h0
      rw [h0] at hlip
      norm_num at hlip
      rw [one_div] at hlt
      linarith
    obtain ⟨hys, hyb⟩ := hGsupp y hne
    exact hf1 y hys hyb.le
  · intro y hy
    by_contra hne
    obtain ⟨hys, hyb⟩ := hfsupp y hne
    apply hy
    rw [mem_ball, dist_comm]
    have hzq : extChartAt I c z ∈ ball (extChartAt I c c) s := by
      have := mem_ball_of_mem_ball_symm (I := I) (c := c) hg.pos
        (p := A (extChartAt I c z)) (by
          change _ < shrink A s; linarith [shrink_pos (A := A) hg.pos])
      simpa using this
    have hyq : extChartAt I c y ∈ ball (extChartAt I c c) s := by
      have := mem_ball_of_mem_ball_symm (I := I) (c := c) hg.pos
        (p := A (extChartAt I c y)) (by
          have h1 : ‖A (extChartAt I c y) - A (extChartAt I c c)‖ ≤
              ‖A (extChartAt I c y) - A (extChartAt I c z)‖ +
                ‖A (extChartAt I c z) - A (extChartAt I c c)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          change _ < shrink A s
          linarith)
      simpa using this
    have hd := dist_extChartAt_symm_le hg hzq hyq
    rw [(extChartAt I c).left_inv hz, (extChartAt I c).left_inv hys, map_sub] at hd
    calc dist z y ≤ lam * ‖A (extChartAt I c y) - A (extChartAt I c z)‖ := hd
      _ < lam * (40 / 21 * ρ) := by gcongr; exact lam_pos
      _ = 2 * ρ := by unfold lam; ring
  · intro x y
    refine (hflip x y).trans ?_
    gcongr
    unfold lam
    have e : 40 / 21 * ρ - (ρ / 100 + 7 / 6 * ρ) = 1529 / 2100 * ρ := by ring
    rw [e, show (21 / 20 : ℝ) * (10 / 9 / (1529 / 2100 * ρ)) = (14700 / 9174) / ρ by
      field_simp; ring]
    gcongr
    norm_num

end ManifoldSetting

/-! ## Global statements on a compact manifold -/

section Global

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

omit [IsRiemannianManifold I M] in
/-- A finite cover of `M` by the inner halves of good charts. -/
theorem exists_finite_goodCover :
    ∃ (F₀ : Finset M) (A : M → E ≃L[ℝ] E) (s : M → ℝ),
      (∀ c, IsGoodChart (I := I) c (A c) (s c)) ∧
      ∀ z, ∃ c ∈ F₀, z ∈ (extChartAt I c).source ∧
        ‖A c (extChartAt I c z) - A c (extChartAt I c c)‖ < shrink (A c) (s c) / 2 := by
  choose A s hg using fun c : M => exists_goodChart (I := I) c
  let V : M → Set M := fun c => (extChartAt I c).source ∩
    (fun y => A c (extChartAt I c y)) ⁻¹' ball (A c (extChartAt I c c)) (shrink (A c) (s c) / 2)
  have hV : ∀ c, IsOpen (V c) := fun c =>
    ((A c).continuous.comp_continuousOn (continuousOn_extChartAt c)).isOpen_inter_preimage
      (isOpen_extChartAt_source c) isOpen_ball
  have hcV : ∀ c, c ∈ V c := fun c =>
    ⟨mem_extChartAt_source c, mem_ball_self (div_pos (shrink_pos (A := A c) (hg c).pos)
      (show (0 : ℝ) < 2 by norm_num))⟩
  obtain ⟨F₀, hF₀⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun z _ => mem_iUnion.2 ⟨z, hcV z⟩)
  refine ⟨F₀, A, s, hg, fun z => ?_⟩
  obtain ⟨c, hc, hzV⟩ := mem_iUnion₂.1 (hF₀ (mem_univ z))
  refine ⟨c, hc, hzV.1, ?_⟩
  have := hzV.2
  rwa [mem_preimage, mem_ball, dist_eq_norm] at this

/-- Smooth bump functions with the constants of `ManifoldModel`. -/
theorem exists_bump_radius :
    ∃ ρM : ℝ, 0 < ρM ∧ ρM ≤ 1 ∧ ∀ z : M, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρM →
      ∃ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ ∧
        (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ (∀ y ∈ Metric.ball z ρ, φ y = 1) ∧
        (∀ y ∉ Metric.ball z (2 * ρ), φ y = 0) ∧ ∀ x y, |φ x - φ y| ≤ 2 / ρ * dist x y := by
  obtain ⟨F₀, A, s, hg, hcov⟩ := exists_finite_goodCover I (M := M)
  obtain ⟨R₀, hR₀, hR₀le⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ c ∈ F₀, R₀ ≤ shrink (A c) (s c) / 4 := by
    by_cases hne : F₀.Nonempty
    · refine ⟨F₀.inf' hne (fun c => shrink (A c) (s c) / 4), ?_,
        fun c hc => Finset.inf'_le _ hc⟩
      rw [Finset.lt_inf'_iff]
      intro c _
      have := shrink_pos (A := A c) (hg c).pos
      positivity
    · exact ⟨1, one_pos, fun c hc => absurd ⟨c, hc⟩ hne⟩
  refine ⟨min 1 R₀, lt_min one_pos hR₀, min_le_left _ _, fun z ρ hρ hρM => ?_⟩
  obtain ⟨c, hc, hz, hzc⟩ := hcov z
  exact chart_bump (hg c) hz hzc hρ (hρM.trans ((min_le_right _ _).trans (hR₀le c hc)))

include I in
/-- The packing bound. -/
theorem exists_packing_const [Nontrivial E] :
    ∃ CM : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ F : Finset M,
      (F : Set M).Pairwise (fun x y => r / 2 ≤ dist x y) →
        (F.card : ℝ) ≤ CM * r ^ (-(Module.finrank ℝ E : ℝ)) := by
  classical
  obtain ⟨F₀, A, s, hg, hcov⟩ := exists_finite_goodCover I (M := M)
  set n := Module.finrank ℝ E
  let Bc : M → ℝ := fun c => 4 * lam * (shrink (A c) (s c) / 2) + 1
  refine ⟨∑ c ∈ F₀, Bc c ^ n, fun r hr hr1 F hF => ?_⟩
  have hlam := lam_pos
  rw [Real.rpow_neg hr.le, Real.rpow_natCast, Finset.sum_mul]
  -- the points of `F` in the inner half of the chart at `c`
  let Fc : M → Finset M := fun c => F.filter (fun x => x ∈ (extChartAt I c).source ∧
    ‖A c (extChartAt I c x) - A c (extChartAt I c c)‖ < shrink (A c) (s c) / 2)
  have hcover : F ⊆ F₀.biUnion Fc := by
    intro x hx
    obtain ⟨c, hc, hxs, hxc⟩ := hcov x
    exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_filter.2 ⟨hx, hxs, hxc⟩⟩
  have hcard : (F.card : ℝ) ≤ ∑ c ∈ F₀, ((Fc c).card : ℝ) := by
    have := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast this
  refine hcard.trans (Finset.sum_le_sum fun c _ => ?_)
  -- bound in one chart
  set R := shrink (A c) (s c) / 2
  have hRpos : 0 < R := by have := shrink_pos (A := A c) (hg c).pos; positivity
  have hball : ∀ x ∈ Fc c, extChartAt I c x ∈ ball (extChartAt I c c) (s c) := by
    intro x hx
    obtain ⟨-, -, hxc⟩ := Finset.mem_filter.1 hx
    have := mem_ball_of_mem_ball_symm (I := I) (c := c) (hg c).pos
      (p := A c (extChartAt I c x)) (by
        change _ < shrink (A c) (s c); linarith [shrink_pos (A := A c) (hg c).pos])
    simpa using this
  have hdist : ∀ x ∈ Fc c, ∀ y ∈ Fc c,
      dist x y ≤ lam * ‖A c (extChartAt I c y) - A c (extChartAt I c x)‖ := by
    intro x hx y hy
    have hd := dist_extChartAt_symm_le (hg c) (hball x hx) (hball y hy)
    rwa [(extChartAt I c).left_inv (Finset.mem_filter.1 hx).2.1,
      (extChartAt I c).left_inv (Finset.mem_filter.1 hy).2.1, map_sub] at hd
  let ψ : M → E := fun x => A c (extChartAt I c x)
  have hinj : Set.InjOn ψ (Fc c) := by
    intro x hx y hy hxy
    have := hdist x hx y hy
    simp only [ψ] at hxy
    rw [hxy, sub_self, norm_zero, mul_zero] at this
    exact dist_le_zero.1 this
  have hcardP : ((Fc c).image ψ).card = (Fc c).card := Finset.card_image_of_injOn hinj
  set δ := r / (2 * lam)
  have hδ : 0 < δ := by positivity
  have hsep : ∀ p ∈ (Fc c).image ψ, ∀ q ∈ (Fc c).image ψ, p ≠ q → δ ≤ ‖p - q‖ := by
    intro p hp q hq hpq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hq
    have hxy : x ≠ y := fun h => hpq (by rw [h])
    have h1 := hF (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1 hxy
    have h2 := hdist x hx y hy
    rw [norm_sub_rev] at h2
    simp only [δ, ψ]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hin : ∀ p ∈ (Fc c).image ψ, ‖p - A c (extChartAt I c c)‖ < R := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    exact (Finset.mem_filter.1 hx).2.2
  have hpack := card_mul_le_of_separated ((Fc c).image ψ) (A c (extChartAt I c c))
    hRpos.le hδ hin hsep
  rw [hcardP] at hpack
  -- compare `R + δ/2` with `Bc c * (δ/2) / r`
  have hcmp : R + δ / 2 ≤ Bc c * (δ / 2) / r := by
    have e : Bc c * (δ / 2) / r = R + 1 / (4 * lam) := by
      simp only [Bc, δ]; field_simp; ring
    rw [e]
    have : δ / 2 = r / (4 * lam) := by simp only [δ]; field_simp; ring
    rw [this]
    gcongr
  have hpow : (R + δ / 2) ^ n ≤ (Bc c ^ n * (r ^ n)⁻¹) * (δ / 2) ^ n := by
    calc (R + δ / 2) ^ n ≤ (Bc c * (δ / 2) / r) ^ n := pow_le_pow_left₀ (by positivity) hcmp n
      _ = (Bc c ^ n * (r ^ n)⁻¹) * (δ / 2) ^ n := by
        rw [div_pow, mul_pow]; field_simp
  exact le_of_mul_le_mul_right (hpack.trans hpow) (by positivity)

end Global

/-! ## The `ManifoldModel` -/

section Model

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

/-- **A compact Riemannian manifold provides a `ManifoldModel`.**  Its dimension is
`finrank ℝ E`, its smooth functions are the `C^∞` functions `M → ℝ`, and the distance is the
Riemannian distance. -/
def riemannianManifoldModel : ManifoldModel M where
  dim := Module.finrank ℝ E
  one_le_dim := Module.finrank_pos
  Smooth := {f | ContMDiff I 𝓘(ℝ) ∞ f}
  smooth_const a := contMDiff_const
  smooth_sub _ _ hφ hψ := hφ.sub hψ
  ρM := (exists_bump_radius I (M := M)).choose
  ρM_pos := (exists_bump_radius I (M := M)).choose_spec.1
  ρM_le_one := (exists_bump_radius I (M := M)).choose_spec.2.1
  bump z ρ hρ hρM := by
    obtain ⟨φ, hφ, h1, h2, h3, h4⟩ :=
      (exists_bump_radius I (M := M)).choose_spec.2.2 z ρ hρ hρM
    exact ⟨φ, hφ, h1, h2, h3, h4⟩
  CM := (exists_packing_const I (M := M)).choose
  packing := (exists_packing_const I (M := M)).choose_spec

@[simp] theorem riemannianManifoldModel_dim :
    (riemannianManifoldModel I M).dim = Module.finrank ℝ E := rfl

@[simp] theorem riemannianManifoldModel_smooth :
    (riemannianManifoldModel I M).Smooth = {f : M → ℝ | ContMDiff I 𝓘(ℝ) ∞ f} := rfl

/-- The same, for a compact connected manifold carrying only its manifold topology: it is endowed
with the Riemannian distance `riemannianMetricSpace I M` (finite by connectedness, inducing the
manifold topology). -/
def riemannianManifoldModelOfConnected
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    @ManifoldModel M (riemannianMetricSpace I M) :=
  letI := riemannianMetricSpace I M
  haveI := isRiemannianManifold_riemannianMetricSpace I (M := M)
  riemannianManifoldModel I M

theorem riemannianManifoldModelOfConnected_dist
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (x y : M) :
    (letI := riemannianMetricSpace I M; dist x y) = (riemannianEDist I x y).toReal := rfl

end Model

/-! ## `C¹` maps are Lipschitz -/

section C1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

/-- A `C¹` self-map (e.g. a `C¹` diffeomorphism) of a compact Riemannian manifold is Lipschitz for
the Riemannian distance. -/
theorem exists_lipschitzWith_of_contMDiff_self (T : M → M) (hT : ContMDiff I I 1 T) :
    ∃ L : ℝ≥0, LipschitzWith L T :=
  exists_lipschitzWith_of_contMDiff T hT

end C1

end RenormalisationCLT.Manifold
