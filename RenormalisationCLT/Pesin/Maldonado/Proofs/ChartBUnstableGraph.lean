import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBCommonSlope
import RenormalisationCLT.Pesin.Maldonado.Proofs.ChartBFiniteHorizon
import RenormalisationCLT.Manifold.RiemannianDistance

/-! The unstable graph theorem in genuine coherent Lyapunov charts. -/

open Set Filter Metric MeasureTheory Topology Bundle
open scoped ContDiff Manifold NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {T' : M ≃ₘ^1⟮I, I⟯ M} {μ : Measure M} {lam : ℝ}

private theorem exists_transverse_precision (hlam : 0 < lam) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      2 * δ ≤ lam - Real.sqrt δ ∧
      (Real.exp δ + 2 * δ) * Real.exp (-(lam - Real.sqrt δ - 2 * δ)) < 1 := by
  let f (s : ℝ) := lam - Real.sqrt s - 2 * s
  let g (s : ℝ) := (Real.exp s + 2 * s) * Real.exp (-(f s))
  have hf : Continuous f := by
    have hs := Real.continuous_sqrt
    dsimp [f]
    fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hf₀ : 0 < f 0 := by simpa [f] using hlam
  have hg₀ : g 0 < 1 := by
    simpa [g, f] using Real.exp_lt_one_iff.mpr (neg_neg_of_pos hlam)
  obtain ⟨δ₀, hδ₀, hnear⟩ := Metric.mem_nhds_iff.mp
    ((continuousAt_const.eventually_lt hf.continuousAt hf₀).and (hg.continuousAt.eventually_lt_const hg₀))
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  have hmem : δ ∈ ball (0 : ℝ) δ₀ := by
    simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ.1] using hδ.2
  obtain ⟨hfδ, hgδ⟩ := hnear hmem
  exact ⟨(sub_pos.mp hfδ).le, hgδ⟩

private theorem isC1Hol_of_smaller_exponent {du ds : ℕ} {g : Eu du → Eu ds} {α β K : ℝ}
    (hg : IsC1Hol α K g) (hβ : 0 < β) (hβα : β ≤ α) (hK : 0 ≤ K) :
    IsC1Hol β (2 * K) g := by
  refine ⟨hg.1, fun a => (hg.2.1 a).trans (by linarith), fun a b => ?_⟩
  by_cases h : ‖a - b‖ ≤ 1
  · refine (hg.2.2 a b).trans ?_
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge'
      (norm_nonneg _) h hβ.le hβα) (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  · have h' := Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) hβ.le
    calc
      _ ≤ ‖fderiv ℝ g a‖ + ‖fderiv ℝ g b‖ := norm_sub_le _ _
      _ ≤ 2 * K := by linarith only [hg.2.1 a, hg.2.1 b]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h'

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Nearby plaques in coherent Lyapunov charts are graphs over the common
unstable ball. Their derivatives have a uniform Hölder bound along and
across the plaques. This version also records the radius of the source
plaque and containment in the common chart ball. -/
theorem unstable_graph_in_chart_proof (hlam : 0 < lam) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ du ds : ℕ,
      ∀ (C : LyapunovCharts T'.toHomeomorph μ lam δ du ds),
      HasCoherentAffineCharts (I := I) C →
      ∃ τ₁ > 0, ∀ τ ∈ Ioo 0 τ₁, ∃ α ε K : ℝ, 0 < α ∧ 0 < ε ∧
        ∀ x ∈ C.pesinSet τ, ∃ g : M → Eu du → Eu ds,
          (∀ y ∈ C.pesinSet τ, dist x y < ε →
            IsC1Hol α K (g y) ∧
            (∀ a : Eu du, ‖a‖ < τ / 2 → ((a, g y a) : Coord du ds) ∈ ball 0 τ ∧
              C.chart x (a, g y a) ∈ C.localUnstable y τ ∧
              C.chart x (a, g y a) ∈ C.localUnstable y (Real.exp (-δ) * C.rad y)) ∧
            ∀ p ∈ ball (0 : Coord du ds) (C.rad x), ‖p.1‖ < τ / 2 →
              C.chart x p ∈ C.localUnstable y (C.rad y) → p.2 = g y p.1) ∧
          ∀ y₁ ∈ C.pesinSet τ, ∀ y₂ ∈ C.pesinSet τ, dist x y₁ < ε → dist x y₂ < ε →
            ∀ a₁ a₂ : Eu du, ‖a₁‖ < τ / 2 → ‖a₂‖ < τ / 2 →
              ‖fderiv ℝ (g y₁) a₁ - fderiv ℝ (g y₂) a₂‖ ≤
                K * ‖((a₁, g y₁ a₁) : Coord du ds) - (a₂, g y₂ a₂)‖ ^ α := by
  classical
  let T := T'.toHomeomorph
  obtain ⟨G₀, hG₀⟩ := Manifold.exists_lipschitzWith_of_contMDiff (I := I) (J := I)
    T'.symm T'.symm.contMDiff
  let G := max 1 G₀
  have hG : 1 ≤ G := le_max_left _ _
  have hLip : LipschitzWith G T.symm := hG₀.weaken (le_max_right _ _)
  obtain ⟨δ₀, hδ₀, hδSmall⟩ := exists_transverse_precision hlam
  obtain ⟨δ₂, hδ₂, hLocal⟩ := unstable_plaque_graph_in_chart (I := I) (T' := T') (μ := μ) hlam
  obtain ⟨δ₃, hδ₃, hGraph⟩ := unstable_manifold_theorem_proof (M := M) lam hlam
  refine ⟨min δ₀ (min δ₂ δ₃), lt_min hδ₀ (lt_min hδ₂ hδ₃), ?_⟩
  intro δ hδ du ds C hC
  have hδpos := hδ.1
  obtain ⟨hγ, hSpectral⟩ := hδSmall δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  obtain ⟨τ₁, hτ₁, hPlaques⟩ := hLocal δ
    ⟨hδ.1, hδ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩ du ds C hC
  obtain ⟨_, _, _, hDynamics⟩ := hGraph δ
    ⟨hδ.1, hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩ T μ du ds C
  choose! η hηGraph hηZero hηDZero hηLip hηHol hηBack using hDynamics
  have hη (x : M) (hx : x ∈ C.reg) : C.chartUnstable x = {p | p.2 = η x p.1} ∧
      η x 0 = 0 ∧ ContDiff ℝ 1 (η x) ∧ LipschitzWith 1 (η x) :=
    ⟨hηGraph x hx, hηZero x hx, (hηHol x hx).1, hηLip x hx⟩
  have hSmooth (z : M) (hz : z ∈ C.reg) (w : M) (hw : w ∈ C.reg) :
      ContDiffOn ℝ 1 ((C.chart z).symm ∘ C.chart w)
        ((C.chart w).source ∩ (C.chart w) ⁻¹' (C.chart z).target) := by
    obtain ⟨centre, frame, heq, _⟩ := hC
    rw [heq ⟨z, hz⟩, heq ⟨w, hw⟩]
    exact PesinUnstable.Charts.contDiffOn_affineChart_transition I _ _ _ _ _ _
  refine ⟨min τ₁ (1 / 2), lt_min hτ₁ (by norm_num), ?_⟩
  intro τ hτ
  have hτpos := hτ.1
  have hα₂ := C.α₂_pos
  obtain ⟨α₀, ε, K₀, hα₀, hε, hEvery⟩ :=
    hPlaques τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
  let K := max K₀ 0
  let k := Real.exp δ + 2 * δ
  let q := Real.exp (-(lam - Real.sqrt δ - 2 * δ))
  let B := ((G : ℝ) * Real.exp δ) ^ C.α₂
  let r := (k + 1) * B
  let p := (G : ℝ) * Real.exp (2 * δ)
  let s := 4 * τ⁻¹ ^ 3
  let A₀ := (1 + K) * 2 * (2 * (2 * τ⁻¹ ^ 2))
  let B₀ := (1 + K) * 2 * (2 * (δ * τ⁻¹ ^ C.α₂ * B) * (2 * τ⁻¹ ^ 2)) * τ⁻¹ ^ C.α₂
  let l := -Real.log (k * q)
  let b := Real.log (max 2 (max r (p ^ C.α₂)))
  let K' := A₀ * Real.exp l + max B₀ (2 * K * s ^ C.α₂)
  let α := min (l * (C.α₂ / (2 * b))) (C.α₂ / 2)
  let α' := min α α₀
  have hK : 0 ≤ K := le_max_right _ _
  have hB : 1 ≤ B := Real.one_le_rpow
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hG) (Real.one_le_exp hδ.1.le)) C.α₂_pos.le
  have hk : 0 < k := add_pos_of_pos_of_nonneg (Real.exp_pos _) (by positivity)
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hk.le) hB
  have hp : 1 ≤ p :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hG) (Real.one_le_exp (by positivity))
  have hq₀ : 0 < k * q := mul_pos hk (Real.exp_pos _)
  have hq₁ : k * q < 1 := hSpectral
  have hA₀ : 0 ≤ A₀ := by dsimp [A₀]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; have := zero_le_one.trans hB; positivity
  have hl : 0 < l := neg_pos.mpr (Real.log_neg hq₀ hq₁)
  have hb : 0 < b := Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hα : 0 < α := by dsimp [α]; positivity
  have hα' : 0 < α' := lt_min hα hα₀
  refine ⟨α', ε, max (2 * K) K', hα', hε, ?_⟩
  intro x hx
  let Y := {y : M // y ∈ C.pesinSet τ ∧ dist x y < ε}
  choose g hg hCenter hSlope hInside hUnique hWE using fun y : Y =>
    hEvery x hx y y.property.1 y.property.2
  let W (y : Y) := Classical.choice (hWE y)
  let g' (y : M) : Eu du → Eu ds := if hy : y ∈ C.pesinSet τ ∧ dist x y < ε then g ⟨y, hy⟩ else 0
  let Z := {z : Y × Eu du // ‖z.2‖ < τ / 2}
  let coords (z : Z) : Coord du ds := (z.1.2, g z.1.1 z.1.2)
  let : PseudoMetricSpace Z := PseudoMetricSpace.induced coords inferInstance
  let S (z : Z) := fderiv ℝ (g z.1.1) z.1.2
  have hCoord (z : Z) : coords z ∈ ball 0 τ :=
    (hInside z.1.1 _ z.property).1
  have hCoeff (z : Z) : ‖S z‖ ≤ K := ((hg z.1.1).2.1 z.1.2).trans (le_max_left _ _)
  have hCompare (N : ℕ) (z w : Z) (hNear : s * p ^ N * dist z w < 1) :
      ‖S z - S w‖ ≤ A₀ * (k * q) ^ N + B₀ * r ^ N * dist z w ^ C.α₂ := by
    let d := dist (C.chart x (coords z)) (C.chart x (coords w))
    have hInv : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.1.le
    have hsx : (C.rad x)⁻¹ ≤ τ⁻¹ := inv_anti₀ hτ.1 hx.2
    have hd : d ≤ τ⁻¹ * dist z w :=
      (C.dist_chart_le _ hx.1 _ (ball_subset_ball hx.2 (hCoord z)) _
        (ball_subset_ball hx.2 (hCoord w))).trans
          (mul_le_mul_of_nonneg_right hsx dist_nonneg)
    have he : 4 * τ⁻¹ ^ 2 * p ^ N * d < 1 := by
      refine (mul_le_mul_of_nonneg_left hd (by dsimp [p]; positivity)).trans_lt ?_
      convert hNear using 1
      dsimp [s]
      ring
    have ht := common_slope_sub_le_of_finite_horizon (I := I) (C := C) hτ.1 hδ.1.le hγ hG hLip η hη
      (by simpa only [show -(lam - Real.sqrt δ) = -lam + Real.sqrt δ by ring] using hηBack)
      hSmooth (W z.1.1) (W w.1.1)
      z.1.1.property.1 w.1.1.property.1 (hg z.1.1).1 (hg w.1.1).1 (hCoeff z)
      z.property w.property he
    exact ht.trans (by
      have hdPow : d ^ C.α₂ ≤ τ⁻¹ ^ C.α₂ * dist z w ^ C.α₂ := by
        rw [← Real.mul_rpow hInv dist_nonneg]
        exact Real.rpow_le_rpow dist_nonneg hd C.α₂_pos.le
      have hBpos := zero_le_one.trans hB
      have hrPos := zero_le_one.trans hr
      calc
        _ ≤ (1 + K) * 2 * (2 * (2 * τ⁻¹ ^ 2) * (k * q) ^ N +
            2 * (δ * τ⁻¹ ^ C.α₂ * B) * (2 * τ⁻¹ ^ 2) * r ^ N *
              (τ⁻¹ ^ C.α₂ * dist z w ^ C.α₂)) := by gcongr
        _ = _ := by dsimp [A₀, B₀]; ring)
  obtain ⟨_, _, hTrans⟩ := holder_of_finite_horizon C.α₂_pos hA₀ hB₀ hK hq₀ hq₁
    (by dsimp [s]; positivity) hp hr hCoeff hCompare
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  refine ⟨g', ?_, ?_⟩
  · intro y hy hyx
    let j : Y := ⟨y, hy, hyx⟩
    have hgEq : g' y = g j := dite_eq_left ⟨hy, hyx⟩
    rw [hgEq]
    have hHol : IsC1Hol α' (2 * K) (g j) := isC1Hol_of_smaller_exponent
      ⟨(hg j).1, fun a => ((hg j).2.1 a).trans (le_max_left _ _),
        fun a b => ((hg j).2.2 a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (norm_nonneg _) _))⟩ hα' (min_le_right _ _) hK
    refine ⟨⟨hHol.1, fun a => (hHol.2.1 a).trans (le_max_left _ _),
      fun a b => (hHol.2.2 a b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))⟩, fun a ha => ?_, hUnique j⟩
    refine ⟨(hInside j a ha).1, ?_, (hInside j a ha).2⟩
    exact (W j).mem_localUnstable hτ.1 hy ha
  · intro y₁ hy₁ y₂ hy₂ hy₁x hy₂x a₁ a₂ ha₁ ha₂
    let z : Z := ⟨(⟨y₁, hy₁, hy₁x⟩, a₁), ha₁⟩
    let w : Z := ⟨(⟨y₂, hy₂, hy₂x⟩, a₂), ha₂⟩
    have hdist : dist z w ≤ 1 := by
      change dist (coords z) (coords w) ≤ 1
      have hz := mem_ball_zero_iff.mp (hCoord z)
      have hw := mem_ball_zero_iff.mp (hCoord w)
      have ht := dist_triangle_right (coords z) (coords w) 0
      rw [dist_zero_right, dist_zero_right] at ht
      linarith [hτ.2.trans_le (min_le_right τ₁ (1 / 2))]
    have h := hTrans z w hdist
    have hPow : dist z w ^ α ≤ dist z w ^ α' :=
      Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hdist hα'.le (min_le_left _ _)
    have h' : ‖S z - S w‖ ≤ max (2 * K) K' * dist z w ^ α' :=
      h.trans (mul_le_mul (le_max_right _ _) hPow (Real.rpow_nonneg dist_nonneg _)
        (hK'.trans (le_max_right _ _)))
    have hDistNorm : dist z w = ‖coords z - coords w‖ :=
      dist_eq_norm (coords z) (coords w)
    rw [hDistNorm] at h'
    simpa only [g', dite_eq_left (And.intro hy₁ hy₁x), dite_eq_left (And.intro hy₂ hy₂x), z, w,
      S, coords] using h'

end RenormalisationCLT.Pesin.Maldonado
