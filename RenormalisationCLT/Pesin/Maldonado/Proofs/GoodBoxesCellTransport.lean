import RenormalisationCLT.Pesin.Maldonado.Basic
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesRecentering

open Set Metric MeasureTheory

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {du ds : ℕ}

/-- The midpoint of the fine cell stays close to the origin in the new
coordinates. The origin of the new chart is a point of the old cell. -/
theorem norm_recentered_grid_center_le (A : Coord du ds ≃L[ℝ] Coord du ds)
    {b c p : Coord du ds} {s : ℝ}
    (hA : ‖(A : Coord du ds →L[ℝ] Coord du ds) - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ s)
    (hp : A p + b = 0) :
    ‖A c + b‖ ≤ (1 + s) * ‖c - p‖ := by
  have hb : b = -(A p) := by
    calc
      b = A p + b - A p := by abel
      _ = _ := by rw [hp, zero_sub]
  have hEq : A c + b = A (c - p) := by
    rw [map_sub, hb]
    abel
  have hNorm : ‖(A : Coord du ds →L[ℝ] Coord du ds)‖ ≤ 1 + s := by
    let F := (A : Coord du ds →L[ℝ] Coord du ds)
    let D := ContinuousLinearMap.id ℝ (Coord du ds)
    have h := norm_add_le D (F - D)
    rw [add_sub_cancel] at h
    exact h.trans (add_le_add (ContinuousLinearMap.norm_id_le) hA)
  rw [hEq]
  exact (A.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _))

/-- The stable and unstable widths of a normalized box give a genuine
two-sided boundary layer as soon as its coordinate space is nontrivial. -/
theorem boundaryLayer_boxSet_eq_thickening [Nontrivial (Coord du ds)]
    {c : Coord du ds} {ξ r : ℝ} (hξ : 0 < ξ) (hr : 0 < r) (hrξ : r ≤ ξ) (l : ℝ) :
    boundaryLayer (boxSet c ξ r) l = thickening l (frontier (boxSet c ξ r)) := by
  have hSub : boxSet c ξ r ⊆ ball c ξ := by
    intro p hp
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨chartCube_subset_ball _ hξ hp.1,
      chartCube_subset_ball _ hξ (chartCube_mono _ hrξ hp.2)⟩
  have hFront : (frontier (boxSet c ξ r)).Nonempty := by
    refine nonempty_frontier_iff.mpr ⟨⟨c, mem_chartCube_self _ hξ, mem_chartCube_self _ hr⟩, ?_⟩
    obtain ⟨v, hv⟩ := exists_norm_eq (Coord du ds) hξ.le
    intro h
    have hp : c + v ∈ ball c ξ := hSub (h ▸ mem_univ _)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hv] at hp
    exact lt_irrefl _ hp
  ext p
  exact (mem_thickening_iff_infDist_lt hFront).symm

/-- The change to a nearby Lyapunov chart preserves mass away from the
old grid boundary. An estimate for the old boundary controls both sides
of the new boundary, in the original ambient measure. -/
theorem recenter_fine_grid_cell_measure (μ : Measure M) [IsFiniteMeasure μ]
    (e e' : OpenPartialHomeomorph (Coord du ds) M)
    (A : Coord du ds ≃L[ℝ] Coord du ds) (b c : Coord du ds)
    {u v l s ε : ℝ} (P : Set M)
    (hl : 0 < l) (hlv : 20 * l < v) (hvu : v ≤ u) (hs : s ≤ 1 / 2)
    (hA : ‖(A : Coord du ds →L[ℝ] Coord du ds) - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ s)
    (hWidth : 2 * s * (Real.sqrt ((max du ds : ℕ) + 1) * (u + 10 * l)) ≤ l)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hTrans : ∀ p ∈ e.source, A p + b ∈ e'.source ∧ e' (A p + b) = e p) :
    let Q := euclideanRectangle c (u + 10 * l) (v + 10 * l)
    let L := thickening (30 * l) (frontier Q)
    let R := euclideanRectangle (A c + b) u v
    Q ⊆ e.source →
    μ.real (e '' (Q ∩ L)) ≤ ε * μ.real (e '' Q) →
    μ.real ((e '' Q) ∩ Pᶜ) ≤ ε * μ.real (e '' Q) →
    R ⊆ e'.source ∧ e' '' R ⊆ e '' Q ∧
      (1 - ε) * μ.real (e '' Q) ≤ μ.real (e' '' R) ∧
      μ.real (e' '' thickening l (frontier R)) ≤ (ε / (1 - ε)) * μ.real (e' '' R) ∧
      μ.real ((e' '' R) ∩ Pᶜ) ≤ (ε / (1 - ε)) * μ.real (e' '' R) := by
  let f := fun p : Coord du ds => A p + b
  let Q := euclideanRectangle c (u + 10 * l) (v + 10 * l)
  let L := thickening (30 * l) (frontier Q)
  let R := euclideanRectangle (f c) u v
  change Q ⊆ e.source → μ.real (e '' (Q ∩ L)) ≤ ε * μ.real (e '' Q) →
    μ.real ((e '' Q) ∩ Pᶜ) ≤ ε * μ.real (e '' Q) →
    R ⊆ e'.source ∧ e' '' R ⊆ e '' Q ∧
      (1 - ε) * μ.real (e '' Q) ≤ μ.real (e' '' R) ∧
      μ.real (e' '' thickening l (frontier R)) ≤ (ε / (1 - ε)) * μ.real (e' '' R) ∧
      μ.real ((e' '' R) ∩ Pᶜ) ≤ (ε / (1 - ε)) * μ.real (e' '' R)
  intro hQ hL hPesin
  obtain ⟨hInner, hOuter, hBound⟩ := recenter_fine_grid_cell A b c hl hlv hvu hs hA hWidth
  change R ⊆ f '' Q at hOuter
  change thickening l (frontier R) ⊆ f '' (Q ∩ L) at hBound
  have hIm (S : Set (Coord du ds)) (hS : S ⊆ Q) : e' '' (f '' S) = e '' S := by
    rw [image_image]
    exact image_congr fun p hp => (hTrans p (hQ (hS hp))).2
  have hRSrc : R ⊆ e'.source := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hOuter hp
    exact (hTrans q (hQ hq)).1
  have hOuter' : e' '' R ⊆ e '' Q := by
    rw [← hIm Q Subset.rfl]
    exact image_mono hOuter
  have hInner' : e '' Q \ e '' (Q ∩ L) ⊆ e' '' R := by
    rintro m ⟨⟨p, hp, rfl⟩, hm⟩
    have hp' : p ∈ Q \ L := ⟨hp, fun h => hm (mem_image_of_mem e ⟨hp, h⟩)⟩
    rw [← (hTrans p (hQ hp)).2]
    exact mem_image_of_mem e' (hInner (mem_image_of_mem f hp'))
  have hBound' : e' '' thickening l (frontier R) ⊆ e '' (Q ∩ L) := by
    rw [← hIm (Q ∩ L) inter_subset_left]
    exact image_mono hBound
  exact ⟨hRSrc, hOuter', measureReal_bounds_of_recenter μ _ _ _ _ _ hε₀ hε₁
    hInner' hOuter' hBound' hL hPesin⟩

/-- A retained fine cell gives a normalized good box at its selected
regular center, with the ambient boundary and regular-set mass bounds. -/
theorem normalize_recentered_fine_cell [Nontrivial (Coord du ds)]
    {T : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ] {lam δ : ℝ}
    (C : LyapunovCharts T μ lam δ du ds)
    {x y : M} {c p : Coord du ds} {τ ξ r l s ε : ℝ}
    (A : Coord du ds ≃L[ℝ] Coord du ds) (b : Coord du ds)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hr : 0 < r) (hrξ : r ≤ ξ) (hl : 0 < l)
    (hy : y ∈ C.pesinSet τ) (hSmall : 3 * ξ ≤ τ) (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hs : s ≤ 1 / 2)
    (hA : ‖(A : Coord du ds →L[ℝ] Coord du ds) - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ s)
    (hpy : C.chart x p = y)
    (hTrans : ∀ q ∈ (C.chart x).source,
      A q + b ∈ (C.chart y).source ∧ C.chart y (A q + b) = C.chart x q) :
    let u := ξ / Real.sqrt (du + 1)
    let v := r / Real.sqrt (ds + 1)
    let Q := euclideanRectangle c (u + 10 * l) (v + 10 * l)
    let L := thickening (30 * l) (frontier Q)
    let c' := A c + b
    let R := boxSet c' ξ r
    20 * l < v → v ≤ u →
    Real.sqrt (du + 1) * (u + 10 * l) ≤ (4 / 3) * ξ →
    Real.sqrt (ds + 1) * (v + 10 * l) ≤ (4 / 3) * ξ →
    2 * s * (Real.sqrt ((max du ds : ℕ) + 1) * (u + 10 * l)) ≤ l →
    Q ⊆ (C.chart x).source → p ∈ Q →
    μ.real (C.chart x '' (Q ∩ L)) ≤ ε * μ.real (C.chart x '' Q) →
    μ.real ((C.chart x '' Q) ∩ (C.pesinSet τ)ᶜ) ≤ ε * μ.real (C.chart x '' Q) →
    ‖c'‖ < 2 * τ⁻¹ ^ 2 * ξ ∧ R ⊆ ball 0 (C.rad y) ∧
    C.chart y '' R ⊆ C.chart x '' Q ∧
    (1 - ε) * μ.real (C.chart x '' Q) ≤ μ.real (C.chart y '' R) ∧
    μ.real (C.chart y '' boundaryLayer R l) ≤ (ε / (1 - ε)) * μ.real (C.chart y '' R) ∧
    μ.real ((C.chart y '' R) ∩ (C.pesinSet τ)ᶜ) ≤ (ε / (1 - ε)) * μ.real (C.chart y '' R) := by
  dsimp only
  intro hlv hvu hu hv hWidth hQ hp hL hPesin
  let u := ξ / Real.sqrt (du + 1)
  let v := r / Real.sqrt (ds + 1)
  let c' := A c + b
  let R := boxSet c' ξ r
  have hR : R = euclideanRectangle c' u v := by
    simp only [R, boxSet, chartCube, euclideanRectangle, Fintype.card_fin, u, v]
  have hZero : A p + b = 0 := by
    refine (C.chart y).injOn (hTrans p (hQ hp)).1
      (C.ball_subset_source y hy.1 (mem_ball_self (C.rad_pos y hy.1))) ?_
    exact (hTrans p (hQ hp)).2.trans (hpy.trans (C.chart_zero y hy.1).symm)
  have hNorm : ‖c - p‖ < (4 / 3) * ξ := by
    have hu₀ : 0 < u + 10 * l := by dsimp [u]; positivity
    have hv₀ : 0 < v + 10 * l := by dsimp [v]; positivity
    have hp₁ := norm_sub_lt_of_mem_euclideanCube hu₀ hp.1
    have hp₂ := norm_sub_lt_of_mem_euclideanCube hv₀ hp.2
    simp only [Fintype.card_fin] at hp₁ hp₂
    rw [norm_sub_rev c p, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_lt_iff]
    exact ⟨hp₁.trans_le hu, hp₂.trans_le hv⟩
  have hs₀ := (norm_nonneg _).trans hA
  have hCtr : ‖c'‖ < 2 * ξ := by
    calc
      _ ≤ (1 + s) * ‖c - p‖ := norm_recentered_grid_center_le A hA hZero
      _ < (1 + s) * ((4 / 3) * ξ) := mul_lt_mul_of_pos_left hNorm (by linarith)
      _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hs) hξ.le]
  have hτ₁ : τ ≤ 1 := hy.2.trans (C.rad_le_one y)
  have hInv : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).2 hτ₁
  have hCtr' : ‖c'‖ < 2 * τ⁻¹ ^ 2 * ξ := hCtr.trans_le
    (mul_le_mul_of_nonneg_right (by nlinarith only [one_le_pow₀ hInv (n := 2)]) hξ.le)
  have hRBall : R ⊆ ball 0 (C.rad y) := by
    intro q hq
    have hqU := chartCube_subset_ball _ hξ hq.1
    have hqS := chartCube_subset_ball _ hξ (chartCube_mono _ hrξ hq.2)
    have hqN : ‖q - c'‖ < ξ := by
      simpa only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, max_lt_iff, mem_ball, dist_eq_norm]
        using And.intro hqU hqS
    have hqBound : ‖q‖ ≤ ‖c'‖ + ‖q - c'‖ := by
      simpa only [add_sub_cancel] using norm_add_le c' (q - c')
    exact mem_ball_zero_iff.mpr (lt_of_lt_of_le (by linarith only [hqBound, hCtr, hqN, hSmall]) hy.2)
  have hBdry : boundaryLayer R l = thickening l (frontier R) :=
    boundaryLayer_boxSet_eq_thickening hξ hr hrξ l
  obtain ⟨_, hOuter, hMass, hBound, hBlock⟩ :=
    recenter_fine_grid_cell_measure μ (C.chart x) (C.chart y) A b c (C.pesinSet τ)
      hl hlv hvu hs hA hWidth hε hε₁ hTrans hQ hL hPesin
  have hBoundR : μ.real (C.chart y '' boundaryLayer R l) ≤
      ε / (1 - ε) * μ.real (C.chart y '' R) := by
    rw [hBdry]
    simpa only [hR] using hBound
  change ‖c'‖ < 2 * τ⁻¹ ^ 2 * ξ ∧ R ⊆ ball 0 (C.rad y) ∧ _
  refine ⟨hCtr', hRBall, ?_⟩
  refine ⟨?_, ?_, hBoundR, ?_⟩
  · change C.chart y '' R ⊆ _
    rwa [hR]
  · change _ ≤ μ.real (C.chart y '' R)
    rwa [hR]
  · change μ.real ((C.chart y '' R) ∩ _) ≤ ε / (1 - ε) * μ.real (C.chart y '' R)
    simpa only [hR] using hBlock

end RenormalisationCLT.Pesin.Maldonado
