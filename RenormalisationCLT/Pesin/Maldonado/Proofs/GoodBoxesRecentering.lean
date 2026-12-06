import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesRectangles
import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesShifting
import Mathlib.Analysis.Calculus.MeanValue

/-! Measure bounds transferring from a grid cell to the recentered box. -/

namespace RenormalisationCLT.Pesin.Maldonado

open Set MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- A recentered cell that contains the old cell away from its boundary
preserves its mass up to the allowed boundary loss. The two exceptional
mass bounds transfer to its boundary layer and Pesin-set complement. -/
theorem measureReal_bounds_of_recenter (μ : Measure X) [IsFiniteMeasure μ]
    (A C L B P : Set X) {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε < 1)
    (hInner : A \ L ⊆ C) (hOuter : C ⊆ A) (hBoundary : B ⊆ L)
    (hL : μ.real L ≤ ε * μ.real A) (hPesin : μ.real (A ∩ Pᶜ) ≤ ε * μ.real A) :
    (1 - ε) * μ.real A ≤ μ.real C ∧
      μ.real B ≤ (ε / (1 - ε)) * μ.real C ∧
      μ.real (C ∩ Pᶜ) ≤ (ε / (1 - ε)) * μ.real C := by
  have hCover : A ⊆ C ∪ L := by
    intro x hx
    by_cases h : x ∈ L
    · exact Or.inr h
    · exact Or.inl (hInner ⟨hx, h⟩)
  have h := (measureReal_mono (μ := μ) hCover).trans (measureReal_union_le C L)
  have hMass : (1 - ε) * μ.real A ≤ μ.real C := by linarith only [h, hL]
  have hRatio : ε * μ.real A ≤ ε / (1 - ε) * μ.real C := by
    calc
      _ = (ε / (1 - ε)) * ((1 - ε) * μ.real A) := by
        rw [← mul_assoc, div_mul_cancel₀ ε (sub_pos.mpr hε₁).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hMass (div_nonneg hε (sub_pos.mpr hε₁).le)
  refine ⟨hMass, (measureReal_mono hBoundary).trans (hL.trans hRatio), ?_⟩
  exact (measureReal_mono (inter_subset_inter_left _ hOuter)).trans (hPesin.trans hRatio)

section Rectangles

open Metric

/-- A small cell meeting the interior away from the enlarged boundary has
its entire thickening in the open atom. Thus restricting the measure to
that atom does not alter the mass of the cell's boundary layer. -/
theorem thickening_cell_subset_of_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A C : Set E} (hA : IsOpen A) {x : E} (hx : x ∈ A) {s d : ℝ}
    (hs : 0 < s) (hd : 0 ≤ d) (hcd : ∀ y ∈ C, dist y x ≤ d)
    (hcore : x ∉ thickening (s + d) (frontier A)) :
    thickening s C ⊆ A := by
  have hPos := add_pos_of_pos_of_nonneg hs hd
  have hBall : ball x (s + d) ⊆ A :=
    ball_subset_of_notMem_thickening_frontier hA hx hPos
      (convex_ball x (s + d)).isPreconnected hcore
  intro y hy
  obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.mp hy
  refine hBall (mem_ball.mpr ?_)
  exact (dist_triangle y z x).trans_lt (add_lt_add_of_lt_of_le hyz (hcd z hz))

variable {ι : Type*} [Fintype ι] {du ds : ℕ}

local notation "Coordinates" => EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)

private theorem mem_euclideanCube_shrunk_of_ball_subset
    {c x : EuclideanSpace ℝ ι} {r t q : ℝ} (hq : 0 ≤ q) (hqt : q < t)
    (hBall : ball x t ⊆ euclideanCube c r) : x ∈ euclideanCube c (r - q) := by
  classical
  intro i
  let e : EuclideanSpace ℝ ι := PiLp.single 2 i q
  have he : ‖e‖ = q := by rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hq]
  have hAdd : x + e ∈ ball x t := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, he]
  have hSub : x - e ∈ ball x t := by
    rwa [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, he]
  have h₁ := hBall hAdd i
  have h₂ := hBall hSub i
  change |(x + e) i - c i| < r at h₁
  change |(x - e) i - c i| < r at h₂
  have hei : e i = q := by simp [e]
  rw [PiLp.add_apply, hei, abs_lt] at h₁
  rw [PiLp.sub_apply, hei, abs_lt] at h₂
  change |x i - c i| < r - q
  exact abs_lt.mpr ⟨by linarith only [h₂.1], by linarith only [h₁.2]⟩

/-- Removing a boundary layer leaves a rectangle contained in every strictly
smaller contraction of the same width. This uses the Euclidean metric, since
displacement along a single coordinate has length equal to its absolute value. -/
theorem euclideanRectangle_sdiff_thickening_subset_shrunk
    (c : Coordinates) {ξ r t q : ℝ} (hq : 0 ≤ q) (hqt : q < t) :
    euclideanRectangle c ξ r \ thickening t (frontier (euclideanRectangle c ξ r)) ⊆
      euclideanRectangle c (ξ - q) (r - q) := by
  intro x hx
  have ht : 0 < t := hq.trans_lt hqt
  have hBall := ball_subset_of_notMem_thickening_frontier (isOpen_euclideanRectangle c ξ r)
    hx.1 ht (convex_ball x t).isPreconnected hx.2
  have hu : ball x.1 t ⊆ euclideanCube c.1 ξ := by
    intro y hy
    have h : (y, x.2) ∈ ball x t := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨mem_ball.mp hy, by simpa only [dist_self] using ht⟩
    exact (hBall h).1
  have hs : ball x.2 t ⊆ euclideanCube c.2 r := by
    intro y hy
    have h : (x.1, y) ∈ ball x t := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa only [dist_self] using ht, mem_ball.mp hy⟩
    exact (hBall h).2
  exact ⟨mem_euclideanCube_shrunk_of_ball_subset hq hqt hu,
    mem_euclideanCube_shrunk_of_ball_subset hq hqt hs⟩

omit [Fintype ι] in
private theorem abs_sub_le_of_mem_closure_euclideanCube
    {c x : EuclideanSpace ℝ ι} {r : ℝ} (hx : x ∈ closure (euclideanCube c r)) (i : ι) :
    |x i - c i| ≤ r := by
  have hClosed : IsClosed {x : EuclideanSpace ℝ ι | |x i - c i| ≤ r} :=
    isClosed_le ((PiLp.continuous_apply 2 (fun _ : ι => ℝ) i).sub continuous_const).abs
      continuous_const
  exact closure_minimal (fun y hy => (hy i).le) hClosed hx

private theorem mem_euclideanCube_expanded_of_dist_lt {x y c : EuclideanSpace ℝ ι}
    {r t : ℝ} (hxy : dist x y < t) (hy : y ∈ closure (euclideanCube c r)) :
    x ∈ euclideanCube c (r + t) := by
  intro i
  have hDist := (PiLp.dist_apply_le x y i).trans_lt hxy
  rw [Real.dist_eq] at hDist
  have hClose := abs_sub_le_of_mem_closure_euclideanCube hy i
  change |x i - c i| < r + t
  calc
    _ ≤ |x i - y i| + |y i - c i| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (x i - y i) (y i - c i)
    _ < _ := by linarith only [hDist, hClose]

/-- The full boundary layer is inside the expanded rectangle. -/
theorem thickening_frontier_euclideanRectangle_subset_expanded
    (c : Coordinates) (ξ r t : ℝ) :
    thickening t (frontier (euclideanRectangle c ξ r)) ⊆ euclideanRectangle c (ξ + t) (r + t) := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  rw [Prod.dist_eq, max_lt_iff] at hxy
  have hy' : y ∈ closure (euclideanCube c.1 ξ ×ˢ euclideanCube c.2 r) := hy.1
  rw [closure_prod_eq] at hy'
  exact ⟨mem_euclideanCube_expanded_of_dist_lt hxy.1 hy'.1,
    mem_euclideanCube_expanded_of_dist_lt hxy.2 hy'.2⟩

end Rectangles

/-- A derivative close to the identity gives an absolute error relative to
translation along a convex chart domain. The strict bound below one also
implies differentiability, since Lean's totalized derivative at a
nondifferentiability point is zero. -/
theorem norm_change_sub_le_of_fderiv_sub_id_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {φ : E → E} {U : Set E} (hU : Convex ℝ U) {η : ℝ} (hη : η < 1)
    (h : ∀ z ∈ U, ‖fderiv ℝ φ z - ContinuousLinearMap.id ℝ E‖ ≤ η)
    {x b : E} (hx : x ∈ U) (hb : b ∈ U) :
    ‖(φ x - φ b) - (x - b)‖ ≤ η * ‖x - b‖ := by
  have hDiff (z : E) (hz : z ∈ U) : DifferentiableAt ℝ φ z := by
    by_contra hn
    have h' := h z hz
    rw [fderiv_zero_of_not_differentiableAt hn, zero_sub, norm_neg, ContinuousLinearMap.norm_id] at h'
    exact (not_le_of_gt hη) h'
  let g (z : E) := φ z - z
  have hg (z : E) (hz : z ∈ U) : DifferentiableAt ℝ g z :=
    (hDiff z hz).sub differentiableAt_id
  have hDeriv (z : E) (hz : z ∈ U) : ‖fderiv ℝ g z‖ ≤ η := by
    change ‖fderiv ℝ (φ - id) z‖ ≤ η
    rw [fderiv_sub (hDiff z hz) differentiableAt_id, fderiv_id]
    exact h z hz
  have hErr := hU.norm_image_sub_le_of_norm_fderiv_le hg hDeriv hb hx
  convert hErr using 1
  dsimp [g]
  abel_nf

/-- For a change of coordinates close to the identity, reading the
rectangle in the opposite direction increases the error by at most two. -/
theorem norm_symm_sub_id_le_of_norm_sub_id_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E ≃L[ℝ] E) {s : ℝ}
    (hs : s ≤ 1 / 2) (hA : ‖(A : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ s) :
    ‖(A.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E‖ ≤ 2 * s := by
  have hs₀ := (norm_nonneg _).trans hA
  have hInv : ‖(A.symm : E →L[ℝ] E)‖ ≤ 2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro y
    let x := A.symm y
    have hAx : A x = y := A.apply_symm_apply y
    have hsplit : x = y - ((A : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) x := by
      simp [hAx]
    have h1 : ‖x‖ ≤ ‖y‖ + ‖((A : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) x‖ := by
      conv_lhs => rw [hsplit]
      exact norm_sub_le _ _
    have h2 : ‖((A : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E) x‖ ≤ (1 / 2) * ‖x‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hA.trans hs) (norm_nonneg _))
    change ‖x‖ ≤ 2 * ‖y‖
    linarith
  have hdecomp : (A.symm : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E =
      -((A.symm : E →L[ℝ] E) ∘L ((A : E →L[ℝ] E) - ContinuousLinearMap.id ℝ E)) := by
    ext x
    simp
  rw [hdecomp, norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hInv hA (norm_nonneg _) (by positivity))

section AffineRectangles

variable {du ds : ℕ}

local notation "Coordinates" => EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)

/-- An affine change of coordinates close to translation sandwiches the
image of an anisotropic rectangle between enlarged and shrunken rectangles. -/
theorem affine_image_rectangle_between
    (A : Coordinates ≃L[ℝ] Coordinates) (b c : Coordinates) {ξ r l s : ℝ}
    (hl : 0 ≤ l) (hr : l < r) (hrξ : r ≤ ξ) (hs : s ≤ 1 / 2)
    (hA : ‖(A : Coordinates →L[ℝ] Coordinates) - ContinuousLinearMap.id ℝ Coordinates‖ ≤ s)
    (hWidth : 2 * s * (Real.sqrt ((max du ds : ℕ) + 1) * ξ) ≤ l) :
    euclideanRectangle (A c + b) (ξ - l) (r - l) ⊆
        (fun p => A p + b) '' euclideanRectangle c ξ r ∧
      (fun p => A p + b) '' euclideanRectangle c ξ r ⊆
        euclideanRectangle (A c + b) (ξ + l) (r + l) := by
  have hs₀ := (norm_nonneg _).trans hA
  let D := Real.sqrt ((max du ds : ℕ) + 1)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hF : MapsTo (fun p => A p + b) (euclideanRectangle c ξ r)
      (euclideanRectangle (A c + b) (ξ + l) (r + l)) := by
    apply mapsTo_euclideanRectangle_of_sub_error
    intro p hp
    have hEq : ((A p + b) - (A c + b)) - (p - c) =
        ((A : Coordinates →L[ℝ] Coordinates) - ContinuousLinearMap.id ℝ Coordinates) (p - c) := by
      simp only [map_sub, sub_apply, ContinuousLinearMap.id_apply, add_sub_add_right_eq_sub]
      change A p - A c - (p - c) = A p - p - (A c - c)
      abel
    rw [hEq]
    have hP := (norm_sub_lt_of_mem_euclideanRectangle (hl.trans_lt hr) hrξ hp).le
    calc
      _ ≤ s * ‖p - c‖ :=
        (((A : Coordinates →L[ℝ] Coordinates) - ContinuousLinearMap.id ℝ Coordinates).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      _ ≤ 2 * s * (D * ξ) := mul_le_mul (by linarith) hP (norm_nonneg _) (by positivity)
      _ ≤ l := hWidth
  refine ⟨?_, hF.image_subset⟩
  let G : Coordinates → Coordinates := fun p => A.symm (p - b)
  have hGc : G (A c + b) = c := by simp [G]
  have hG : MapsTo G (euclideanRectangle (A c + b) (ξ - l) (r - l))
      (euclideanRectangle c ξ r) := by
    have h := mapsTo_euclideanRectangle_of_sub_error (φ := G) (b := A c + b) (c := c)
      (ξ := ξ - l) (r := r - l) (l := l)
    rw [sub_add_cancel, sub_add_cancel] at h
    apply h
    intro p hp
    have hLin : G p - c = A.symm (p - (A c + b)) := by
      conv_lhs => rw [← hGc]
      simp only [G, ← map_sub, add_sub_cancel_right]
      congr 1
      abel
    have hEq : (G p - c) - (p - (A c + b)) =
        ((A.symm : Coordinates →L[ℝ] Coordinates) - ContinuousLinearMap.id ℝ Coordinates)
          (p - (A c + b)) := by
      rw [hLin]
      rfl
    rw [hEq]
    have hP := (norm_sub_lt_of_mem_euclideanRectangle (sub_pos.mpr hr)
      (sub_le_sub_right hrξ l) hp).le
    have hP' : ‖p - (A c + b)‖ ≤ D * ξ :=
      hP.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hl) hD)
    exact (((A.symm : Coordinates →L[ℝ] Coordinates) - ContinuousLinearMap.id ℝ Coordinates).le_opNorm _).trans <|
      (mul_le_mul (norm_symm_sub_id_le_of_norm_sub_id_le A hs hA) hP'
        (norm_nonneg _) (by positivity)).trans hWidth
  intro p hp
  exact ⟨G p, hG hp, by simp [G]⟩

end AffineRectangles

section RecenteredCells

open Metric

variable {du ds : ℕ}

local notation "Coordinates" => EuclideanSpace ℝ (Fin du) × EuclideanSpace ℝ (Fin ds)

private theorem euclideanRectangle_mono (c : Coordinates) {u v u' v' : ℝ}
    (hu : u ≤ u') (hv : v ≤ v') :
    euclideanRectangle c u v ⊆ euclideanRectangle c u' v' :=
  fun _ hp => ⟨fun i => (hp.1 i).trans_le hu, fun i => (hp.2 i).trans_le hv⟩

private theorem notMem_thickening_frontier_of_mem_shrunk {p c : Coordinates} {u v l : ℝ}
    (hp : p ∈ euclideanRectangle c (u - l) (v - l)) :
    p ∉ thickening l (frontier (euclideanRectangle c u v)) := by
  intro h
  obtain ⟨q, hq, hpq⟩ := mem_thickening_iff.mp h
  rw [dist_comm, Prod.dist_eq, max_lt_iff] at hpq
  have hqR : q ∈ euclideanRectangle c u v := by
    have h₁ := mem_euclideanCube_expanded_of_dist_lt hpq.1 (subset_closure hp.1)
    have h₂ := mem_euclideanCube_expanded_of_dist_lt hpq.2 (subset_closure hp.2)
    exact ⟨by simpa only [sub_add_cancel] using h₁, by simpa only [sub_add_cancel] using h₂⟩
  exact hq.2 ((isOpen_euclideanRectangle _ _ _).interior_eq.symm ▸ hqR)

/-- A fine grid cell with enlarged widths can be recentered and shrunk to
the desired widths. Its interior core is kept, and the new two-sided
boundary lies in the image of the old grid's wider boundary band. -/
theorem recenter_fine_grid_cell (A : Coordinates ≃L[ℝ] Coordinates) (b c : Coordinates)
    {u v l s : ℝ} (hl : 0 < l) (hlv : 20 * l < v) (hvu : v ≤ u) (hs : s ≤ 1 / 2)
    (hA : ‖(A : Coordinates →L[ℝ] Coordinates) - ContinuousLinearMap.id ℝ Coordinates‖ ≤ s)
    (hWidth : 2 * s * (Real.sqrt ((max du ds : ℕ) + 1) * (u + 10 * l)) ≤ l) :
    let f := fun p : Coordinates => A p + b
    let Q := euclideanRectangle c (u + 10 * l) (v + 10 * l)
    let L := thickening (30 * l) (frontier Q)
    let R := euclideanRectangle (f c) u v
    f '' (Q \ L) ⊆ R ∧ R ⊆ f '' Q ∧ thickening l (frontier R) ⊆ f '' (Q ∩ L) := by
  let f := fun p : Coordinates => A p + b
  let c' := f c
  let Q := euclideanRectangle c (u + 10 * l) (v + 10 * l)
  let L := thickening (30 * l) (frontier Q)
  let R := euclideanRectangle c' u v
  change f '' (Q \ L) ⊆ R ∧ R ⊆ f '' Q ∧
    thickening l (frontier R) ⊆ f '' (Q ∩ L)
  have hLarge : euclideanRectangle c' (u + l) (v + l) ⊆ f '' Q :=
    (euclideanRectangle_mono c' (show u + l ≤ u + 10 * l - l by linarith)
      (show v + l ≤ v + 10 * l - l by linarith)).trans
      (affine_image_rectangle_between A b c hl.le (show l < v + 10 * l by linarith)
        (add_le_add hvu le_rfl) hs hA hWidth).1
  have hSmaller : f '' (Q \ L) ⊆ euclideanRectangle c' (u - l) (v - l) := by
    have hCore : Q \ L ⊆ euclideanRectangle c (u - 5 * l) (v - 5 * l) := by
      have h := euclideanRectangle_sdiff_thickening_subset_shrunk c
        (ξ := u + 10 * l) (r := v + 10 * l) (show 0 ≤ 15 * l by positivity)
        (show 15 * l < 30 * l by linarith)
      simpa only [Q, L, show u + 10 * l - 15 * l = u - 5 * l by ring,
        show v + 10 * l - 15 * l = v - 5 * l by ring] using h
    have hSmallWidth :
        2 * s * (Real.sqrt ((max du ds : ℕ) + 1) * (u - 5 * l)) ≤ l := by
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith : u - 5 * l ≤ u + 10 * l) (Real.sqrt_nonneg _))
        ?_) hWidth
      exact mul_nonneg (by norm_num) ((norm_nonneg _).trans hA)
    refine (image_mono hCore).trans ((affine_image_rectangle_between A b c hl.le
      (show l < v - 5 * l by linarith) (sub_le_sub_right hvu _) hs hA hSmallWidth).2.trans ?_)
    exact euclideanRectangle_mono c' (by linarith) (by linarith)
  refine ⟨hSmaller.trans (euclideanRectangle_mono c' (by linarith) (by linarith)),
    (euclideanRectangle_mono c' (by linarith) (by linarith)).trans hLarge, ?_⟩
  intro p hp
  have hp' := hLarge (thickening_frontier_euclideanRectangle_subset_expanded c' u v l hp)
  obtain ⟨q, hq, rfl⟩ := hp'
  refine ⟨q, ⟨hq, ?_⟩, rfl⟩
  by_contra h
  have hpS := hSmaller (mem_image_of_mem f ⟨hq, h⟩)
  exact notMem_thickening_frontier_of_mem_shrunk hpS hp

end RecenteredCells

end RenormalisationCLT.Pesin.Maldonado
