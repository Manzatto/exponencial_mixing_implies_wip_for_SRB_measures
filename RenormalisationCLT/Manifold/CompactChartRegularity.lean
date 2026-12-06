import RenormalisationCLT.Manifold.CompactChartNorm
import RenormalisationCLT.Pesin.Defs.HigherRegularity
import RenormalisationCLT.Pesin.Unstable.ChartsHolder

/-! Identify the regularity classes measured by the finite chart norm. -/

open Asymptotics Filter Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace RenormalisationCLT.Manifold

open PesinUnstable.Charts

section Euclidean

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem locHolderAt_iff_pair_isBigO {g : E → F} {a : E} {θ : ℝ} :
    LocHolderAt g θ a ↔
      (fun p : E × E => g p.1 - g p.2) =O[𝓝 a ×ˢ 𝓝 a]
        (fun p : E × E => ‖p.1 - p.2‖ ^ θ) := by
  constructor
  · rintro ⟨C, _, U, hU, h⟩
    apply Asymptotics.IsBigO.of_bound C
    refine eventually_prod_iff.mpr ⟨(· ∈ U), hU, (· ∈ U), hU, fun {x} hx {y} hy => ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using h x hx y hy
  · intro h
    obtain ⟨C, hC, hBound⟩ := h.exists_pos
    obtain ⟨A, hA, B, hB, hPairs⟩ := eventually_prod_iff.mp hBound.bound
    refine ⟨C, hC.le, {x | A x ∧ B x}, inter_mem hA hB, fun x hx y hy => ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      hPairs hx.1 hy.2

private theorem locHolderAt_pair_norm_bdd {u : E → F} {a : E} {θ : ℝ} (hθ : 0 ≤ θ)
    (h : LocHolderAt u θ a) :
    (𝓝 a ×ˢ 𝓝 a).IsBoundedUnder (· ≤ ·) (fun p : E × E => ‖u p.1‖) ∧
    (𝓝 a ×ˢ 𝓝 a).IsBoundedUnder (· ≤ ·) (fun p : E × E => ‖u p.2‖) := by
  obtain ⟨B, _, U, hU, hb⟩ := h.exists_bound hθ
  have hBound : ∀ᶠ x in 𝓝 a, ‖u x‖ ≤ B := Filter.mem_of_superset hU hb
  exact ⟨isBoundedUnder_of_eventually_le (tendsto_fst.eventually hBound),
    isBoundedUnder_of_eventually_le (tendsto_snd.eventually hBound)⟩

private theorem locHolderAt_iteratedFDeriv_comp_smooth {f : E → F} {g : F → G} {a : E} {k : ℕ}
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ k g (f a))
    (hHolder : LocHolderAt (iteratedFDeriv ℝ k g) θ (f a)) :
    LocHolderAt (iteratedFDeriv ℝ k (g ∘ f)) θ a := by
  let L : Filter (E × E) := 𝓝 a ×ˢ 𝓝 a
  let b (p : E × E) := ‖p.1 - p.2‖ ^ θ
  have hf₁ : ContDiffAt ℝ 1 f a := hf.of_le (by simp)
  have hfₖ : ContDiffAt ℝ k f a := hf.of_le (by simp)
  obtain ⟨K, V, hV, hLip⟩ := hf₁.exists_lipschitzOnWith
  have hOuter (j : ℕ) (hj : j ≤ k) :
      LocHolderAt (iteratedFDeriv ℝ j g ∘ f) θ a := by
    apply LocHolderAt.comp_lipschitz hθ _ hf.continuousAt hV hLip
    rcases Nat.lt_or_eq_of_le hj with hj' | rfl
    · have hj₁ : 1 + j ≤ k := by omega
      exact LocHolderAt.of_contDiffAt (hg.iteratedFDeriv_right (m := 1) (by exact_mod_cast hj₁)) hθ₁
    · exact hHolder
  have hInner (j : ℕ) : LocHolderAt (iteratedFDeriv ℝ j f) θ a :=
    LocHolderAt.of_contDiffAt (hf.iteratedFDeriv_right (m := 1) (by simp)) hθ₁
  have hBig :
      (fun p : E × E =>
        (ftaylorSeries ℝ g (f p.1)).taylorComp (ftaylorSeries ℝ f p.1) k -
          (ftaylorSeries ℝ g (f p.2)).taylorComp (ftaylorSeries ℝ f p.2) k) =O[L] b :=
    FormalMultilinearSeries.taylorComp_sub_taylorComp_isBigO
      (fun j hj => (locHolderAt_pair_norm_bdd hθ (hOuter j hj)).1)
      (fun j hj => locHolderAt_iff_pair_isBigO.mp (hOuter j hj))
      (fun j _ => (locHolderAt_pair_norm_bdd hθ (hInner j)).1)
      (fun j _ => (locHolderAt_pair_norm_bdd hθ (hInner j)).2)
      (fun j _ => locHolderAt_iff_pair_isBigO.mp (hInner j))
  have hSmooth : ∀ᶠ x in 𝓝 a, ContDiffAt ℝ k f x ∧ ContDiffAt ℝ k g (f x) :=
    (hfₖ.eventually (by simp)).and (hf.continuousAt.eventually (hg.eventually (by simp)))
  apply locHolderAt_iff_pair_isBigO.mpr
  refine hBig.congr' ?_ EventuallyEq.rfl
  filter_upwards [tendsto_fst.eventually hSmooth, tendsto_snd.eventually hSmooth] with p hp hq
  rw [iteratedFDeriv_comp hp.2 hp.1 le_rfl, iteratedFDeriv_comp hq.2 hq.1 le_rfl]

end Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

private theorem contDiffOn_chart_pullback {u : M → ℝ} {k : ℕ}
    (hu : ContMDiff I 𝓘(ℝ) k u) (c : M) :
    ContDiffOn ℝ k (u ∘ (extChartAt I c).symm) (extChartAt I c).target :=
  (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn

private theorem locHolderAt_iteratedFDeriv_change_chart {u : M → ℝ} {k : ℕ} {θ : ℝ}
    (hu : ContMDiff I 𝓘(ℝ) k u) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (c d : M) {p : E} (hp : p ∈ (extChartAt I c).target)
    (hsrc : (extChartAt I c).symm p ∈ (extChartAt I d).source)
    (hHolder : LocHolderAt (iteratedFDeriv ℝ k (u ∘ (extChartAt I d).symm)) θ
      (extChartAt I d ((extChartAt I c).symm p))) :
    LocHolderAt (iteratedFDeriv ℝ k (u ∘ (extChartAt I c).symm)) θ p := by
  let e := extChartAt I c
  let e' := extChartAt I d
  let trans := e' ∘ e.symm
  have hInv : ContMDiffAt 𝓘(ℝ, E) I ∞ e.symm p :=
    (contMDiffOn_extChartAt_symm c).contMDiffAt ((isOpen_extChartAt_target c).mem_nhds hp)
  have hChart : ContMDiffAt I 𝓘(ℝ, E) ∞ e' (e.symm p) := by
    apply contMDiffOn_extChartAt.contMDiffAt
    rw [← extChartAt_source I d]
    exact (isOpen_extChartAt_source d).mem_nhds hsrc
  have hTrans : ContDiffAt ℝ ∞ trans p :=
    contMDiffAt_iff_contDiffAt.mp (hChart.comp p hInv)
  have hLocal : ContDiffAt ℝ k (u ∘ e'.symm) (trans p) :=
    (contDiffOn_chart_pullback hu d).contDiffAt
      ((isOpen_extChartAt_target d).mem_nhds (e'.map_source hsrc))
  have hEq : ((u ∘ e'.symm) ∘ trans) =ᶠ[𝓝 p] (u ∘ e.symm) := by
    have hWithin : ∀ᶠ y in 𝓝 p, e.symm y ∈ e'.source :=
      (continuousAt_extChartAt_symm'' hp).eventually ((isOpen_extChartAt_source d).mem_nhds hsrc)
    exact hWithin.mono fun y hy => congrArg u (e'.left_inv hy)
  exact (locHolderAt_iteratedFDeriv_comp_smooth hθ hθ₁ hTrans hLocal hHolder).congr
    (hEq.iteratedFDeriv (𝕜 := ℝ) k)

private theorem CompactChartCover.exists_sup_derivative_bound
    (C : CompactChartCover I M) {k : ℕ} {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) k u) :
    ∃ B ≥ (0 : ℝ), (∀ x, ‖u x‖ ≤ B) ∧
      ∀ i j, j ≤ k → ∀ p ∈ C.closedDomain i,
        ‖iteratedFDeriv ℝ j (u ∘ (C.chart i).symm) p‖ ≤ B := by
  classical
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.bddAbove_image (hu.continuous.norm.continuousOn)
  have hChart (i : Fin C.count) : ContDiffOn ℝ k (u ∘ (C.chart i).symm) (C.chart i).target :=
    contDiffOn_chart_pullback hu (C.center i)
  have hBound (i : Fin C.count) (j : Fin (k + 1)) :
      ∃ a : ℝ, ∀ p ∈ C.closedDomain i, ‖iteratedFDeriv ℝ (j : ℕ) (u ∘ (C.chart i).symm) p‖ ≤ a := by
    have hCont : ContinuousOn (iteratedFDeriv ℝ (j : ℕ) (u ∘ (C.chart i).symm))
        (C.closedDomain i) :=
      (ContinuousOn.continuousOn_iteratedFDeriv (hChart i) (isOpen_extChartAt_target (C.center i))
        (by exact_mod_cast Nat.le_of_lt_succ j.2)).mono (C.subset_target i)
    obtain ⟨A, hA⟩ := (isCompact_closedBall (C.chart i (C.center i)) (C.radius i)).bddAbove_image hCont.norm
    exact ⟨A, fun p hp => hA (mem_image_of_mem _ hp)⟩
  choose a ha using hBound
  obtain ⟨B₁, hB₁⟩ := Finite.bddAbove_range (fun p : Fin C.count × Fin (k + 1) => a p.1 p.2)
  let B := max 0 (max B₀ B₁)
  refine ⟨B, le_max_left _ _, fun x => ?_, fun i j hj p hp => ?_⟩
  · exact (hB₀ (mem_image_of_mem _ (mem_univ x))).trans ((le_max_left _ _).trans (le_max_right _ _))
  · let j' : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (ha i j' p hp).trans ((hB₁ (mem_range_self (i, j'))).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

/-- Every `C^k` observable admits a finite norm bound on any fixed compact
chart cover. -/
theorem CompactChartCover.exists_normLE_of_contMDiff
    (C : CompactChartCover I M) {k : ℕ} {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) k u) :
    ∃ B : ℝ, C.normLE k 0 u B := by
  obtain ⟨B, hB, hValue, hDeriv⟩ := C.exists_sup_derivative_bound hu
  exact ⟨B, hB, hu, hValue, hDeriv, fun h => (lt_irrefl _ h).elim⟩

/-- At integer order, a finite chart norm bound is equivalent to the
intrinsic regularity predicate. -/
theorem CompactChartCover.exists_normLE_zero_iff
    (C : CompactChartCover I M) {k : ℕ} {u : M → ℝ} :
    (∃ B : ℝ, C.normLE k 0 u B) ↔ Pesin.IsContMDiffHolder I 𝓘(ℝ) k 0 u := by
  rw [Pesin.isContMDiffHolder_zero_iff]
  exact ⟨fun ⟨_, h⟩ => h.2.1, C.exists_normLE_of_contMDiff⟩

/-- If the top derivative is locally Hölder in manifold charts, its Hölder
seminorm is finite on every ball of any fixed compact chart cover. -/
theorem CompactChartCover.exists_normLE_of_isContMDiffHolder
    (C : CompactChartCover I M) {k : ℕ} {θ : ℝ} (hθ₁ : θ ≤ 1) {u : M → ℝ}
    (hu : Pesin.IsContMDiffHolder I 𝓘(ℝ) k θ u) :
    ∃ B : ℝ, C.normLE k θ u B := by
  classical
  obtain ⟨B₀, hB₀, hValue, hDeriv⟩ := C.exists_sup_derivative_bound hu.1
  by_cases hθ : 0 < θ
  · have hLocal (i : Fin C.count) (p : E) (hp : p ∈ C.closedDomain i) :
        LocHolderAt (iteratedFDeriv ℝ k (u ∘ (C.chart i).symm)) θ p := by
      let x := (C.chart i).symm p
      obtain ⟨A, V, hV, hHolder⟩ := hu.2 hθ x
      have hV' : V ∈ 𝓝 (extChartAt I x x) := by simpa only [I.range_eq_univ, nhdsWithin_univ] using hV
      apply locHolderAt_iteratedFDeriv_change_chart hu.1 hθ.le hθ₁ (C.center i) x (C.subset_target i hp)
        (mem_extChartAt_source x)
      refine ⟨max 0 A, le_max_left _ _, V, hV', fun a ha b hb => ?_⟩
      have h := hHolder a ha b hb
      simp only [I.range_eq_univ, iteratedFDerivWithin_univ, writtenInExtChartAt, extChartAt_model_space_eq_id,
        PartialEquiv.refl_coe, Function.id_comp] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
    have hHolder (i : Fin C.count) : ∃ A : ℝ, 0 ≤ A ∧
        HolderOn (iteratedFDeriv ℝ k (u ∘ (C.chart i).symm)) (C.closedDomain i) A θ :=
      exists_holderOn_of_isCompact hθ (isCompact_closedBall _ _) (hLocal i) (hDeriv i k le_rfl)
    choose A hA hLoc using hHolder
    obtain ⟨B₁, hB₁⟩ := Finite.bddAbove_range A
    refine ⟨max B₀ B₁, hB₀.trans (le_max_left _ _), hu.1,
      fun x => (hValue x).trans (le_max_left _ _),
      fun i j hj p hp => (hDeriv i j hj p hp).trans (le_max_left _ _), fun _ i p hp q hq => ?_⟩
    rw [dist_eq_norm]
    exact (hLoc i p hp q hq).trans (mul_le_mul_of_nonneg_right
      ((hB₁ (mem_range_self i)).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _))
  · exact ⟨B₀, hB₀, hu.1, hValue, hDeriv, fun h => (hθ h).elim⟩

/-- A finite higher-order norm bound on one compact chart cover implies
the local Hölder regularity in the manifold definition. -/
theorem CompactChartCover.isContMDiffHolder_of_normLE
    (C : CompactChartCover I M) {k : ℕ} {θ B : ℝ} (hθ₁ : θ ≤ 1) {u : M → ℝ}
    (h : C.normLE k θ u B) : Pesin.IsContMDiffHolder I 𝓘(ℝ) k θ u := by
  refine ⟨h.2.1, fun hθ x => ?_⟩
  obtain ⟨i, hx, hBall⟩ := C.covers x
  have hOn : LocHolderAt (iteratedFDeriv ℝ k (u ∘ (C.chart i).symm)) θ (C.chart i x) := by
    refine ⟨B, h.1, ball (C.chart i (C.center i)) (C.radius i), isOpen_ball.mem_nhds hBall, fun a ha b hb => ?_⟩
    simpa only [dist_eq_norm] using h.2.2.2.2 hθ i a (ball_subset_closedBall ha) b (ball_subset_closedBall hb)
  let p := extChartAt I x x
  have hp : p ∈ (extChartAt I x).target := (extChartAt I x).map_source (mem_extChartAt_source x)
  have hInv : (extChartAt I x).symm p = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
  have hLocal : LocHolderAt (iteratedFDeriv ℝ k (u ∘ (extChartAt I x).symm)) θ p :=
    locHolderAt_iteratedFDeriv_change_chart h.2.1 hθ.le hθ₁ x (C.center i) hp
      (by rwa [hInv]) (by rwa [hInv])
  obtain ⟨A, _, V, hV, hHolder⟩ := hLocal
  refine ⟨A, V, by simpa only [I.range_eq_univ, nhdsWithin_univ] using hV, fun a ha b hb => ?_⟩
  simpa only [I.range_eq_univ, iteratedFDerivWithin_univ, writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.id_comp] using hHolder a ha b hb

/-- The finite norm measures the same class as the local manifold
regularity convention, on every compact chart cover. -/
theorem CompactChartCover.exists_normLE_iff_isContMDiffHolder
    (C : CompactChartCover I M) {k : ℕ} {θ : ℝ} (hθ₁ : θ ≤ 1) {u : M → ℝ} :
    (∃ B : ℝ, C.normLE k θ u B) ↔ Pesin.IsContMDiffHolder I 𝓘(ℝ) k θ u :=
  ⟨fun ⟨_, h⟩ => C.isContMDiffHolder_of_normLE hθ₁ h, C.exists_normLE_of_isContMDiffHolder hθ₁⟩

/-- A nonnegative real regularity order uses its integer floor and
fractional part in the finite chart norm. -/
theorem CompactChartCover.exists_normLE_iff_isContMDiffReal
    (C : CompactChartCover I M) {s : ℝ} (hs : 0 ≤ s) {u : M → ℝ} :
    (∃ B : ℝ, C.normLE ⌊s⌋₊ (s - ⌊s⌋₊) u B) ↔ Pesin.IsContMDiffReal I 𝓘(ℝ) s u := by
  rw [Pesin.IsContMDiffReal, and_iff_right hs]
  exact C.exists_normLE_iff_isContMDiffHolder (by linarith only [Nat.lt_floor_add_one s])

end RenormalisationCLT.Manifold
