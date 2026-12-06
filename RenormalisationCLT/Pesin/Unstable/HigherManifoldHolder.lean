import RenormalisationCLT.Pesin.Defs.HigherRegularity
import RenormalisationCLT.Pesin.Regularity.HigherHolder

/-! Local composition and restriction of higher Hölder differentiability in charts. -/

open Set Filter Topology Manifold
open scoped ContDiff

namespace RenormalisationCLT.Pesin

open PesinUnstable.Charts

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
  [I.Boundaryless]
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace H M] [ChartedSpace H' N] [ChartedSpace H'' P]
  {k : ℕ} {α : ℝ} {f : M → N} {x : M}

/-- A manifold map is `C^{k,α}` at a point if it is `C^k` there and its
canonical local representative has an `α`-Hölder `k`-th derivative. -/
structure ContMDiffLocHolderAt (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
    (k : ℕ) (α : ℝ) (f : M → N) (x : M) : Prop where
  contMDiff : ContMDiffAt I J k f x
  chart : ContDiffLocHolderAt k α (writtenInExtChartAt I J x f) (extChartAt I x x)

private theorem contDiffAt_writtenInExtChartAt (hf : ContMDiffAt I J k f x) :
    ContDiffAt ℝ k (writtenInExtChartAt I J x f) (extChartAt I x x) := by
  simpa only [writtenInExtChartAt, I.range_eq_univ, contDiffWithinAt_univ] using
    (contMDiffAt_iff.mp hf).2

theorem ContMDiffLocHolderAt.from_contMDiffAt_succ (hα : α ≤ 1)
    (hf : ContMDiffAt I J (k + 1 : ℕ) f x) : ContMDiffLocHolderAt I J k α f x :=
  ⟨hf.of_le (by exact_mod_cast Nat.le_succ k),
    ContDiffLocHolderAt.from_contDiffAt_succ hα (contDiffAt_writtenInExtChartAt hf)⟩

theorem isContMDiffHolder_iff_contMDiffLocHolderAt (hα : 0 < α) :
    IsContMDiffHolder I J k α f ↔ ∀ x, ContMDiffLocHolderAt I J k α f x := by
  constructor
  · intro hf x
    have hd := hf.1.contMDiffAt (x := x)
    obtain ⟨C, U, hU, h⟩ := hf.2 hα x
    refine ⟨hd, contDiffAt_writtenInExtChartAt hd, max C 0, le_max_right _ _, U, ?_, ?_⟩
    · simpa only [I.range_eq_univ, nhdsWithin_univ] using hU
    · intro p hp q hq
      have hpq := h p hp q hq
      rw [I.range_eq_univ, iteratedFDerivWithin_univ] at hpq
      exact hpq.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  · intro hf
    refine ⟨fun x => (hf x).contMDiff, fun _ x => ?_⟩
    obtain ⟨C, _, U, hU, h⟩ := (hf x).chart.holder
    exact ⟨C, U, by simpa only [I.range_eq_univ, nhdsWithin_univ] using hU,
      by simpa only [HolderOn, I.range_eq_univ, iteratedFDerivWithin_univ] using h⟩

theorem ContMDiffLocHolderAt.congr_of_eventuallyEq {g : M → N} (hf : ContMDiffLocHolderAt I J k α f x)
    (hfg : g =ᶠ[𝓝 x] f) : ContMDiffLocHolderAt I J k α g x := by
  refine ⟨hf.contMDiff.congr_of_eventuallyEq hfg, hf.chart.congr_of_eventuallyEq ?_⟩
  have hx := hfg.eq_of_nhds
  have hChart : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    simpa only [extChartAt_to_inv] using (continuousAt_extChartAt_symm (I := I) x).tendsto
  have he := hfg.comp_tendsto hChart
  simpa only [writtenInExtChartAt, hx] using he.fun_comp (extChartAt J (f x))

variable [J.Boundaryless]

theorem ContMDiffLocHolderAt.comp {g : N → P} (hk : 1 ≤ k) (hα : α ∈ Icc (0 : ℝ) 1)
    (hg : ContMDiffLocHolderAt J K k α g (f x)) (hf : ContMDiffLocHolderAt I J k α f x) :
    ContMDiffLocHolderAt I K k α (g ∘ f) x := by
  refine ⟨hg.contMDiff.comp x hf.contMDiff, ?_⟩
  have ha : writtenInExtChartAt I J x f (extChartAt I x x) = extChartAt J (f x) (f x) := by
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_to_inv]
  have hg' := hg.chart
  rw [← ha] at hg'
  apply (hg'.comp hα hf.chart (Or.inr (hf.chart.contDiffAt.of_le (by exact_mod_cast hk)))).congr_of_eventuallyEq
  have h := writtenInExtChartAt_comp (I := I) (I' := J) (I'' := K) (g := g)
    hf.contMDiff.continuousAt.continuousWithinAt (s := univ)
  simpa only [I.range_eq_univ, preimage_univ, inter_self, nhdsWithin_univ] using h

theorem IsContMDiffHolder.iterate {f : M → M} (hk : 1 ≤ k) (hα : α ∈ Ioc (0 : ℝ) 1)
    (hf : IsContMDiffHolder I I k α f) (n : ℕ) : IsContMDiffHolder I I k α f^[n] := by
  rw [isContMDiffHolder_iff_contMDiffLocHolderAt hα.1] at hf ⊢
  induction n with
  | zero => exact fun _ => ContMDiffLocHolderAt.from_contMDiffAt_succ hα.2 contMDiffAt_id
  | succ n ih =>
    rw [Function.iterate_succ']
    exact fun x => (hf _).comp hk ⟨hα.1.le, hα.2⟩ (ih x)

end RenormalisationCLT.Pesin
