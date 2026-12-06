import RenormalisationCLT.Pesin.Unstable.LocalHolderCalculus
import RenormalisationCLT.Pesin.Defs.Regularity

/-! Composition of maps whose derivatives are locally Hölder in charts. -/

open Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin

open PesinUnstable.Charts

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
  [I.Boundaryless]
  {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
  [ChartedSpace H M] [ChartedSpace H' N] [ChartedSpace H'' P]

theorem isC1PlusHolder_iff_locHolderAt {f : M → N} {β : ℝ} :
    IsC1PlusHolder I J β f ↔ ContMDiff I J 1 f ∧ ∀ x,
      LocHolderAt (fderiv ℝ (writtenInExtChartAt I J x f)) β (extChartAt I x x) := by
  simp only [IsC1PlusHolder, I.range_eq_univ, nhdsWithin_univ, fderivWithin_univ]
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  refine ⟨?_, fun ⟨C, _, U, hU, hH⟩ => ⟨C, U, hU, hH⟩⟩
  rintro ⟨C, U, hU, hH⟩
  refine ⟨max C 0, le_max_right _ _, U, hU, fun p hp q hq => (hH p hp q hq).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)

variable [J.Boundaryless]

/-- Boundaryless source charts allow the ordinary derivative in the
local representatives. -/
theorem IsC1PlusHolder.comp {f : M → N} {g : N → P} {β : ℝ} (hβ : 0 ≤ β)
    (hg : IsC1PlusHolder J K β g) (hf : IsC1PlusHolder I J β f) :
    IsC1PlusHolder I K β (g ∘ f) := by
  have hf' := (isC1PlusHolder_iff_locHolderAt (I := I) (J := J)).mp hf
  have hg' := (isC1PlusHolder_iff_locHolderAt (I := J) (J := K)).mp hg
  apply (isC1PlusHolder_iff_locHolderAt (I := I) (J := K)).mpr
  refine ⟨hg'.1.comp hf'.1, fun x => ?_⟩
  let F := writtenInExtChartAt I J x f
  let G := writtenInExtChartAt J K (f x) g
  let a := extChartAt I x x
  have ha : F a = extChartAt J (f x) (f x) := by
    simp [F, a, writtenInExtChartAt]
  have hF : ContDiffAt ℝ 1 F a := by
    have h := (contMDiffAt_iff.mp (hf'.1.contMDiffAt (x := x))).2
    simpa only [F, a, writtenInExtChartAt, I.range_eq_univ, contDiffWithinAt_univ] using h
  have hG : ContDiffAt ℝ 1 G (F a) := by
    rw [ha]
    have h := (contMDiffAt_iff.mp (hg'.1.contMDiffAt (x := f x))).2
    simpa only [G, writtenInExtChartAt, J.range_eq_univ, contDiffWithinAt_univ] using h
  have hG' : LocHolderAt (fderiv ℝ G) β (F a) := by
    rw [ha]
    exact hg'.2 (f x)
  refine (LocHolderAt.fderiv_comp hβ hG hF hG' (hf'.2 x)).congr ?_
  apply Filter.EventuallyEq.fderiv
  symm
  have h := writtenInExtChartAt_comp (I := I) (I' := J) (I'' := K) (g := g)
    (hf'.1.continuous.continuousAt (x := x)).continuousWithinAt (s := univ)
  simpa only [I.range_eq_univ, preimage_univ, inter_self, nhdsWithin_univ] using h

theorem IsC1PlusHolder.iterate {f : M → M} {β : ℝ} (hβ : 0 ≤ β)
    (hf : IsC1PlusHolder I I β f) (k : ℕ) : IsC1PlusHolder I I β f^[k] := by
  induction k with
  | zero =>
    rw [isC1PlusHolder_iff_locHolderAt]
    refine ⟨contMDiff_id, fun x => ?_⟩
    have he : writtenInExtChartAt I I x id =ᶠ[𝓝 (extChartAt I x x)] (id : E → E) := by
      filter_upwards [(isOpen_extChartAt_target x).mem_nhds
        ((extChartAt I x).map_source (mem_extChartAt_source x))] with y hy
      exact (extChartAt I x).right_inv hy
    refine (LocHolderAt.const (ContinuousLinearMap.id ℝ E) (extChartAt I x x)).congr ?_
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    exact (hasFDerivAt_id (𝕜 := ℝ) y).fderiv.symm.trans hy.symm
  | succ k ih =>
    rw [Function.iterate_succ']
    exact hf.comp hβ ih

end RenormalisationCLT.Pesin
