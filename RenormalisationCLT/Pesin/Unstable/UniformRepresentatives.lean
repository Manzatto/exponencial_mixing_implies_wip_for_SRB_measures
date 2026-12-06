import RenormalisationCLT.Pesin.Unstable.ChartsTransition

/-! Uniform differentiability and Hölder estimates for chart representatives near compact sets. -/

open Set Filter Topology Metric Manifold
open scoped ContDiff

noncomputable section

namespace RenormalisationCLT.PesinUnstable.Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A chart representative of a `C^{1+β}` map has a uniform Hölder bound for
its derivative on a fixed closed neighbourhood of a compact part of its domain. -/
theorem exists_uniform_fderiv_chartRep_of_isCompact {T : M → M} {β : ℝ}
    (hT : Pesin.IsC1PlusHolder I I β T) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (c c' : M) {K : Set E} (hK : IsCompact K) (hsub : K ⊆ chartDom I T c c') :
    ∃ r > 0, ∃ A ≥ (0 : ℝ),
      cthickening r K ⊆ chartDom I T c c' ∧
      (∀ x ∈ cthickening r K, ContDiffAt ℝ 1 (chartRep I T c c') x) ∧
      HolderOn (fderiv ℝ (chartRep I T c c')) (cthickening r K) A β := by
  have hopen := isOpen_chartDom (I := I) hT.contMDiff.continuous c c'
  obtain ⟨r₁, hr₁, hs₁⟩ := hK.exists_cthickening_subset_open hopen hsub
  obtain ⟨r₂, hr₂, hs₂⟩ := hK.exists_isCompact_cthickening
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hsmall : cthickening r K ⊆ chartDom I T c c' :=
    (cthickening_mono (min_le_left _ _) K).trans hs₁
  have hcompact : IsCompact (cthickening r K) :=
    hs₂.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) K)
  have hD := contDiffOn_chartRep hT.contMDiff c c'
  have hD₁ : ∀ x ∈ cthickening r K, ContDiffAt ℝ 1 (chartRep I T c c') x :=
    fun x hx => hD.contDiffAt (hopen.mem_nhds (hsmall hx))
  have hCont := ((hD.continuousOn_fderiv_of_isOpen hopen le_rfl).mono hsmall).norm
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image hCont
  have hloc (x : E) (hx : x ∈ cthickening r K) :
      LocHolderAt (fderiv ℝ (chartRep I T c c')) β x :=
    locHolderAt_fderiv_chartRep hT hβ hβ1 (hsmall hx)
  obtain ⟨A, hA, hh⟩ := exists_holderOn_of_isCompact hβ hcompact hloc
    (fun x hx => hB (mem_image_of_mem _ hx))
  exact ⟨r, hr, A, hA, hsmall, hD₁, hh⟩

end RenormalisationCLT.PesinUnstable.Charts
