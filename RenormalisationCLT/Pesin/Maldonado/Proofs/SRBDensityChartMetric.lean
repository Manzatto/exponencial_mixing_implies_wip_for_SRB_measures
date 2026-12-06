import RenormalisationCLT.Pesin.Maldonado.Proofs.SRBDensityRiemannianArea
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-! Quantitative variation of the Riemannian metric in a smooth chart. -/

open Bundle Manifold Set
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The entries of the pulled-back Riemannian metric are Lipschitz on
any compact subset of the open domain of a twice differentiable chart. -/
theorem exists_lipschitzOn_gram_plaqueTangentMap
    {f : P → M} {U K : Set P} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, P) I 2 f U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L : ℝ≥0, ∀ i j : Fin (Module.finrank ℝ P),
      LipschitzOnWith L (fun x =>
        inner ℝ (plaqueTangentMap I f x (stdOrthonormalBasis ℝ P i))
          (plaqueTangentMap I f x (stdOrthonormalBasis ℝ P j))) K := by
  let b := stdOrthonormalBasis ℝ P
  let v (i : Fin (Module.finrank ℝ P)) (p : P) := plaqueTangentMap I f p (b i)
  have hv (i : Fin (Module.finrank ℝ P)) (p : P) (hp : p ∈ U) :
      ContMDiffAt 𝓘(ℝ, P) I.tangent 1 (fun x => (v i x : TangentBundle I M)) p := by
    let L := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, P)
    let S (x : P) := L.symm (x, b i)
    have hPair : @ContMDiff ℝ _ P _ _ P _ 𝓘(ℝ, P) P _ (chartedSpaceSelf P)
        (P × P) _ _ (ModelProd P P) _ (𝓘(ℝ, P)).tangent (ModelProd P P) _
        (chartedSpaceSelf (ModelProd P P)) 1 (fun x : P => (x, b i)) := by
      have hProd : ContMDiff 𝓘(ℝ, P) (𝓘(ℝ, P)).tangent 1 (fun x : P => (x, b i)) :=
        contMDiff_id.prodMk contMDiff_const
      rw [chartedSpaceSelf_prod] at hProd
      exact hProd
    have hS : ContMDiff 𝓘(ℝ, P) (𝓘(ℝ, P)).tangent 1 S :=
      contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hPair
    have hTf := (hf.contMDiffAt (hU.mem_nhds hp)).contMDiffAt_tangentMap
      (X := S p) (show (1 : ℕ∞ω) + 1 ≤ 2 by decide)
    exact hTf.comp p hS.contMDiffAt
  let g (ij : Fin (Module.finrank ℝ P) × Fin (Module.finrank ℝ P)) (p : P) :=
    inner ℝ (v ij.1 p) (v ij.2 p)
  have hLocal (ij : Fin (Module.finrank ℝ P) × Fin (Module.finrank ℝ P)) :
      LocallyLipschitzOn K (g ij) := by
    intro x hx
    have hInner := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun x : M ↦ TangentSpace I x) (b := f) (v := v ij.1) (w := v ij.2)
      (hv ij.1 x (hKU hx)) (hv ij.2 x (hKU hx))
    have hSmooth : ContDiffAt ℝ 1 (g ij) x := hInner.contDiffAt
    obtain ⟨L, t, ht, hLip⟩ := hSmooth.exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, hLip⟩
  choose L hL using fun ij => (hLocal ij).exists_lipschitzOnWith_of_compact hK
  refine ⟨∑ ij, L ij, fun i j => ?_⟩
  exact (hL (i, j)).weaken (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ _))

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
