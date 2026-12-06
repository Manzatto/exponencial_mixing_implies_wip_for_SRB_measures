import RenormalisationCLT.Pesin.Maldonado.Proofs.Lemma52Plaques
import RenormalisationCLT.Pesin.Unstable.AffineChartSmooth
import RenormalisationCLT.Pesin.Unstable.LeafPathLift
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-! A segment in a good-box graph gives an intrinsic path in the unstable leaf. -/

open Set Filter Topology Metric Manifold MeasureTheory Bundle
open scoped ContDiff Manifold

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

open PesinUnstable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [MeasurableSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ τ ε D γ l r ξ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds}

set_option maxHeartbeats 600000 in
/-- The segment joining the horizontal coordinates of two plaque points
lifts to a `C¹` path entirely inside the plaque. -/
theorem IsGoodBoxFamily.exists_contMDiffOn_plaque_path
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B)
    (hAffine : ∀ z ∈ C.reg, ∃ (c : M) (L : Coord du ds ≃L[ℝ] E), C.chart z = Charts.affineChart I c z L)
    {i : Fin B.N} {z : M} {g : Eu du → Eu ds} (hg : ContDiff ℝ 1 g)
    (hGraph : (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i z = hGraph (B.c i) ξ g)
    {x y : M} (hx : x ∈ B.plaqueOf C ξ r τ i z) (hy : y ∈ B.plaqueOf C ξ r τ i z) :
    ∃ p : ℝ → M, p 0 = x ∧ p 1 = y ∧ ContMDiffOn 𝓘(ℝ) I 1 p (Icc 0 1) ∧
      MapsTo p (Icc 0 1) (B.plaqueOf C ξ r τ i z) := by
  let e := C.chart (B.z i)
  let W := B.plaqueOf C ξ r τ i z
  have hTarget : W ⊆ e.target := by
    rintro w ⟨_, p, hp, rfl⟩
    exact e.map_source (C.ball_subset_source (B.z i) (hB.center_mem i).1 (hB.hat_subset i hp))
  have hxG : e.symm x ∈ Maldonado.hGraph (B.c i) ξ g := hGraph ▸ mem_image_of_mem e.symm hx
  have hyG : e.symm y ∈ Maldonado.hGraph (B.c i) ξ g := hGraph ▸ mem_image_of_mem e.symm hy
  let u : ℝ →ᵃ[ℝ] Eu du := AffineMap.lineMap (e.symm x).1 (e.symm y).1
  let v (t : ℝ) : Coord du ds := (u t, g (u t))
  have hV (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : v t ∈ Maldonado.hGraph (B.c i) ξ g := by
    exact ⟨(convex_euclideanCube _ _).segment_subset hxG.1 hyG.1 (lineMap_mem_segment ℝ _ _ ht), rfl⟩
  have hFromGraph (p : Coord du ds) (hp : p ∈ Maldonado.hGraph (B.c i) ξ g) : p ∈ e.source ∧ e p ∈ W := by
    rw [← hGraph] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    exact ⟨e.map_target (hTarget hw), by rwa [e.right_inv (hTarget hw)]⟩
  have hu : ContDiff ℝ 1 (⇑u) := AffineMap.contDiff_lineMap _ _
  have hv : ContDiff ℝ 1 v := hu.prodMk (hg.comp hu)
  obtain ⟨c, L, hEq⟩ := hAffine _ (hB.center_mem i).1
  refine ⟨e ∘ v, ?_, ?_, ?_, fun t ht => (hFromGraph _ (hV t ht)).2⟩
  · change e (v 0) = x
    have he : v 0 = e.symm x := by
      apply Prod.ext <;> simp [v, u, hxG.2]
    rw [he, e.right_inv (hTarget hx)]
  · change e (v 1) = y
    have he : v 1 = e.symm y := by
      apply Prod.ext <;> simp [v, u, hyG.2]
    rw [he, e.right_inv (hTarget hy)]
  · intro t ht
    have hSource : v t ∈ (Charts.affineChart I c (B.z i) L).source := by
      rw [← hEq]
      exact (hFromGraph _ (hV t ht)).1
    have hs := (Charts.contMDiffAt_affineChart hSource).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have hvM : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, Coord du ds) 1 v t := contMDiffAt_iff_contDiffAt.mpr hv.contDiffAt
    change ContMDiffWithinAt 𝓘(ℝ) I 1 (⇑(C.chart (B.z i)) ∘ v) (Icc 0 1) t
    rw [hEq]
    exact (hs.comp t hvM).contMDiffWithinAt

/-- A whole good-box plaque is path connected in the parametrization of
the immersed leaf at a Pesin anchor of the plaque. -/
theorem IsGoodBoxFamily.isPathConnected_preimage_plaque
    (hB : IsGoodBoxFamily C τ ε D γ l r ξ B) (hlam : 0 < lam)
    (hAffine : ∀ z ∈ C.reg, ∃ (c : M) (L : Coord du ds ≃L[ℝ] E), C.chart z = Charts.affineChart I c z L)
    {i : Fin B.N} {z y : M} {g : Eu du → Eu ds} (hg : ContDiff ℝ 1 g)
    (hGraph : (C.chart (B.z i)).symm '' B.plaqueOf C ξ r τ i z = hGraph (B.c i) ξ g)
    {β : ℝ} (L : ImmersedLeaf I M β) (hCenter : L.center = y) (hy : y ∈ B.plaqueOf C ξ r τ i z)
    (hLift : UniformUnstablePathLift I T y (lam / 4) L.param) {K : ℝ}
    (hDecay : ∀ p ∈ B.plaqueOf C ξ r τ i z, ∀ n : ℕ,
      dist ((⇑T.symm)^[n] y) ((⇑T.symm)^[n] p) ≤ K * Real.exp (-(lam / 2 * n))) :
    IsPathConnected (L.param ⁻¹' B.plaqueOf C ξ r τ i z) := by
  rw [isPathConnected_iff]
  refine ⟨⟨0, ?_⟩, fun a ha b hb => ?_⟩
  · simpa only [mem_preimage, show L.param 0 = y from hCenter] using hy
  obtain ⟨p, h₀, h₁, hp, hMaps⟩ := hB.exists_contMDiffOn_plaque_path hAffine hg hGraph ha hb
  have hRate : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      dist ((⇑T.symm)^[n] y) ((⇑T.symm)^[n] (p t)) ≤ Real.exp (-(lam / 4 * n)) := by
    filter_upwards [eventually_mul_exp_le (C := K) (half_pos hlam)] with n hn t ht
    exact (hDecay _ (hMaps ht) _).trans (by simpa only [neg_mul, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hn)
  obtain ⟨q, hq, hEq⟩ := hLift hp hRate
  have hqa : q 0 = a := L.injective ((hEq (show (0 : ℝ) ∈ Icc 0 1 by simp)).trans h₀)
  have hqb : q 1 = b := L.injective ((hEq (show (1 : ℝ) ∈ Icc 0 1 by simp)).trans h₁)
  refine JoinedIn.ofLine hq.continuousOn hqa hqb ?_
  rintro _ ⟨t, ht, rfl⟩
  change L.param (q t) ∈ B.plaqueOf C ξ r τ i z
  rw [show L.param (q t) = p t from hEq ht]
  exact hMaps ht

end RenormalisationCLT.Pesin.Maldonado
