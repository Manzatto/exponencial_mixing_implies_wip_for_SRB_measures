import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSAffineGraphs
import RenormalisationCLT.Pesin.Maldonado.Proofs.FakeCSLeafTransport

/-! Read a center-stable model graph in the chart defining its box. -/

open Set MeasureTheory
open scoped NNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {T : M ≃ₜ M} {μ : Measure M}
  {lam δ : ℝ} {du ds : ℕ} (C : LyapunovCharts T μ lam δ du ds)

/-- A linear chart transition within operator norm one of the identity can
be used to identify an affine graph preimage uniquely. -/
theorem affine_transition_injective {A : Coord du ds →L[ℝ] Coord du ds}
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ < 1) (b : Coord du ds) :
    Function.Injective (fun p => A p + b) := by
  intro p q hpq
  by_contra hne
  have hEq : A p = A q := add_right_cancel hpq
  have hZero : A (p - q) = 0 := by rw [map_sub, hEq, sub_self]
  have hNorm : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h := (A - ContinuousLinearMap.id ℝ (Coord du ds)).le_opNorm (p - q)
  simp only [sub_apply, ContinuousLinearMap.id_apply, hZero, zero_sub, norm_neg] at h
  exact (not_lt_of_ge h) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hA hNorm)

/-- A point in the affine image of the model graph is read back into that
graph using the actual source chart. -/
theorem read_mem_set_of_affine_transition
    {e f : OpenPartialHomeomorph (Coord du ds) M}
    (A : Coord du ds →L[ℝ] Coord du ds) (b : Coord du ds)
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ < 1)
    (hAff : ∀ u ∈ f.source, e.symm (f u) = A u + b)
    {q : Coord du ds} (hq : q ∈ e.source) (hTarget : e q ∈ f.target)
    {S : Set (Coord du ds)} (hImage : q ∈ (fun p => A p + b) '' S) : f.symm (e q) ∈ S := by
  obtain ⟨p, hp, hEq⟩ := hImage
  have hRead := hAff _ (f.map_target hTarget)
  rw [f.right_inv hTarget, e.left_inv hq] at hRead
  have h := affine_transition_injective hA b (hRead.symm.trans hEq.symm)
  exact h.symm ▸ hp

/-- Keep the entire model graph and its terminal label while reading the
actual leaf in the chart defining the source box. -/
theorem fakeCSLeaf_graph_of_affine_models
    {B Bb : BoxFamily M du ds} {τ e D γ l r ξ lb rb ξb : ℝ}
    (hB : IsGoodBoxFamily C τ e D γ l r ξ B) (hBb : IsGoodBoxFamily C τ e D γ lb rb ξb Bb)
    {j : Fin B.N} {i : Fin Bb.N} {n : ℕ} {Ij : Finset (Fin Bb.N)} {x w : M}
    (hx : x ∈ B.pullbackSet C Bb ξ r ξb rb n j Ij)
    (hxi : (⇑T)^[n] x ∈ Bb.box C ξb rb i)
    (hSrc : ∀ y ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
      y ∈ (C.chart w).target)
    (hEnd : ∀ y ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
      C.fwd w n ((C.chart w).symm y) ∈ (C.chart ((⇑T)^[n] w)).source ∧
      C.chart ((⇑T)^[n] w) (C.fwd w n ((C.chart w).symm y)) = (⇑T)^[n] y)
    (A Ab : Coord du ds →L[ℝ] Coord du ds) (b bb : Coord du ds)
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ δ)
    (hAb : ‖Ab - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ δ / 2)
    (hAT : ∀ p ∈ (C.chart w).source, (C.chart (B.z j)).symm (C.chart w p) = A p + b)
    (hAbT : ∀ p ∈ (C.chart ((⇑T)^[n] w)).source,
      (C.chart (Bb.z i)).symm (C.chart ((⇑T)^[n] w) p) = Ab p + bb)
    {α H : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hH : 0 ≤ H) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1 / 2) (hHδ : H * δ ≤ 1)
    (hGraph : ∀ F : CSGraphFoliation du ds,
      (∀ y t, ‖fderiv ℝ (F.Φ y) t‖ ≤ δ) →
      (∀ y t t', fderiv ℝ (F.Φ y) t = fderiv ℝ (F.Φ y) t') →
      ∃ φ : Eu ds → Eu du, IsC1Hol α (H * δ) φ ∧
        C.fakeLeaf w n F ((C.chart w).symm x) = {p | p.1 = φ p.2}) :
    ∃ (ψ : Eu ds → Eu du) (F : CSGraphFoliation du ds), IsC1Hol α (12 * (H + 1) * δ) ψ ∧
      (∀ y t, ‖fderiv ℝ (F.Φ y) t‖ ≤ δ) ∧
      (∀ p ∈ C.fakeLeaf w n F ((C.chart w).symm x),
        (Ab (C.fwd w n p) + bb).1 = ((C.chart (Bb.z i)).symm ((⇑T)^[n] x)).1) ∧
      (fun p => A p + b) '' C.fakeLeaf w n F ((C.chart w).symm x) = {q | q.1 = ψ q.2} ∧
      (C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x ⊆
        vGraph (B.c j) r ψ := by
  have he : (δ.toNNReal : ℝ) = δ := Real.coe_toNNReal _ hδ₀
  have heb : ((δ / 2).toNNReal : ℝ) = δ / 2 := Real.coe_toNNReal _ (by positivity)
  obtain ⟨F, hF, hSlope, hConst⟩ :=
    exists_csGraphFoliation_of_affine_transition Ab bb (e := (δ / 2).toNNReal)
      (by rwa [heb]) (by rw [heb]; linarith)
  have hSlope' (y : Coord du ds) (t : Eu ds) : ‖fderiv ℝ (F.Φ y) t‖ ≤ δ := by
    have h := hSlope y t
    rw [heb] at h
    linarith
  obtain ⟨φ, hφ, hφEq⟩ := hGraph F hSlope' hConst
  let g (p : Coord du ds) := (Ab p + bb).1
  let S := B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x
  have hCoord (y : M) (hy : y ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x) :
      g (C.fwd w n ((C.chart w).symm y)) = ((C.chart (Bb.z i)).symm ((⇑T)^[n] y)).1 := by
    have h := hAbT _ (hEnd y hy).1
    rw [(hEnd y hy).2] at h
    exact (congrArg (fun z : Coord du ds => z.1) h).symm
  have hGraph' : (C.chart w).symm '' S ⊆ {p | p.1 = φ p.2} := by
    rw [← hφEq]
    exact fakeCSLeaf_image_subset_model C hxi hBb.disjoint g F hF hCoord hx
  have hS : S ⊆ (C.chart w).target := fun y hy => hSrc y hy.1
  have hSBox : S ⊆ B.box C ξ r j := fun _ hy =>
    (connectedComponentIn_subset (B.pullbackSet C Bb ξ r ξb rb n j Ij) x hy.1).1
  obtain ⟨ψ, hψ, hModelEq, hψEq⟩ :=
    image_symm_subset_vGraph_of_affine_transition C hB j hS hSBox hα hα₁
      (mul_nonneg hH hδ₀) hHδ hφ hGraph' A b (e := δ.toNNReal)
      (by rwa [he]) (by rwa [he]) hAT
  rw [he, show 12 * (H * δ + δ) = 12 * (H + 1) * δ by ring] at hψ
  rw [← hφEq] at hModelEq
  refine ⟨ψ, F, hψ, hSlope', ?_, hModelEq, hψEq⟩
  intro p hp
  change C.fwd w n p ∈ F.leaf (C.fwd w n ((C.chart w).symm x)) at hp
  rw [hF] at hp
  change g (C.fwd w n p) = g (C.fwd w n ((C.chart w).symm x)) at hp
  exact hp.trans (hCoord x (mem_connectedComponentIn hx))

/-- If a component is realized by the chart model, small affine transitions at
its ends give the actual leaf a Hölder graph in the chart defining the source box. -/
theorem fakeCSLeaf_image_subset_vGraph_of_affine_models
    {B Bb : BoxFamily M du ds} {τ e D γ l r ξ lb rb ξb : ℝ}
    (hB : IsGoodBoxFamily C τ e D γ l r ξ B) (hBb : IsGoodBoxFamily C τ e D γ lb rb ξb Bb)
    {j : Fin B.N} {i : Fin Bb.N} {n : ℕ} {Ij : Finset (Fin Bb.N)} {x w : M}
    (hx : x ∈ B.pullbackSet C Bb ξ r ξb rb n j Ij)
    (hxi : (⇑T)^[n] x ∈ Bb.box C ξb rb i)
    (hSrc : ∀ y ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
      y ∈ (C.chart w).target)
    (hEnd : ∀ y ∈ connectedComponentIn (B.pullbackSet C Bb ξ r ξb rb n j Ij) x,
      C.fwd w n ((C.chart w).symm y) ∈ (C.chart ((⇑T)^[n] w)).source ∧
      C.chart ((⇑T)^[n] w) (C.fwd w n ((C.chart w).symm y)) = (⇑T)^[n] y)
    (A Ab : Coord du ds →L[ℝ] Coord du ds) (b bb : Coord du ds)
    (hA : ‖A - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ δ)
    (hAb : ‖Ab - ContinuousLinearMap.id ℝ (Coord du ds)‖ ≤ δ / 2)
    (hAT : ∀ p ∈ (C.chart w).source, (C.chart (B.z j)).symm (C.chart w p) = A p + b)
    (hAbT : ∀ p ∈ (C.chart ((⇑T)^[n] w)).source,
      (C.chart (Bb.z i)).symm (C.chart ((⇑T)^[n] w) p) = Ab p + bb)
    {α H : ℝ} (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hH : 0 ≤ H) (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ ≤ 1 / 2) (hHδ : H * δ ≤ 1)
    (hGraph : ∀ F : CSGraphFoliation du ds,
      (∀ y t, ‖fderiv ℝ (F.Φ y) t‖ ≤ δ) →
      (∀ y t t', fderiv ℝ (F.Φ y) t = fderiv ℝ (F.Φ y) t') →
      ∃ φ : Eu ds → Eu du, IsC1Hol α (H * δ) φ ∧
        C.fakeLeaf w n F ((C.chart w).symm x) = {p | p.1 = φ p.2}) :
    ∃ ψ : Eu ds → Eu du, IsC1Hol α (12 * (H + 1) * δ) ψ ∧
      (C.chart (B.z j)).symm '' B.fakeCSLeaf C Bb ξ r ξb rb n j Ij x ⊆
        vGraph (B.c j) r ψ := by
  obtain ⟨ψ, _, hψ, _, _, _, hSub⟩ := fakeCSLeaf_graph_of_affine_models C hB hBb hx hxi hSrc hEnd
    A Ab b bb hA hAb hAT hAbT hα hα₁ hH hδ₀ hδ₁ hHδ hGraph
  exact ⟨ψ, hψ, hSub⟩

end RenormalisationCLT.Pesin.Maldonado
