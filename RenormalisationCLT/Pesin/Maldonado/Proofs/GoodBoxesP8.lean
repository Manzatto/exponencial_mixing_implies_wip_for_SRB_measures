import RenormalisationCLT.Pesin.Maldonado.Proofs.GoodBoxesProductSRB
import RenormalisationCLT.Pesin.Maldonado.Proofs.HolonomyJacBoundOn

/-! The product estimate with separate internal and output accuracies. -/

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.BoxFamily

/-- The margin and slope estimate used to cross a good box also keeps the
graph strictly inside the stable cube over the closed horizontal base. -/
theorem mapsTo_closure_chartCube_of_small_slope {du ds : ℕ} {g : Eu du → Eu ds}
    {a₀ : Eu du} {c : Coord du ds} {ξ r l K : ℝ} (hξ : 0 < ξ) (hl : 0 < l) (hK : 0 ≤ K)
    (hCore : (a₀, g a₀) ∈ boxSet c ξ r \ boundaryLayer (boxSet c ξ r) l)
    (hg : ContDiff ℝ 1 g) (hD : ∀ a ∈ chartCube c.1 ξ, ‖fderiv ℝ g a‖ ≤ K)
    (hWidth : K * (2 * ξ) ≤ l / 2) :
    MapsTo g (closure (chartCube c.1 ξ)) (chartCube c.2 r) := by
  let U := chartCube c.1 ξ
  let ξ' := ξ / Real.sqrt (du + 1)
  let r' := r / Real.sqrt (ds + 1)
  have hBox : boxSet c ξ r = euclideanRectangle c ξ' r' := by
    simp only [boxSet, chartCube, euclideanRectangle, Fintype.card_fin, ξ', r']
  have hCore' : (a₀, g a₀) ∈ euclideanRectangle c ξ' r' \
      thickening l (frontier (euclideanRectangle c ξ' r')) := by
    rw [← hBox]
    refine ⟨hCore.1, fun h => hCore.2 ?_⟩
    obtain ⟨p, hp, hdist⟩ := mem_thickening_iff.mp h
    exact (infDist_le_dist_of_mem hp).trans_lt hdist
  have hInner := euclideanRectangle_sdiff_thickening_subset_shrunk c
    (half_pos hl).le (half_lt_self hl) hCore'
  have ha₀ : a₀ ∈ U := hCore.1.1
  have hConv : Convex ℝ U := convex_euclideanCube _ _
  have hOsc : U ⊆ g ⁻¹' closedBall (g a₀) (l / 2) := by
    intro a ha
    have hDist : ‖a - a₀‖ ≤ 2 * ξ := by
      have haB : dist a c.1 < ξ := mem_ball.mp (chartCube_subset_ball c.1 hξ ha)
      have ha₀B : dist a₀ c.1 < ξ := mem_ball.mp (chartCube_subset_ball c.1 hξ ha₀)
      rw [← dist_eq_norm]
      exact (dist_triangle_right a a₀ c.1).trans (by linarith only [haB, ha₀B])
    have h := hConv.norm_image_sub_le_of_norm_fderiv_le
      (fun a _ => hg.differentiable one_ne_zero a) hD ha₀ ha
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    exact h.trans ((mul_le_mul_of_nonneg_left hDist hK).trans hWidth)
  have hClosed := closure_minimal hOsc (isClosed_closedBall.preimage hg.continuous)
  intro a ha i
  have hNorm := mem_closedBall.mp (hClosed ha)
  rw [dist_eq_norm] at hNorm
  have hCoord := (PiLp.norm_apply_le (g a - g a₀) i).trans hNorm
  rw [Real.norm_eq_abs, PiLp.sub_apply] at hCoord
  have hStable := hInner.2 i
  change |g a₀ i - c.2 i| < r' - l / 2 at hStable
  simp only [Fintype.card_fin]
  change |g a i - c.2 i| < r'
  calc
    _ ≤ |g a i - g a₀ i| + |g a₀ i - c.2 i| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (g a i - g a₀ i) (g a₀ i - c.2 i)
    _ < r' := by linarith

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {T : M ≃ₜ M} {μ : Measure M} {lam δ : ℝ} {du ds : ℕ}
  {C : LyapunovCharts T μ lam δ du ds} {B : BoxFamily M du ds} {ξ r l τ : ℝ}

/-- The product estimate for a certified disintegration. The local holonomy
accuracy `η` gives an output comparison with tolerance `ε`. -/
def P8On (P : PlaqueDisintegration C B ξ r l τ) (γ A η ε : ℝ) (d : ℕ) : Prop :=
  ∀ i, ∀ 𝓛 : Set (Set M),
    (∀ L ∈ 𝓛, L ⊆ B.box C ξ r i ∧
      IsMostlyVertical γ 1 (B.c i) ξ r ((C.chart (B.z i)).symm '' L)) →
    𝓛.PairwiseDisjoint id →
    HolonomyJacBoundOn (B.inChart C i 𝓛) A η (B.c i) ξ r →
    ∀ S ⊆ B.box C ξ r i, MeasurableSet S → (∃ 𝓛' ⊆ 𝓛, S = ⋃₀ 𝓛') →
      ∀ᵐ w ∂P.quotient, P.boxIndex w = i →
        ApproxMul (1 + ε) (μ (S ∩ B.plaqueUnion C ξ r l τ i) / μ (B.plaqueUnion C ξ r l τ i))
            (P.kernel w S) ∧
        ApproxMul (1 + ε) (μH[(d : ℝ)] S / μH[(d : ℝ)] (B.box C ξ r i)) (P.kernel w S)

/-- Assemble the two product comparisons from the plaque geometry, SRB
conditional estimates, and the comparison between the two ambient volumes. -/
theorem p8On_of_plaque_comparisons (P : PlaqueDisintegration C B ξ r l τ)
    (hDisj : Pairwise (Function.onFun Disjoint (B.box C ξ r)))
    (hSrc : ∀ i, B.hat ξ r i ⊆ (C.chart (B.z i)).source)
    (hBox : ∀ i, MeasurableSet (B.box C ξ r i)) (hξ : 0 < ξ) (hr : 0 < r)
    {γ A η ε : ℝ} (hA : 0 ≤ A) (hη : 0 < η) (hBudget : (1 + η) ^ 5 ≤ 1 + ε)
    (g : Fin B.N → P.Ξ → Eu du → Eu ds) {k : ℝ≥0} (hk : k < 1)
    (hSmooth : ∀ i w, P.boxIndex w = i → ContDiff ℝ 1 (g i w))
    (hSlope : ∀ i w, P.boxIndex w = i → ∀ a ∈ chartCube (B.c i).1 ξ, ‖fderiv ℝ (g i w) a‖ ≤ min A k)
    (hMargin : ∀ i w, P.boxIndex w = i →
      MapsTo (g i w) (closure (chartCube (B.c i).1 ξ)) (chartCube (B.c i).2 r))
    (hDensity : ∀ i {S : Set M}, MeasurableSet S →
      ∀ᵐ w ∂P.quotient, P.boxIndex w = i → ApproxMul (1 + η) (P.kernel w S)
        (μH[(du : ℝ)] (S ∩ B.plaqueOf C ξ r τ i (P.ctr w)) / μH[(du : ℝ)] (B.plaqueOf C ξ r τ i (P.ctr w))))
    (hGeometry : ∀ i {S : Set M}, MeasurableSet S → S ⊆ B.box C ξ r i →
      ∀ᵐ w ∂P.quotient, P.boxIndex w = i → ApproxMul (1 + η)
        (μH[(du : ℝ)] (S ∩ B.plaqueOf C ξ r τ i (P.ctr w)) / μH[(du : ℝ)] (B.plaqueOf C ξ r τ i (P.ctr w)))
        (volume {a | a ∈ chartCube (B.c i).1 ξ ∧ (a, g i w a) ∈ (C.chart (B.z i)).symm '' S} /
          volume (chartCube (B.c i).1 ξ)))
    {d : ℕ} (hAmbient : ∀ i {S : Set M}, MeasurableSet S → S ⊆ B.box C ξ r i →
      ApproxMul (1 + η) (μH[(d : ℝ)] S / μH[(d : ℝ)] (B.box C ξ r i))
        (((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) ((C.chart (B.z i)).symm '' S) /
          ((volume : Measure (Eu du)).prod (volume : Measure (Eu ds))) (B.hat ξ r i))) :
    P8On P γ A η ε d := by
  classical
  intro i 𝓛 hLeaves hLeavesDisj hHol S hSBox hS ⟨𝓛', h𝓛', hSUnion⟩
  let U := chartCube (B.c i).1 ξ
  let V := chartCube (B.c i).2 r
  let Ls := B.inChart C i 𝓛
  have hCovers : S ⊆ ⋃₀ 𝓛 := hSUnion ▸ sUnion_mono h𝓛'
  have hSat (L : Set M) (hL : L ∈ 𝓛) (x : M) (hx : x ∈ L) (y : M) (hy : y ∈ L) (hxS : x ∈ S) : y ∈ S := by
    rw [hSUnion] at hxS ⊢
    obtain ⟨L', hL', hxL'⟩ := mem_sUnion.mp hxS
    have he : L' = L := by
      by_contra hne
      exact (Set.disjoint_left.mp (hLeavesDisj (h𝓛' hL') hL hne)) hxL' hx
    exact mem_sUnion.mpr ⟨L', hL', he.symm ▸ hy⟩
  have hVert (L : Set (Coord du ds)) (hL : L ∈ Ls) :
      ∃ v : Eu ds → Eu du, LipschitzWith 1 v ∧ MapsTo v V U ∧ L = vGraph (B.c i) r v := by
    obtain ⟨W, hW, rfl⟩ := hL
    obtain ⟨v, hv, hvIn, hEq⟩ := (hLeaves W hW).2
    have hLip : LipschitzWith 1 v := lipschitzWith_of_nnNorm_fderiv_le
      (hv.1.differentiable one_ne_zero) (fun b => by exact_mod_cast hv.2.1 b)
    exact ⟨v, hLip, hvIn, hEq⟩
  have hLip (w : P.Ξ) (hw : P.boxIndex w = i) : LipschitzOnWith k (g i w) (closure U) := by
    apply LipschitzOnWith.closure ((hSmooth i w hw).continuous.continuousOn)
    exact Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun a _ => (hSmooth i w hw).differentiable one_ne_zero a)
      (fun a ha => by exact_mod_cast (hSlope i w hw a ha).trans (min_le_right _ _))
      (convex_euclideanCube _ _)
  have hCross (w : P.Ξ) (hw : P.boxIndex w = i) (L : Set (Coord du ds)) (hL : L ∈ Ls) :
      ∃ a ∈ U, (a, g i w a) ∈ L := by
    obtain ⟨v, hv, hvIn, rfl⟩ := hVert L hL
    obtain ⟨p, hp, _⟩ := existsUnique_hGraph_inter_vGraph_of_mapsTo_closure
      hξ hk (hLip w hw) hv (hMargin i w hw) hvIn
    refine ⟨p.1, hp.1.1, ?_⟩
    have he : (p.1, g i w p.1) = p := Prod.ext rfl hp.1.2.symm
    rw [he]
    exact hp.2
  have hCrossFlat (b : Eu ds) (hb : b ∈ V) (L : Set (Coord du ds)) (hL : L ∈ Ls) :
      ∃ a ∈ U, (a, b) ∈ L := by
    obtain ⟨v, _, hvIn, rfl⟩ := hVert L hL
    exact ⟨v b, hvIn hb, hb, rfl⟩
  have hIn (w : P.Ξ) (hw : P.boxIndex w = i) : MapsTo (g i w) U V :=
    fun _ ha => hMargin i w hw (subset_closure ha)
  have hBound (w : P.Ξ) (hw : P.boxIndex w = i) (a : Eu du) (ha : a ∈ U) : ‖fderiv ℝ (g i w) a‖ ≤ A :=
    (hSlope i w hw a ha).trans (min_le_left _ _)
  have hPair (w : P.Ξ) (hw : P.boxIndex w = i) (w' : P.Ξ) (hw' : P.boxIndex w' = i) :
      HolonomyJacClose Ls η (B.c i) ξ (g i w) (g i w') :=
    hHol _ _ (hSmooth i w hw) (hSmooth i w' hw') (hBound w hw) (hBound w' hw')
      (fun _ ha => ⟨hIn w hw ha, hIn w' hw' ha⟩)
  have hFlat (w : P.Ξ) (hw : P.boxIndex w = i) (b : Eu ds) (hb : b ∈ V) :
      HolonomyJacClose Ls η (B.c i) ξ (g i w) (fun _ => b) :=
    hHol _ _ (hSmooth i w hw) contDiff_const (hBound w hw) (fun a _ => by simpa using hA)
      (fun _ ha => ⟨hIn w hw ha, hb⟩)
  have hSRB := P.approxMul_srbProduct hDisj i (hSrc i) (hBox i) hη hBudget hS hSBox
    (fun L hL => (hLeaves L hL).1) hCovers hSat (g i) (fun w hw => (hSmooth i w hw).continuous)
    hCross hPair (hDensity i hS) (hGeometry i hS hSBox)
  have hVol := P.approxMul_ambientProduct i hr (hSrc i) hη hBudget hS hSBox
    (fun L hL => (hLeaves L hL).1) hCovers hSat (g i) (fun w hw => (hSmooth i w hw).continuous)
    hCross hCrossFlat hFlat (hDensity i hS) (hGeometry i hS hSBox) (hAmbient i hS hSBox)
  exact (hSRB.and hVol).mono fun _ h hwi => ⟨h.1 hwi, h.2 hwi⟩

end RenormalisationCLT.Pesin.Maldonado.BoxFamily
