import RenormalisationCLT.Pesin.UnstableHolonomyIntrinsic
import RenormalisationCLT.Pesin.UnstableHolonomyPacking

/-! Packing compact sets with the length distance of a transverse immersion. -/

open Set Metric Manifold Bundle
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace RenormalisationCLT.Pesin

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : F → M}

/-- The two-sided derivative estimates on a normalized ball compare its
Euclidean distance to the intrinsic distance, including paths that may leave the ball. -/
theorem pullEDist_comparison_of_normalized_ball
    (hf : ContMDiff 𝓘(ℝ, F) I 1 f) {c : F} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hD : ∀ a ∈ ball c (24 * ρ), ∀ w : F,
      ‖w‖ / 2 ≤ ‖mfderiv 𝓘(ℝ, F) I f a w‖ ∧
        ‖mfderiv 𝓘(ℝ, F) I f a w‖ ≤ 2 * ‖w‖)
    {x y : F} (hx : pullEDist I f c x ≤ ENNReal.ofReal (4 * ρ))
    (hy : pullEDist I f c y ≤ ENNReal.ofReal (4 * ρ)) :
    ENNReal.ofReal (dist x y / 2) ≤ pullEDist I f x y ∧
      pullEDist I f x y ≤ ENNReal.ofReal (2 * dist x y) := by
  have hLower (a : F) (ha : pullEDist I f c a ≤ ENNReal.ofReal (4 * ρ)) : dist a c ≤ 8 * ρ := by
    have h := le_pullEDist_of_ball hf (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (R := 24 * ρ) (c := c) (fun p hp w => by simpa [div_eq_inv_mul] using (hD p hp w).1) c a
    rw [dist_self, sub_zero] at h
    have hMin := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ 4 * ρ by positivity)).mp (h.trans ha)
    rw [← dist_eq_norm] at hMin
    exact (min_le_iff.mp (show min (dist a c) (24 * ρ) ≤ 8 * ρ by linarith)).resolve_right (by linarith)
  have hx' := hLower x hx
  have hy' := hLower y hy
  have hxy : dist x y ≤ 24 * ρ - dist x c := by
    have h := dist_triangle_right x y c
    linarith
  constructor
  · have h := le_pullEDist_of_ball hf (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (R := 24 * ρ) (c := c) (fun p hp w => by simpa [div_eq_inv_mul] using (hD p hp w).1) x y
    rw [← dist_eq_norm, dist_comm y x, min_eq_left hxy] at h
    simpa [div_eq_inv_mul] using h
  · have h := pullEDist_le_of_convex hf (convex_ball c (24 * ρ))
      (mem_ball.mpr (show dist x c < 24 * ρ by linarith))
      (mem_ball.mpr (show dist y c < 24 * ρ by linarith))
      (fun p hp w => (hD p hp w).2)
    rwa [← dist_eq_norm, dist_comm y x] at h

private structure IntrinsicParameter (F : Type*) where
  val : F

private theorem IntrinsicParameter.val_injective : Function.Injective (IntrinsicParameter.val : IntrinsicParameter F → F) := by
  intro x y h
  cases x
  cases y
  cases h
  rfl

/-- Intrinsic open balls are open in the original Euclidean parameters. -/
theorem isOpen_preimage_pullEDist_Iio
    (hf : ContMDiff 𝓘(ℝ, F) I 1 f)
    (hBound : ∀ R > (0 : ℝ), ∃ B > (0 : ℝ), ∀ x ∈ closedBall (0 : F) R, ∀ w : F,
      ‖mfderiv 𝓘(ℝ, F) I f x w‖ ≤ B * ‖w‖)
    (c : F) (r : ℝ) :
    IsOpen {x | pullEDist I f c x < ENNReal.ofReal r} := by
  rw [Metric.isOpen_iff]
  intro x hx
  change pullEDist I f c x < ENNReal.ofReal r at hx
  have hFinite := ne_top_of_lt (hx.trans_le le_top)
  let d := (pullEDist I f c x).toReal
  have hd : ENNReal.ofReal d = pullEDist I f c x := ENNReal.ofReal_toReal hFinite
  have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
  have hdr : d < r := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd₀).mp (by rwa [hd])
  let R := ‖x‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨B, hB, hDer⟩ := hBound R hR
  refine ⟨min 1 ((r - d) / B), lt_min zero_lt_one (div_pos (sub_pos.mpr hdr) hB), ?_⟩
  intro y hy
  have hxR : x ∈ closedBall (0 : F) R := mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith)
  have hyR : y ∈ closedBall (0 : F) R := by
    apply mem_closedBall_zero_iff.mpr
    have h := norm_le_norm_sub_add y x
    rw [← dist_eq_norm] at h
    have hDist := (mem_ball.mp hy).trans_le (min_le_left _ _)
    dsimp [R]
    linarith
  have hSmooth := pullEDist_le_of_convex hf (convex_closedBall _ _) hxR hyR hDer
  have hSmall : B * ‖y - x‖ < r - d := by
    rw [← dist_eq_norm]
    exact (lt_div_iff₀' hB).mp ((mem_ball.mp hy).trans_le (min_le_right _ _))
  change pullEDist I f c y < _
  calc
    _ ≤ pullEDist I f c x + pullEDist I f x y := pullEDist_triangle hf
    _ ≤ ENNReal.ofReal d + ENNReal.ofReal (B * ‖y - x‖) := by rw [hd]; exact add_le_add le_rfl hSmooth
    _ = ENNReal.ofReal (d + B * ‖y - x‖) := (ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)).symm
    _ < _ := ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by dsimp [d]; positivity) |>.mpr (by linarith)

variable [FiniteDimensional ℝ F]

/-- A compact set of transverse parameters has uniformly bounded multiplicity
at every radius admitting local normalized coordinates for its length metric. -/
theorem exists_multiplicity_bound_of_local_intrinsic_charts :
    ∃ m : ℕ, ∀ (f : F → M), ContMDiff 𝓘(ℝ, F) I 1 f →
      (∀ R > (0 : ℝ), ∃ B > (0 : ℝ), ∀ x ∈ closedBall (0 : F) R, ∀ w : F,
        ‖mfderiv 𝓘(ℝ, F) I f x w‖ ≤ B * ‖w‖) →
      ∀ {K : Set F}, IsCompact K → ∀ ρ : ℝ, 0 < ρ →
      (∀ c ∈ K, ∃ φ : F → F, ∀ a ∈ K, pullEDist I f c a < ENNReal.ofReal (4 * ρ) →
        ∀ b ∈ K, pullEDist I f c b < ENNReal.ofReal (4 * ρ) →
          ENNReal.ofReal (dist (φ a) (φ b) / 2) ≤ pullEDist I f a b ∧
            pullEDist I f a b ≤ ENNReal.ofReal (2 * dist (φ a) (φ b))) →
      ∃ S : Set F, S.Finite ∧ S ⊆ K ∧
        (∀ x ∈ K, ∃ z ∈ S, pullEDist I f x z ≤ ENNReal.ofReal ρ) ∧
        ∀ x, (S ∩ {z | pullEDist I f z x < ENNReal.ofReal (2 * ρ)}).ncard ≤ m := by
  obtain ⟨m, hm⟩ := exists_multiplicity_bound_of_local_bilipschitz_charts F
  refine ⟨m, fun f hf hB K hK ρ hρ hChart => ?_⟩
  have hBound {R : ℝ} {a b : F} (ha : a ∈ closedBall 0 R) (hb : b ∈ closedBall 0 R)
      {B : ℝ} (hD : ∀ x ∈ closedBall (0 : F) R, ∀ w : F,
        ‖mfderiv 𝓘(ℝ, F) I f x w‖ ≤ B * ‖w‖) :
      pullEDist I f a b ≤ ENNReal.ofReal (B * dist a b) := by
    rw [dist_comm, dist_eq_norm]
    exact pullEDist_le_of_convex hf (convex_closedBall _ _) ha hb hD
  have hFinite (a b : F) : pullEDist I f a b ≠ ⊤ := by
    let R := max ‖a‖ ‖b‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨B, _, hD⟩ := hB R hR
    have ha : a ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith [le_max_left ‖a‖ ‖b‖])
    have hb : b ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith [le_max_right ‖a‖ ‖b‖])
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hBound ha hb hD)
  let : PseudoEMetricSpace (IntrinsicParameter F) := PseudoEMetricSpace.ofEDist
    (fun a b => pullEDist I f a.val b.val)
    (fun _ => pullEDist_self hf) (fun _ _ => pullEDist_comm hf) (fun _ _ _ => pullEDist_triangle hf)
  let : PseudoMetricSpace (IntrinsicParameter F) :=
    PseudoEMetricSpace.toPseudoMetricSpace (fun a b => hFinite a.val b.val)
  have hEd (a b : IntrinsicParameter F) : edist a b = pullEDist I f a.val b.val := rfl
  have hDist (a b : IntrinsicParameter F) : dist a b = (pullEDist I f a.val b.val).toReal := rfl
  have hUp : Continuous (IntrinsicParameter.mk : F → IntrinsicParameter F) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    let R := ‖x‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    obtain ⟨B, hBp, hD⟩ := hB R hR
    refine ⟨min 1 (ε / B), lt_min zero_lt_one (div_pos hε hBp), fun y hy => ?_⟩
    have hRadius : dist y x < 1 := hy.trans_le (min_le_left _ _)
    have hy' : y ∈ closedBall 0 R := by
      apply mem_closedBall_zero_iff.mpr
      have h := norm_le_norm_sub_add y x
      rw [← dist_eq_norm] at h
      dsimp [R]
      linarith
    have hx : x ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr (by dsimp [R]; linarith)
    rw [hDist]
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (hBound hy' hx hD)).trans_lt ?_
    exact (lt_div_iff₀' hBp).mp (hy.trans_le (min_le_right _ _))
  let K' := (IntrinsicParameter.mk : F → IntrinsicParameter F) '' K
  have hK' : IsCompact K' := hK.image hUp
  let r : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hChart' (c : IntrinsicParameter F) (hc : c ∈ K') :
      ∃ φ : IntrinsicParameter F → F,
        ∀ a ∈ K' ∩ ball c (4 * (r : ℝ)), ∀ b ∈ K' ∩ ball c (4 * (r : ℝ)),
          dist a b / 2 ≤ dist (φ a) (φ b) ∧ dist (φ a) (φ b) ≤ 2 * dist a b := by
    obtain ⟨x, hx, rfl⟩ := hc
    obtain ⟨φ, hφ⟩ := hChart x hx
    refine ⟨φ ∘ IntrinsicParameter.val, ?_⟩
    rintro a ⟨⟨y, hy, rfl⟩, ha⟩ b ⟨⟨z, hz, rfl⟩, hb⟩
    have hBase {p : F} (hp : IntrinsicParameter.mk p ∈ ball (IntrinsicParameter.mk x) (4 * (r : ℝ))) :
        pullEDist I f x p < ENNReal.ofReal (4 * ρ) := by
      have hp' := ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.mpr (mem_ball.mp hp)
      rw [← edist_dist, hEd, pullEDist_comm hf] at hp'
      exact hp'
    obtain ⟨hLow, hHigh⟩ := hφ y hy (hBase ha) z hz (hBase hb)
    have hl := ENNReal.toReal_mono (hFinite y z) hLow
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hHigh
    rw [ENNReal.toReal_ofReal (by positivity)] at hl hh
    rw [hDist]
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  obtain ⟨S, hSfin, hSK, hCover, hOverlap⟩ := hm hK' r hρ hChart'
  refine ⟨IntrinsicParameter.val '' S, hSfin.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha, h⟩ := hSK hz
    rwa [← h]
  · intro x hx
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (hCover (mem_image_of_mem _ hx))
    refine ⟨z.val, mem_image_of_mem _ hz, ?_⟩
    have hd := ENNReal.ofReal_le_ofReal (mem_closedBall.mp hzx)
    rwa [← edist_dist, hEd] at hd
  · intro x
    have hSet : IntrinsicParameter.val '' S ∩ {z | pullEDist I f z x < ENNReal.ofReal (2 * ρ)} =
        IntrinsicParameter.val '' (S ∩ ball (IntrinsicParameter.mk x) (2 * (r : ℝ))) := by
      ext z
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hz⟩
        refine ⟨a, ⟨ha, mem_ball.mpr ?_⟩, rfl⟩
        change edist a (IntrinsicParameter.mk x) < _ at hz
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hz
        exact hz
      · rintro ⟨a, ⟨ha, hz⟩, rfl⟩
        refine ⟨mem_image_of_mem _ ha, ?_⟩
        change edist a (IntrinsicParameter.mk x) < _
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
        exact mem_ball.mp hz
    rw [hSet, ncard_image_of_injective _ IntrinsicParameter.val_injective]
    exact hOverlap (IntrinsicParameter.mk x)

end RenormalisationCLT.Pesin
