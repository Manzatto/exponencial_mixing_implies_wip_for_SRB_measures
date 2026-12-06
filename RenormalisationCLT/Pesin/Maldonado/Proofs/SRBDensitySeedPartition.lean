import RenormalisationCLT.Manifold.ThinBoundaries
import RenormalisationCLT.Pesin.PlaqueDisintegration
import Mathlib.MeasureTheory.Measure.Support

/-! A seed partition obtained from plaques in a single chart. -/

open Filter MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace RenormalisationCLT.Pesin.Maldonado.SRBDensityAux

variable {M A : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  [SecondCountableTopology M] [MeasurableSpace A]
  [MeasurableSpace.CountablyGenerated A] [MeasurableSpace.SeparatesPoints A]
  {μ : Measure M} [IsFiniteMeasure μ]

/-- A positive-mass local plaque family gives a seed partition by cutting
it with one ball. An ambient displacement smaller than the clearance cannot
change the ball membership. Inside the ball the local leaf relation
preserves the plaque index. -/
theorem exists_seed_partition_of_local_plaques {B U : Set M}
    (hB : IsOpen B) (hU : MeasurableSet U) (hUB : U ⊆ B) (hMass : μ U ≠ 0)
    (L : A → Set M) (idx : U → A) (hIdx : Measurable idx)
    (hOwn : ∀ x : U, x.val ∈ L (idx x))
    (hCarrier : ∀ a, L a ⊆ U)
    (hFiber : ∀ (a : A) (x : U), x.val ∈ L a → idx x = a)
    (R : M → M → Prop)
    (hLocal : ∀ x ∈ B, ∀ y ∈ B, R x y → ∀ a, x ∈ L a ↔ y ∈ L a) :
    ∃ (P : Pesin.MeasurablePartition M) (c : M) (r : ℝ) (w : M → ℝ) (K : ℝ),
      ball c r ⊆ B ∧ Measurable w ∧ 0 ≤ K ∧
      (∀ t > 0, μ {x | w x < t} ≤ ENNReal.ofReal (K * t)) ∧
      (μ (U ∩ ball c r) ≠ 0) ∧
      (∀ x, ∀ hx : x ∈ U ∩ ball c r, P.atom x = L (idx ⟨x, hx.1⟩) ∩ ball c r) ∧
      (∀ x ∉ U ∩ ball c r, P.atom x = (U ∩ ball c r)ᶜ) ∧
      (∀ x, P.index x 0 = true ↔ x ∈ U ∩ ball c r) ∧
      (∀ x, ∀ hx : x ∈ U ∩ ball c r,
        (fun n => P.index x (n + 1)) = MeasurableSpace.mapNatBool A (idx ⟨x, hx.1⟩)) ∧
      ∀ x y, R x y → dist y x < w x → y ∈ P.atom x := by
  classical
  let ν := μ.restrict U
  have hν : 0 < ν U := by simpa [ν] using pos_iff_ne_zero.mpr hMass
  obtain ⟨c, hc, hcν⟩ := Measure.nonempty_inter_support_of_pos hν
  obtain ⟨R₀, hR₀, hR₀B⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (hUB hc))
  have hdist : Measurable (fun x : M => dist x c) :=
    (continuous_id.dist continuous_const).measurable
  obtain ⟨r, hr, K, hK, hBand⟩ := Manifold.exists_level_thin_bands μ
    (fun x : M => dist x c) hdist (show R₀ / 2 < R₀ by linarith)
  let W := ball c r
  let w (x : M) := |dist x c - r|
  have hW : W ⊆ B := (ball_subset_ball hr.2.le).trans hR₀B
  have hrpos : 0 < r := (half_pos hR₀).trans hr.1
  have hUPos : μ (U ∩ W) ≠ 0 := by
    have hPos := (Measure.mem_support_iff_forall c).mp hcν W (ball_mem_nhds _ hrpos)
    simpa only [ν, W, Measure.restrict_apply isOpen_ball.measurableSet, inter_comm] using hPos.ne'
  let S := U ∩ W
  have hS : MeasurableSet S := hU.inter isOpen_ball.measurableSet
  let code (x : M) : Bool × (ℕ → Bool) :=
    if hx : x ∈ S then (true, MeasurableSpace.mapNatBool A (idx ⟨x, hx.1⟩))
    else (false, fun _ => false)
  have hIn : Measurable (fun x : S => (true, MeasurableSpace.mapNatBool A (idx ⟨x.1, x.2.1⟩))) :=
    measurable_const.prodMk (MeasurableSpace.measurable_mapNatBool A |>.comp
      (hIdx.comp (measurable_subtype_coe.subtype_mk)))
  have hCode : Measurable code := Measurable.dite hIn measurable_const hS
  let P : Pesin.MeasurablePartition M := {
    gen
      | 0 => S
      | n + 1 => {x | (code x).2 n = true}
    measurableSet_gen
      | 0 => hS
      | n + 1 => measurableSet_eq_fun
          ((measurable_pi_apply n).comp (measurable_snd.comp hCode)) measurable_const }
  have hMarker (x : M) : P.index x 0 = (code x).1 := by
    by_cases hx : x ∈ S <;> simp [P, code, Pesin.MeasurablePartition.index, hx]
  have hTail (x : M) (n : ℕ) : P.index x (n + 1) = (code x).2 n := by
    simp [P, Pesin.MeasurablePartition.index]
  have hAtom (x y : M) : y ∈ P.atom x ↔ code y = code x := by
    change P.index y = P.index x ↔ _
    constructor
    · intro h
      exact Prod.ext (by simpa only [hMarker] using congrFun h 0)
        (funext fun n => by simpa only [hTail] using congrFun h (n + 1))
    · intro h
      funext n
      cases n with
      | zero => rw [hMarker, hMarker, h]
      | succ n => rw [hTail, hTail, h]
  have hA (x : M) (hx : x ∈ S) : P.atom x = L (idx ⟨x, hx.1⟩) ∩ W := by
    ext y
    rw [hAtom]
    by_cases hy : y ∈ S
    · rw [show code x = (true, MeasurableSpace.mapNatBool A (idx ⟨x, hx.1⟩)) by simp [code, hx],
        show code y = (true, MeasurableSpace.mapNatBool A (idx ⟨y, hy.1⟩)) by simp [code, hy]]
      constructor
      · intro h
        have he := MeasurableSpace.injective_mapNatBool A (congrArg Prod.snd h)
        exact ⟨he ▸ hOwn ⟨y, hy.1⟩, hy.2⟩
      · intro h
        rw [hFiber _ ⟨y, hy.1⟩ h.1]
    · have hNot : y ∉ L (idx ⟨x, hx.1⟩) ∩ W :=
        fun h => hy ⟨hCarrier _ h.1, h.2⟩
      simp [code, hx, hy, hNot]
  have hOther (x : M) (hx : x ∉ S) : P.atom x = Sᶜ := by
    ext y
    rw [hAtom]
    by_cases hy : y ∈ S <;> simp [code, hx, hy]
  refine ⟨P, c, r, w, K, hW, hdist.sub_const r |>.abs, hK, hBand, hUPos,
    hA, hOther, ?_, ?_, fun x y hR hw => ?_⟩
  · intro x
    rw [hMarker]
    change (code x).1 = true ↔ x ∈ S
    by_cases hx : x ∈ S <;> simp [code, hx]
  · intro x hx
    funext n
    rw [hTail]
    change x ∈ S at hx
    simp [code, hx]
  have hBall : y ∈ W ↔ x ∈ W := by
    have hDist := abs_le.mp (abs_dist_sub_le y x c)
    change dist y c < r ↔ dist x c < r
    constructor
    · intro hy
      by_contra! hx
      have hj := abs_of_nonneg (sub_nonneg.mpr hx)
      change dist y x < |dist x c - r| at hw
      linarith only [hDist.1, hy, hw, hj]
    · intro hx
      by_contra! hy
      have hj := abs_of_nonpos (sub_nonpos.mpr hx.le)
      change dist y x < |dist x c - r| at hw
      linarith only [hDist.2, hy, hw, hj]
  by_cases hx : x ∈ S
  · rw [hA x hx]
    have hyW := hBall.mpr hx.2
    exact ⟨(hLocal x (hW hx.2) y (hW hyW) hR _).mp (hOwn ⟨x, hx.1⟩), hyW⟩
  · rw [hOther x hx]
    intro hy
    have hxW := hBall.mp hy.2
    have hxL := (hLocal x (hW hxW) y (hW hy.2) hR _).mpr (hOwn ⟨y, hy.1⟩)
    exact hx ⟨hCarrier _ hxL, hxW⟩

end RenormalisationCLT.Pesin.Maldonado.SRBDensityAux
