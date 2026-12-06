import RenormalisationCLT.Section7
import RenormalisationCLT.Manifold.RiemannianModel

/-!
# Volume measure for the Riemannian distance

We use Hausdorff volume in the ambient dimension, with the Hausdorff normalization.
This normalization is sufficient for comparisons by absolute continuity.
-/

open MeasureTheory Set Filter Topology Manifold Bundle
open scoped MeasureTheory ENNReal Manifold ContDiff

noncomputable section

namespace RenormalisationCLT

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The packing bound controls the top-dimensional Hausdorff volume. -/
theorem hausdorffMeasure_univ_le_packing (Mdl : ManifoldModel M) :
    μH[(Mdl.dim : ℝ)] (univ : Set M) ≤ ENNReal.ofReal Mdl.CM := by
  classical
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  have hr1 (n) : r n ≤ 1 := by
    dsimp [r]
    rw [div_le_iff₀ (by positivity), one_mul]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  choose F hcard hcover using fun n => exists_cover_finset Mdl (hr n) (hr1 n)
  let diamBound n := ENNReal.ofReal (r n)
  let U (n : ℕ) (x : F n) := Metric.ball (x : M) (r n / 2)
  have ht : Tendsto diamBound atTop (𝓝 0) := by
    have hrLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [diamBound, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrLim
  have hdiam (n : ℕ) (x : F n) : Metric.ediam (U n x) ≤ diamBound n := by
    apply Metric.ediam_le_iff.mpr
    intro y hy z hz
    have hy' : dist y x < r n / 2 := hy
    have hz' : dist (x : M) z < r n / 2 := dist_comm z (x : M) ▸ hz
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal ((dist_triangle _ (x : M) _).trans (by linarith))
  have hcov (n : ℕ) : (univ : Set M) ⊆ ⋃ x : F n, U n x := by
    intro x _
    obtain ⟨y, hyF, hy⟩ := hcover n x
    exact Set.mem_iUnion.mpr ⟨⟨y, hyF⟩, hy⟩
  refine (Measure.hausdorffMeasure_le_liminf_sum _ _ diamBound ht U
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov)).trans ?_
  refine le_trans liminf_le_limsup (limsup_le_of_le (by isBoundedDefault) ?_)
  refine Eventually.of_forall (fun n => ?_)
  calc
    _ ≤ ∑ _ : F n, diamBound n ^ (Mdl.dim : ℝ) := by
      exact Finset.sum_le_sum (fun x _ => ENNReal.rpow_le_rpow (hdiam n x) (by positivity))
    _ = ENNReal.ofReal ((F n).card * (r n) ^ Mdl.dim) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe, ENNReal.rpow_natCast]
      simp [diamBound, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow (hr n).le]
    _ ≤ ENNReal.ofReal Mdl.CM := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (Mdl.CM * (r n) ^ (-(Mdl.dim : ℝ))) * (r n) ^ Mdl.dim :=
          mul_le_mul_of_nonneg_right (hcard n) (pow_nonneg (hr n).le _)
        _ = _ := by
          rw [Real.rpow_neg (hr n).le, Real.rpow_natCast]
          field_simp [(hr n).ne']

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M]

/-- Top-dimensional Riemannian volume, with the normalization of Hausdorff measure. -/
def riemannianVolume (_I : ModelWithCorners ℝ E H) : Measure M := μH[(Module.finrank ℝ E : ℝ)]

instance : IsFiniteMeasure (riemannianVolume I (M := M)) :=
  ⟨(hausdorffMeasure_univ_le_packing (riemannianManifoldModel I M)).trans_lt ENNReal.ofReal_lt_top⟩

instance : NullSingletonClass (riemannianVolume I (M := M)) :=
  Measure.nullSingletonClass_hausdorff M (d := (Module.finrank ℝ E : ℝ))
    (by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℝ E))

end Manifold

end RenormalisationCLT
