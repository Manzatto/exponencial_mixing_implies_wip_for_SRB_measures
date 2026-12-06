import RenormalisationCLT.Pesin.Unstable.SmoothCutoffHigher
import RenormalisationCLT.Pesin.Regularity.HigherHolder

/-! Preservation of the last derivative's local Hölder exponent by the cutoff. -/

open Set Metric
open scoped ContDiff Topology

namespace RenormalisationCLT.PesinCore

open PesinUnstable.Charts

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ} {g : E → F}

theorem contDiffLocHolderAt_smoothCutoff {k : ℕ} {α : ℝ}
    (hρ : 0 < ρ) (hα : α ∈ Icc (0 : ℝ) 1)
    (hg : ∀ x ∈ closedBall (0 : E) (2 * ρ), ContDiffLocHolderAt k α g x) (x : E) :
    ContDiffLocHolderAt k α (smoothCutoff ρ g) x := by
  by_cases hx : x ∈ closedBall (0 : E) (2 * ρ)
  · let L (p : ℝ × F) := p.1 • p.2
    have hb : ContDiffLocHolderAt k α (bumpScaled E ρ) x :=
      ContDiffLocHolderAt.from_contDiffAt_succ hα.2 (contDiff_bumpScaled ρ).contDiffAt
    have hs : ContDiff ℝ ∞ L := contDiff_smul
    have hL : ContDiffLocHolderAt k α L (bumpScaled E ρ x, g x) :=
      ContDiffLocHolderAt.from_contDiffAt_succ hα.2 (hs.of_le (by simp)).contDiffAt
    exact ContDiffLocHolderAt.comp (g := L) (f := fun p => (bumpScaled E ρ p, g p)) hα hL
      (hb.prodMk (hg x hx)) (Or.inl (hs.of_le (by simp)).contDiffAt)
  · have hlt : 2 * ρ < ‖x‖ := not_le.mp (mem_closedBall_zero_iff.not.mp hx)
    have hC : ContDiffLocHolderAt k α (0 : E → F) x :=
      ContDiffLocHolderAt.from_contDiffAt_succ hα.2 contDiffAt_const
    exact hC.congr_of_eventuallyEq ((isCutoffProfile_bumpScaled E hρ).eventuallyEq_zero hlt)

end RenormalisationCLT.PesinCore
