import RenormalisationCLT.Pesin.Charts.RefineLinearData
import RenormalisationCLT.Pesin.Charts.ManifoldOrbitComparison
import RenormalisationCLT.Pesin.Charts.HolderProjections
import RenormalisationCLT.Pesin.Charts.HolderGram

/-! Hölder estimates for the geometric data of the adapted frames on regular blocks. -/

open Bundle Set MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace RenormalisationCLT.PesinCharts

open Pesin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {d du ds : ℕ}
  {C : CollaredTangentAtlas I μ} {J : E ≃L[ℝ] EuclideanSpace ℝ (Fin d)}
  {β lam ε : ℝ} (T : C1PlusHolderDiffeo I M β)

local notation "S" => T.toHomeomorph.toMeasurableEquiv
local notation "A" => C.coordinates.matrixDerivative J T

/-- After accounting for the clearance of the selected atlas, both the
invariant projection and the adapted inner product are Hölder on bounded
regular blocks. The exponents are the same for all blocks. -/
theorem exists_linearData_with_holder_blocks (hμ : MeasurePreserving T μ μ)
    (D : LyapunovLinearData S μ A lam ε du ds)
    {G : ℝ} (hG : 1 ≤ G) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hgap : 3 * ε < lam)
    (Lip : NNReal) (hLip : 1 ≤ Lip) (hLipF : LipschitzWith Lip T)
    (hLipB : LipschitzWith Lip T.toDiffeomorph.symm)
    (hA : ∀ x, ‖A x‖ ≤ G ∧ ‖(A x)⁻¹‖ ≤ G) :
    let c := Real.log (2 * G * (((Lip : ℝ) * Real.exp 1) ^ β))
    let α := min ((lam - 3 * ε) * (β / (2 * (c + 2 * ε)))) (β / 2)
    ∃ D' : LyapunovLinearData S μ A lam ε du ds,
      D'.projection = D.projection ∧ (∀ x ∈ D'.reg, (D'.K x)⁻¹ ≤ C.clearance x) ∧
      0 < α ∧ α ≤ β ∧ ∃ θ > 0, θ ≤ α ∧ ∃ B₀ ≥ (0 : ℝ),
        ∀ L ≥ (1 : ℝ),
          let U := Real.sqrt 2 * L
          let B := B₀ + 2 * L ^ β
          let D₀ := 2 * U ^ 3 * Real.exp (lam - 3 * ε) + 2 * U ^ 2 * B
          ∃ H₀ ≥ (0 : ℝ), ∀ x ∈ D'.reg, D'.K x ≤ L → ∀ y ∈ D'.reg, D'.K y ≤ L →
            dist x y ≤ 1 → ‖D'.projection x - D'.projection y‖ ≤ D₀ * dist x y ^ α ∧
            ‖lyapGram A D'.projection S lam ε x - lyapGram A D'.projection S lam ε y‖ ≤
              H₀ * dist x y ^ θ := by
  intro c α
  obtain ⟨R, K, hR, hμR, hRT, hKm, hK, hKT, hKS, hClear, hc, B₀, hB₀, hOrb⟩ :=
    C.exists_orbit_comparison T hμ J hG hε hε₁ Lip hLip hLipF hLipB hA
  let U := D.reg ∩ R
  have hUm : MeasurableSet U := D.measurableSet_reg.inter hR
  have hμU : μ Uᶜ = 0 := by
    rw [show Uᶜ = D.regᶜ ∪ Rᶜ from compl_inter _ _, measure_union_null D.measure_reg_compl hμR]
  have hUT (x : M) : S x ∈ U ↔ x ∈ U := and_congr (D.apply_mem_reg_iff x) (hRT x)
  let K' (x : M) := max (D.K x) (K x)
  have hMax {x y : M} (hD : D.K y ≤ Real.exp ε * D.K x) (hK' : K y ≤ Real.exp ε * K x) :
      K' y ≤ Real.exp ε * K' x :=
    max_le (hD.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le))
      (hK'.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le))
  let D' := D.restrict U inter_subset_left hUm hμU hUT K' (D.measurable_K.max hKm)
    (fun _ => le_max_left _ _) (fun x => hMax (D.K_apply_le x) (hKT x))
    (fun x => hMax (D.K_symm_apply_le x) (hKS x))
  have hKClear (x : M) (hx : x ∈ D'.reg) : (D'.K x)⁻¹ ≤ C.clearance x :=
    (inv_anti₀ (zero_lt_one.trans_le (hK x)) (le_max_right (D.K x) (K x))).trans (hClear x hx.2)
  have hIn : MapsTo S D'.reg D'.reg := fun x hx => (D'.apply_mem_reg_iff x).mpr hx
  have hOut : MapsTo (S).symm D'.reg D'.reg := fun x hx => (D'.apply_mem_reg_iff _).mp
    (by simpa only [MeasurableEquiv.apply_symm_apply] using hx)
  have hdet := C.coordinates.matrixDerivative_det_ne_zero J T.toDiffeomorph
  have hα : 0 < α := by
    dsimp [α]
    have : 0 < lam - 3 * ε := by linarith
    have := T.β_pos
    positivity
  have hαβ : α ≤ β := (min_le_right _ _).trans (by linarith [T.β_pos])
  let g := Real.log G
  have hg : 0 ≤ g := Real.log_nonneg hG
  let c' := 2 * g + c + 2 * |lam - ε| + 2 * ε
  let θ := min (ε * (α / (2 * (c' + Real.log 2)))) (α / 2)
  have hθ : 0 < θ := by
    dsimp [θ, c']
    have := Real.log_pos (by norm_num : 1 < (2 : ℝ))
    positivity
  have hθα : θ ≤ α := (min_le_right _ _).trans (by linarith)
  refine ⟨D', rfl, hKClear, hα, hαβ, θ, hθ, hθα, B₀, hB₀, ?_⟩
  intro L hL
  let B := B₀ + 2 * L ^ β
  have hB : 0 ≤ B := add_nonneg hB₀ (mul_nonneg (by norm_num) (Real.rpow_nonneg (zero_le_one.trans hL) _))
  have hForward (x : M) (hx : x ∈ D'.reg) (hxL : D'.K x ≤ L) (n : ℕ) :
      D'.K ((⇑S)^[n] x) ≤ L * Real.exp (ε * n) :=
    (tempered_comparison_iterate_le S hIn (fun x _ => D'.K_apply_le x) hx n).trans
      ((mul_le_mul_of_nonneg_left hxL (Real.exp_pos _).le).trans_eq (mul_comm _ _))
  have hBackward (x : M) (hx : x ∈ D'.reg) (hxL : D'.K x ≤ L) (n : ℕ) :
      D'.K ((⇑(S).symm)^[n] x) ≤ L * Real.exp (ε * n) :=
    (tempered_comparison_iterate_le (S).symm hOut (fun x _ => D'.K_symm_apply_le x) hx n).trans
      ((mul_le_mul_of_nonneg_left hxL (Real.exp_pos _).le).trans_eq (mul_comm _ _))
  have hOrbits (x : M) (hx : x ∈ D'.reg) (hxL : D'.K x ≤ L)
      (y : M) (_ : y ∈ D'.reg) (_ : D'.K y ≤ L) (n : ℕ) :
      ‖fwdIt A S n x - fwdIt A S n y‖ ≤ B * Real.exp (c * n) * dist x y ^ β ∧
      ‖bwdIt A S n x - bwdIt A S n y‖ ≤ B * Real.exp (c * n) * dist x y ^ β :=
    hOrb L hL x hx.2 ((le_max_right (D.K x) (K x)).trans hxL) y n
  have hProj := holder_projection_on_block hIn hOut hdet D'.projection_idem D'.projection_comm
    D'.lyapEstimates hε.le hgap (zero_le_one.trans hL) T.β_pos hc hB hForward hBackward
    (fun x hx hxm y hy hym n => (hOrbits x hx hxm y hy hym n).1)
    (fun x hx hxm y hy hym n => (hOrbits x hx hxm y hy hym n).2)
  let D₀ := 2 * (Real.sqrt 2 * L) ^ 3 * Real.exp (lam - 3 * ε) + 2 * (Real.sqrt 2 * L) ^ 2 * B
  have hD₀ : 0 ≤ D₀ := by have := zero_le_one.trans hL; positivity
  have hPower (x : M) (_ : x ∈ D'.reg) (_ : D'.K x ≤ L) (n : ℕ) :
      ‖fwdIt A S n x‖ ≤ Real.exp (g * n) ∧ ‖bwdIt A S n x‖ ≤ Real.exp (g * n) := by
    have hExp : Real.exp (g * n) = G ^ n := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hG)]
    rw [hExp]
    constructor
    · exact norm_cocycle_le_pow A S hG (fun x => (hA x).1) n x
    · rw [bwdIt_eq_cocycle_symm A S hdet]
      exact norm_cocycle_le_pow _ (S).symm hG (fun x => (hA _).2) n x
  obtain ⟨H₀, hH₀, hGram⟩ := holder_lyapGram_on_block hIn hOut hdet D'.projection_idem
    D'.projection_comm D'.finerLyapEstimates hε (zero_le_one.trans hL) hα hαβ hc hB hD₀ hg
    hPower hOrbits hProj
  exact ⟨H₀, hH₀, fun x hx hxL y hy hyL hxy =>
    ⟨hProj x hx hxL y hy hyL hxy, hGram x hx hxL y hy hyL hxy⟩⟩

end RenormalisationCLT.PesinCharts
