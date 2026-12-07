# Section 5.1 in Lean: design notes

Files (namespace `RenormalisationCLT.Pesin`; `All.lean` imports all four):

| file | content | paper |
|---|---|---|
| `Regularity.lean` | `IsC1PlusHolder`, `C1PlusHolderDiffeo` | standing hypothesis on `T` |
| `Lyapunov.lean` | `HasLyapunovExp`, `lyapunovExponent`, `exponentsAt`, `oseledets_lyapunov`, `oseledets_splitting_manifold`, `HasPositiveExponent`, `IsSmallestPositiveExponent` | Thm 4.1, Def 4.2 |
| `Unstable.lean` | `globalUnstable`, `ImmersedLeaf` (+ `edist`, `ball`, `volume`, `IsIntrinsicNhd`, `IsEmbeddedDisc`), `IsUnstableLeaf` | Def. 4.3 |
| `../Unstable/PesinTheorem.lean` | `pesin_unstable`, `pesin_unstable_with_path_lifts` | Thm. 4.4 |
| `SRB.lean` | `MeasurablePartition` (+ `atom`, `condMeasure`), `IsSubordinate`, `IsSRB`, `exists_srbMeasure`, `nonempty_srbMeasure` | Def 4.5, the bridge |

## Setting

`M` is a manifold over a finite-dimensional `E` via a boundaryless model `I`, with
`[MetricSpace M] [CompactSpace M] [ConnectedSpace M] [IsManifold I ∞ M]`, a smooth Riemannian metric
`[RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsContMDiffRiemannianBundle I ∞ E _]`,
and `[IsRiemannianManifold I M]`, so the distance of `M` is the Riemannian distance. It is the same
`MetricSpace M` that `Basic.lean` uses. `[MeasurableSpace M] [BorelSpace M]`; `M` is then standard Borel
automatically. Norms on `TangentSpace I x` are the Riemannian ones, from the scoped `Bundle`
instances, not the norm of `E`. This was checked: `‖v‖ = ‖(v : E)‖` is not `rfl`.

## Definitions and fidelity

* **`IsC1PlusHolder I J β f`**: `f` is `C¹` and, for each `x`, the derivative of
  `writtenInExtChartAt I J x f` (within `range I`) is `β`-Hölder near `extChartAt I x x`. The atlas is
  `C^∞`, so the condition does not depend on the charts. On compact `M` it is the usual "Hölder
  derivative in a finite atlas". **`C1PlusHolderDiffeo I M β`** is a `Diffeomorph I I M M 1` with
  `0 < β ≤ 1` and with `T` and `T⁻¹` both `C^{1+β}`. `toHomeomorph : M ≃ₜ M` gives the `T` of `Basic`.
* **Derivative cocycle**: `D_xTⁿ = mfderiv I I T^[n] x`. **`HasLyapunovExp I T x v χ`** says
  `(1/n) log ‖D_xTⁿ v‖ → χ`, which is (4.1). `lyapunovExponent` is the `limUnder`.
  `exponentsAt I T x = {χ(x,v) : v ≠ 0, limit exists}`.
* **Theorem 5.1** has two forms. (a) `oseledets_lyapunov` is the paper's statement for any invariant
  probability ν. It gives measurable, a.e. `T`-invariant `k`, `χ` with `k ≤ dim M` and `χ` strictly
  increasing on `[0,k)`. Every `v ≠ 0` has its exponent among the `χ x i`, and each of them is
  attained. Indices are shifted by one relative to the paper. (b) `oseledets_splitting_manifold` is
  the ergodic splitting `T_xM = ⨁ Eᵢ(x)`. It gives invariance under `D_xT`, forward exponent `lamᵢ`,
  and backward exponent `-lamᵢ` (through `T.symm`). This mirrors `ErgodicTheory.oseledets_splitting`
  and uses the same `StrictAnti` convention. Measurability of a subspace field means its graph is
  Borel in `TangentBundle I M` (`MeasurableSubspaceField`).
* **Definition 5.2**: `HasPositiveExponent` means that a.e. some exponent is `> 0`, i.e. `χ_{k(x)}(x) > 0`.
  `IsSmallestPositiveExponent T ν lam` gives the `λ` of Theorem 5.4: an a.e. exponent that is `≤`
  every positive exponent a.e. For ergodic ν the exponents are a.e. constant.
* **Definition 5.3**: `globalUnstable T x = {y | ∃ c > 0, eventually d(T⁻ⁿx, T⁻ⁿy) ≤ e^{-cn}}`. This
  is the paper's `limsup (1/n) log d < 0` with `log 0 = -∞`, so `x ∈ W^u(x)` (`mem_globalUnstable_self`).
  "Immersed submanifold" is **`ImmersedLeaf I M β`**: an injective `C^{1+β}` immersion
  `param : ℝ^u → M` (`EuclideanSpace ℝ (Fin u)`, injective `mfderiv`). It has the following
  intrinsic notions:
  * `edist a b` is the infimum, over `C¹` paths `γ` from `a` to `b` in `ℝ^u`, of the Riemannian length
    of `param ∘ γ`. This is the Riemannian distance of the induced metric, written in the same shape
    as Mathlib's `riemannianEDist`.
  * `ball r` is `W^u_r(x)`: the image of `{a | edist 0 a < r}`, with centre `param 0`. `ball_mono`
    is proved.
  * `volume` is `m^u_x`, defined as `μH[u]` restricted to `range param`. By the area formula this
    equals the Riemannian volume up to a constant factor coming from Mathlib's normalisation of
    `μH`, so absolute continuity is unaffected. Ambient and intrinsic distances agree to first
    order, so they give the same `μH[u]`. `u` is determined by the image: it is its Hausdorff
    dimension.
  * `IsIntrinsicNhd S` means `S` contains some `ball r` with `r > 0`.
  * `IsEmbeddedDisc r` means the closed intrinsic parameter ball is compact and `param` restricted
    to it is a topological embedding.

  `IsUnstableLeaf T x L` means `param 0 = x` and `range param = W^u(x)`.
  *Why a parametrisation:* "intrinsic distance/topology" refers to the immersed structure. In
  pathological cases a subset can carry inequivalent immersed structures (figure-eight phenomena),
  so the bare set `W^u(x)` cannot fix `W^u_r(x)`. Pesin's theorem supplies the canonical structure,
  `⋃ₙ Tⁿ W^u_loc(T⁻ⁿx) ≅ ℝ^u`. An alternative was the length metric of `M`-paths contained in the set
  `W^u(x)`. It was rejected: it equals the leaf distance only for weakly embedded leaves, which is
  not clear for Pesin leaves, and it can only enlarge balls, which would strengthen (4.2).
* **Theorem 5.4** (`pesin_unstable`): `T` is `C^{1+β}`, μ is ergodic and invariant, and `lam` is the
  smallest positive exponent. The conclusion is that there are leaves `L` with
  `IsUnstableLeaf T x (L x)` a.e., `τ₀ > 0`, compact `P τ`, `ξ τ > 0`, and `C τ` for `τ ∈ (0,τ₀)`
  such that:
  * (i) `P τ ⊆ P τ'` for `τ' < τ` and `μ(P τ) → 1`;
  * (ii) for `x ∈ P τ`, `L x` is the unstable leaf and `W^u_{ξ τ}(x)` is an embedded disc;
  * (iii) (4.2) holds with `e^{-lam i/2}`.

  Ergodicity is assumed: in the paper μ is mixing, and λ needs constant exponents.
* **Definitions 1.2 and 5.5**:
  * `MeasurablePartition M` is a countable generating family of measurable sets, with
    `atom x = {y | same membership pattern}`. These are exactly Rokhlin's measurable partitions
    (mod 0). A partition of a full-measure set reduces to this by adding the complement as one atom.
  * `condMeasure P μ x` is `(μ.map (π, id)).condKernel (π x)`, where `π = index : M → (ℕ → Bool)`.
    This is Rokhlin's disintegration, unique mod 0 by Mathlib.
  * `IsSubordinate T μ L P` holds when, a.e., `L x` is the unstable leaf of `x`,
    `atom x ⊆ W^u(x)`, and `atom x` is an intrinsic neighbourhood of `x`.
  * `IsSRB I β T μ` is `HasPositiveExponent ∧ ∃ L P, IsSubordinate ∧ ∀ᵐ x, condMeasure P μ x ≪ (L x).volume`.
    This is the **"for some partition"** form. Independence of the partition (Ledrappier–Young) is
    neither stated nor used.

## The bridge

`exists_srbMeasure`: let `T : C1PlusHolderDiffeo I M β` and let μ be an invariant probability with
`IsSRB I β T.toHomeomorph μ` and `ExpMixing α T μ` (`0 < α ≤ 1`, as in `Basic`). Then there are leaves
`L` (a.e. unstable) and `S : SRBMeasure T.toHomeomorph μ` with `S.pesin.Wu x r = (L x).ball r` for all
`x, r`. This ties the abstract `Wu` of `PesinData` to the real intrinsic balls.
`nonempty_srbMeasure` (proved from it) is the form the main development consumes.

## Scope of the proved results

`oseledets_lyapunov` and `oseledets_splitting_manifold` use ergodicity. Theorem 5.1 of the
manuscript allows general invariant probabilities. Theorem 5.4 now follows from the assembled
unstable leaves and compact Pesin blocks. The proof of `exists_srbMeasure` also uses the effective
equidistribution result of Maldonado. Its remaining geometric inputs are tracked in the
[Maldonado blueprint](../Maldonado/BLUEPRINT.md).
