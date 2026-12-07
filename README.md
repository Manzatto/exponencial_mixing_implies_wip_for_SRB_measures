# Exponentially mixing SRB measures satisfy the weak invariance principle — Lean formalization

This repository formalizes the main results of B. Bassols Cornudella and M. M. Castro, *Exponentially mixing SRB measures satisfy the weak invariance principle: a renormalisation approach*.

The project uses Lean 4.36.0 and Mathlib 4.36.0.

## Main theorems

The three main results are in [MainResults.lean](RenormalisationCLT/MainResults.lean), in the namespace `RenormalisationCLT`. They are available through `import RenormalisationCLT`.

| Article | Content | Lean |
| --- | --- | --- |
| Theorem A | A centred regular observable for an exponentially mixing SRB measure satisfies the CLT and the WIP with Green–Kubo variance. Variance zero characterizes the `L²` coboundaries, and some smooth centred observable has positive variance. | `Theorem_A` |
| Corollary B | An exponentially mixing invariant probability absolutely continuous with respect to Riemannian volume is SRB. The limit laws hold for every centred Hölder observable, and some smooth centred observable has positive variance. | `Theorem_B` |
| Theorem C | Under exponential mixing, asymptotic independence of the past and future paths is equivalent to the WIP. Either condition implies the CLT. | `Theorem_C` |

[StatementAudit.md](docs/StatementAudit.md) compares the hypotheses and conclusions of the main theorems, the numbered supporting results and the cited ingredients. It follows the numbering of the current manuscript.

## Proof structure

1. Exponential mixing of pairs gives uniform moment bounds for the normalized Birkhoff sums and bounds for their running maxima.
2. Asymptotic independence gives a dyadic recursion for the limiting path laws. It identifies the endpoint laws as Gaussian and the path laws as Brownian. The reverse implication follows by splitting a Brownian path into its independent increments on the two halves.
3. For SRB measures, backward contraction and the coupling of unstable pieces give asymptotic independence. For Corollary B, the positive Lyapunov exponent and absolute continuity with respect to volume give the SRB property.

The [Maldonado blueprint](RenormalisationCLT/Pesin/Maldonado/BLUEPRINT.md) locates the chart estimates, disintegrations and matched couplings used in the third step.

## Layout

```text
RenormalisationCLT.lean             Root import
RenormalisationCLT/
  MainResults.lean                 Theorem A, Corollary B and Theorem C
  Basic.lean, Paths.lean           Mixing, Birkhoff sums and polygonal paths
  ZeroStartPaths.lean              Path space of the manuscript
  Section2*.lean, Section3.lean    Variance, covariance and moment estimates
  Section5*.lean, Section6*.lean   Asymptotic independence and renormalisation
  Section7*.lean                   Positive exponent and positive variance
  Manifold/, Pesin/                Riemannian geometry and unstable couplings
  CitedProofs/                     Proofs of results cited in the manuscript
ErgodicTheory/                     Ergodic and cocycle theory
Audit.lean                         Axiom audit
docs/StatementAudit.md             Statement-by-statement comparison
```

## Build

Install Lean through [elan](https://github.com/leanprover/elan). Then run:

```sh
lake exe cache get
lake --wfail build RenormalisationCLT RenormalisationCLT.MainTheoremsRiemannian RenormalisationCLT.Pesin.Maldonado.All
lake --wfail lean Audit.lean
```

[Audit.lean](Audit.lean) reports the axioms of the named results and checks every declaration in the two local libraries, including cited and auxiliary results. It fails if a source module is missing or a declaration depends on an axiom outside `propext`, `Classical.choice` and `Quot.sound`.
