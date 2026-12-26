# Position integrals and charge measurements

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

For real positive definite precision matrices the normalized overlap is the determinant quotient. In a supplied joint rotation eigenbasis, the squared amplitudes sum to one and their integer-charge characteristic series equals the overlap. The specified finite cut probes then determine the mode multiset.

## Fidelity and finite-data stability

`Fidelity` evaluates the squared normalized position-space overlap for any two real positive definite precision matrices. For canonical matrices it applies the archived stability inequality to that integral. The exponent is minus one eighth of the ordered-pair sum of squared differences between square roots of the weights. Equivalently, the factor is one quarter for unordered edges.

For symmetric off-diagonal covariance estimates C with deterministic errors ε relative to −W/2, take the reconstructed off-diagonal weights to be max(0, −2C) and put zero on the diagonal. With ε also zero on the diagonal, `estimated_fidelity` proves existence of a canonical reconstruction with fidelity at least exp(−∑ᵢⱼ εᵢⱼ/4). For symmetric error tolerances this is exp(−∑ᵢ<ⱼ εᵢⱼ/2).

`SharpEdge` takes two sites, squared coupling u in (0,1) and the identity as reference. It verifies the canonical conditions, weight u/(1−u) and fidelity √(1−u)/(1−u/4). As u decreases to zero, minus log fidelity divided by the weight tends to 1/4.

`ChargeSupport` shows that every basis outcome with nonzero total charge has zero probability. It uses invariance of the determinant quotient under a common rotation and the same charge basis as the earlier measurement theorem.

## Scope

ChargeBasis requires the stated phase action on every basis vector for every rotation. Construction of that optical basis and its implementation by the detector, genericity, the separate signed-branch estimates and sampling bounds remain separate.

The files `Links.lean`, `Marginals.lean`, `Rotation.lean`, `CutTransform.lean`, `MaxDefs.lean`, `LocalPos.lean`, `Attainment.lean`, `Stationary.lean`, `Existence.lean`, `Comparison.lean`, `Rigidity.lean` reproduce the published dependencies byte for byte.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 26 axiom queries in addition to those in the reproduced files. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in Links Marginals Rotation CutTransform OpticalOverlap ChargeMeasurement MaxDefs LocalPos Attainment Stationary Existence Comparison Rigidity Fidelity ChargeSupport SharpEdge
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v SharpEdge
leanchecker --fresh -v ChargeSupport
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
