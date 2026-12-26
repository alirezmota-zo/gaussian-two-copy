# Position integrals and charge measurements

Supplement to the preprint by Ali Reza Motavalli, Independent researcher  
*For Zohre*  
27 December 2026

For real positive definite precision matrices the normalized overlap is the determinant quotient. In a supplied joint rotation eigenbasis, the squared amplitudes sum to one and their integer-charge characteristic series equals the overlap. The specified finite cut probes then determine the mode multiset.

## Scope

ChargeBasis requires the stated phase action on every basis vector for every rotation. Construction of that optical basis and its implementation by the detector, genericity, stability and sampling bounds remain separate.

The files `Links.lean`, `Marginals.lean`, `Rotation.lean`, `CutTransform.lean` reproduce the published dependencies byte for byte.

## Reproduction

Use Lean 4.34.1 with Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run the following commands from this directory with the pinned Mathlib build and its dependencies on `LEAN_PATH`. Each command must succeed. The added modules contain 16 axiom queries. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`.

```sh
set -eu
export LEAN_PATH=".:$LEAN_PATH"
for m in Links Marginals Rotation CutTransform OpticalOverlap ChargeMeasurement
do
  lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
leanchecker --fresh -v ChargeMeasurement
```

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

**AI assistance.** Astra (OpenAI Codex) assisted with mathematical development, Lean formalization, computation and drafting of this supplement. The manuscript records the assistance used for the original work.
