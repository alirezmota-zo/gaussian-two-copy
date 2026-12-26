# Recovering Gaussian entanglement from two-copy fluctuations

**Lean supplement of 27 December 2026.** [Position integrals and charge measurements](formal/2026-12-27/README.md) gives the exact assumptions, conclusions and replay instructions. The manuscript and its archived proof files are unchanged.

Ali Reza Motavalli · Independent researcher · 22 December 2026, revised 24 and 26 December 2026 · Unrefereed research preprint

[Manuscript](two_copy.pdf) · [LaTeX](two_copy.tex) + [signed extension](SignedExtension.tex) · [complete reproducibility ZIP](two_copy_complete.zip) · [Lean sources](lean/) · [Compiler report](verification.txt) · [Kernel replay](kernel-replay.txt)

## What is reconstructed?

Each trial uses two identical centered copies of an oscillator array. Mix the copies locally in the circular basis. Record the output occupation difference at every site. Write C for the covariance of those signed counts over repeated trials.

For real pure Gaussian wavefunctions with positive definite precision K and nonpositive off-diagonal entries, local coordinate dilations set the diagonal of K to one. Then Wᵢⱼ = −2 Cᵢⱼ for distinct sites gives independent nonnegative coordinates on this class. Every such weighted graph has exactly one canonical precision. Recovering K fixes every reduced spectrum. Theorem 1.2 bounds global infidelity from the error in square roots of weights.

The promise on the input family matters. The four-site example attains opposite entropy bounds with the same C. Two eight-site states have the same spectra on every set of up to three sites, with four-site purities 36/49 and 3/4. The ring construction extends the obstruction to arbitrary even half-size. The full distribution of the counts retains the cut spectra even for signed real precisions.

### Revised signed-covariance results

For every nonnegative interaction W, all normalized real signed precisions are characterized by unique variational sign branches, including zero-weight boundaries. The sharp dimension-free squared-fidelity and affine-invariant distance bounds apply on each branch. Exact local **Gaussian**-unitary equivalence reduces to vertex sign switches and normalized inversion on connected components; there are $2^{m-d}$ distinct classes on strictly positive data for d≥3, where m=d(d−1)/2. The full joint two-copy population law generically identifies the class for d≥4 (no exceptions on strictly positive four-site data), using at most 9m+81(m−d) classical Fourier values of the same measurement. Finite-shot recovery is guaranteed on separated compact strictly positive weight domains, not uniformly near exceptional or boundary data. These conclusions do not assert unrestricted local-unitary equivalence.

This is a standalone sequel to [Gaussian entanglement as a hypergraph cut](https://github.com/alirezmota-zo/gaussian-renyi-cuts), and the signed-covariance theorem is distinct from single-copy photon-counting recovery. The preceding public manuscript remains available at [commit 12d06eb](https://github.com/alirezmota-zo/gaussian-two-copy/tree/12d06eb872762be021c0678d3fd0d8b57c0269af).

## Numerical reconstruction

Use Python 3 with NumPy installed. In the extracted folder run

```sh
python3 -B reconstruct.py
python3 -B checks.py
python3 -B dense_four_mod3_benchmark.py
```

The first script solves the four-edge example. The second uses a fixed seed. Its numerical report is [checks.txt](checks.txt). The third is a separate synthetic four-site modulo-three finite-shot benchmark with its own [log](dense_four_mod3_benchmark.log). To work with repeated data in an array called `counts`, one independent trial per row and one labelled site per column, use

```python
from reconstruct import estimate_weights, recover, graph, residual, squared_modes
W = estimate_weights(counts, groups=1)
K = recover(W)
print(residual(W, graph(K)))
print(squared_modes(K, [0, 1]))
```

Use an odd number of equal groups for the median estimator. With exact input weights, pass a real symmetric, nonnegative matrix with zero diagonal directly to `recover`. The solver works on active edges and checks both positive definiteness and the numerical residual. It uses a dense Hessian, so it is meant for small and moderate systems. It can fail to reach tolerance near singularity. The residual quantifies the error of the numerical solve separately from the statistical error of estimating W. Clipping weights at zero does not certify that the unknown state belongs to the promised class.

## Reproduce the Lean check

The 33 modules target Lean 4.34.1. Mathlib is pinned at `d13f23b723b8a846827a245b89c10fc7d3f11612`. With elan installed and access to the dependencies, start in the directory containing this file.

```sh
cd lean
lake update
lake exe cache get
lake build
lake env lean ChargeGraph.lean
lake env lean ../ProjectReplay.lean
```

The recorded build used the pinned Lean executable with prebuilt Mathlib and a fresh directory for project objects. The replay checks the project modules against their imports with LeanChecker from the same Lean release. All printed theorem dependencies are the standard axioms of propositional extensionality, classical choice and quotient soundness. No additional axioms, proof placeholders or native decision shortcuts are used.

| Start with | What the development checks |
| --- | --- |
| [ChargeGraph](lean/ChargeGraph.lean) | The bijection, identification from charge covariance and global fidelity bound. |
| [Existence](lean/Existence.lean), [Stationary](lean/Stationary.lean) | Compactness, attainment, and construction for any nonnegative graph, including zero edges. |
| [Rigidity](lean/Rigidity.lean), [Comparison](lean/Comparison.lean) | The exact sum of squares, injectivity and deterministic overlap inequality. |
| [Marginals](lean/Marginals.lean), [Charge](lean/Charge.lean) | Spectral recovery of edges from one- and two-site moments, factorized one-copy contractions and the graph cut identity. |
| [Rotation](lean/Rotation.lean), [CutTransform](lean/CutTransform.lean) | Half-angle determinant, cut signal, recovery of modes by polynomial interpolation. |
| [LoopSignal](lean/LoopSignal.lean), [FairMarks](lean/FairMarks.lean) | Trace-log series, closed walks and the average over binary mark strings. |
| [Extremes](lean/Extremes.lean), [FourGap](lean/FourGap.lean) | Bounds on squared modes and entropy, identical covariances and an unbounded entropy difference. |
| [Counterexample](lean/Counterexample.lean) | All equalities of small mode multisets and both four-site purities in the eight-site example. |
| [ShiftCycle](lean/ShiftCycle.lean), [CycleFactor](lean/CycleFactor.lean), [RingEntropy](lean/RingEntropy.lean) | Signed cyclic shift, positivity of the two ring states and their exact entropy difference on the first-site transversal for every even m ≥ 4. |

The 11 additive modules verify the actual closed-branch attainment, existence/uniqueness including the boundary, signed-fibre compatibility, exact distance/fidelity identities, scalar affine metric bound, rotation and sign-gauge algebra, gauge cardinality, and the actual four-site highest coefficient, inverse cross minor and sign contrast. See [SignedStationary](lean/SignedStationary.lean), [SignedDistance](lean/SignedDistance.lean), [SignedGaugeCount](lean/SignedGaugeCount.lean) and the complete declaration map in Section 8. The fresh source closure used strict warnings-as-errors and native kernel replay for all 33 project modules. The eigenvalue-to-affine-metric link, implicit-function/exceptional-set arguments, complete Laurent expansion, Gaussian-unitary and finite-data assembly are written proofs, not end-to-end Lean.

The matrix formalization starts with the stated one-copy second moments, real Gaussian overlap and normal-mode formulas. It does not derive the underlying quantum theory. The operator interpretation, Gaussian integration, probability interpretation of the marked series, optimality of the constant, separability example, reduction of arbitrary ring cuts by sign switches and statistical guarantee have paper proofs. Numerical checks are separate from formal proofs.

The manuscript is an unrefereed preprint.

The author contributed to problem selection, critical interrogation of intermediate arguments, and the direction of solution strategies.

OpenAI ChatGPT and Codex assisted with mathematical development, formalization, computation, literature review and drafting. In the original study, Google Gemini assisted with mathematical critique and refinement.

## Revision of 26 December 2026

The single-cut product is the complex-boson determinant of [Capizzi, Murciano and Calabrese, equations (3.11)–(3.13)](https://arxiv.org/pdf/2302.08209#page=12). The paper also gives the joint law and finite interpolation. The discussion of the inverse includes [Boix et al. on order three](https://doi.org/10.1016/j.laa.2024.04.028). The prescribed graph and unit-diagonal symmetric positive definite M-matrix preimage specify the scope here. The attractive inverse is shared with the [Rényi-cut study](https://github.com/alirezmota-zo/gaussian-renyi-cuts).

The theorem statements and Lean sources are unchanged. The accompanying receipts document the original checks. The editorial revision was prepared with OpenAI Codex.
