# Spatial numerical ranges on $\ell_p^n$

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25173372.svg)](https://doi.org/10.5281/zenodo.25173372)

Author: Dmitry Serikov (dmitry.serikoff@gmail.com) · Repository: https://github.com/dimaq12/lp-spatial-numerical-range-lean · Zenodo DOI: [10.5281/zenodo.25173372](https://doi.org/10.5281/zenodo.25173372) (all versions: [10.5281/zenodo.25173371](https://doi.org/10.5281/zenodo.25173371))

Lean 4 formalisation accompanying the paper
[*Spatial numerical ranges and finite-dimensional Crouzeix-type constants on $\ell_p^n$*](paper/lp_spatial_numerical_range.pdf).

Let $1 < p < \infty$, $T \in \mathcal L(\ell_p^n)$, and $J(x) = (x_j |x_j|^{p-2})$ the duality map
for $\|x\|_p = 1$. The spatial numerical range is
$W(T) = \{\langle Tx, J(x) \rangle : \|x\|_p = 1\}$, with $\langle x, y \rangle = \sum_j x_j \overline{y_j}$.
We answer the question after Remark 2.9 of M\"uller and Tomilov: $W(T)$ is star-shaped for every
$T \in \mathcal L(\ell_p^2)$, with an explicit star-centre. For larger $n$, $W(T)$ is convex when the
support digraph of $T$ is an oriented forest, and star-shaped in several further cases (bipartite
$d_0 I + H$, oriented cut vertices). The constants $\mathcal C^W_{n,p}$ are finite in every
dimension. Concerning Question 4.18, with $\alpha_p = |1/p - 1/2|$: for the truncated shift $S_n$, $n \ge 2$,
$\mathcal C^W(S_n) \le (\cos\frac{\pi}{n+1})^{-(n-1)} n^{\alpha_p} = (1 + O(n^{-1})) n^{\alpha_p}$, which
improves the constant $e$ of Proposition 4.16 to $1$; for complex weighted shifts the bound is
$e\, n^{\alpha_p}$; and the upper-triangular all-ones matrices $U_n$ have $\mathcal C^W(U_n) = O_p(1)$.

## Main results

| Result | Lean declaration |
|---|---|
| $W(T)$ star-shaped on $\ell_p^2$ | `LpSpatialNumericalRange.spatialRange_star_shaped` |
| explicit star-centre | `LpSpatialNumericalRange.star_center_rStar` |
| convexity for oriented forests | `TreeGraphStarShaped.convex_spatialRangeN_of_forest` |
| bipartite case | `BipartiteAndTridiagonalStarShaped.starConvex_of_isBipartite` |
| cut vertices | `AcyclicStarShaped.starConvex_spatialRangeN_of_cut` |
| finiteness of $\mathcal C^W_{n,p}$ | `LpSpatialRangeAllDimComplete.crouzeix_spatialRange_lp_finite_all_dim` |
| truncated shift ($n \ge 2$), constant $(\cos\frac{\pi}{n+1})^{-(n-1)}$ | `TruncatedShiftAsymptoticOne.truncShift_hasWBoundFor_cos` |
| $(\cos\frac{\pi}{n+1})^{-(n-1)} \to 1$ | `TruncatedShiftAsymptoticOne.tendsto_cos_inv_pow_one` |
| $n^{-\alpha_p}\mathcal C^W(S_n) \to 1$ | `TruncatedShiftTaperedChirpLowerBound.tendsto_truncShift_crouzeix_ratio_one` |
| complex weighted shifts, $e\, n^{\alpha_p}$ | `ComplexShiftSharpEulerBound.complexWeightedShift_growth_two_sided_euler` |
| direct sums of normal blocks and permuted affine complex shifts, $e\, n^{\alpha_p}$ | `LpDirectSumSharpEulerClosure.blockDiagonal'_normal_or_complexShift_euler` |
| matrices in Jordan normal form, $e\, n^{\alpha_p}$ | `LpDirectSumSharpEulerClosure.jordanMatrix_euler` |
| bidiagonal matrices ($n \ge 2$, windows of positive length) | `BidiagonalLpGrowth.bidiag_growth_two_sided_pos_window` |
| Crouzeix's inequality with constant $2$ on Hilbert spaces (Lorist–Schwenninger, Jin) | `CrouzeixSharpTwo.crouzeix_two_bound_hilbert` |
| nonnegative weighted shifts: constant $2e\, n^{\alpha_p}$ from the Hilbert constant $2$ | `CrouzeixSharpTwo.weightedShift_hasWBoundFor_two` |
| $U_n$, uniform bound | `ComplexShiftAndUpperOnesComplete.upperOnes_hasWBoundFor_uniform` |

All names are in the namespace `OperatorTheoryNotes`; the first component is the module. The
appendix of the paper lists the declaration for each formalised statement; the lower bound for
$\mathcal C^W(S_n)$ and the limit $n^{-\alpha_p}\mathcal C^W(S_n)\to1$ are formalised in
`TruncatedShiftTaperedChirpLowerBound` (reduction to the $\ell^1$ problem of Beller and Newman and a
quadratic-phase polynomial with a Gaussian taper). Finiteness of $\mathcal C^W_{n,p}$
(`LpSpatialRangeAllDimComplete`, via `BoundarySemisimplicityAndAlgebraRange`) uses
`spatialNumericalRange` of operators on `WithLp p (Fin n → ℂ)`; the star-shapedness results and the
quantitative bounds use `spatialRangeN` on `Matrix (Fin n) (Fin n) ℂ`. The passage to
$\operatorname{conv} W_p(S_n)$ and $V(S_n)$ and the rate $1 - O(N^{-1/8})$ are proved analytically in
the paper.

## Building

The library uses Lean `leanprover/lean4:v4.36.0` and Mathlib (`v4.36.0`, pinned in `lake-manifest.json`).

```
lake exe cache get && lake build
```

The axiom audit prints the axioms of every public theorem and definition of the library:

```
lake env lean AxiomAudit.lean
```

All 1755 entries depend at most on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no use of `native_decide` (`Lean.ofReduceBool`).

## Contents

| Path | Description |
|---|---|
| `OperatorTheoryNotes/` | Lean 4 library, 40 modules (namespace `OperatorTheoryNotes`) |
| `OperatorTheoryNotes.lean` | root file importing all modules |
| `AxiomAudit.lean` | `#print axioms` for every public declaration |
| `paper/lp_spatial_numerical_range.tex`, `.pdf` | the paper (with `lp_refs.bib`) |

The modules are the minimal set closed under `import` containing the modules cited in the
paper.

## License

Apache License 2.0, see `LICENSE`.
