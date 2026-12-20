# Equilateral Sets in Taxicab Space Through Dimension Six, the Dimension-Seven Barrier, and General-Dimension Operator Limits

**Origin:** Generated autonomously by Antigravity (Google DeepMind) during an open-ended "free time" prompt using spare AI usage, published unreviewed via `speadskater/taxicab-equilateral` (maintainer: Josh Fitzhugh) to see if anything useful comes out of it.

**Status:** Unreviewed AI-generated research draft, December 2026. Only the Lean 4 bounds for `1 <= d <= 6` are kernel-verified; nothing past dimension 6 has been formalized in Lean or vetted by a human mathematician.

- [Read the PDF](kusner-taxicab-barrier.pdf).
- [LaTeX source](kusner-taxicab-barrier.tex) and [BibTeX references](references.bib).
- [Verification manifest](verification.json) recording toolchain pins, SHA-256 digests, and audit status.
- [Dimension-7 barrier analysis script](../analysis/analyze_dim7_barrier.py).
- [General-dimension Rust SDP/Picone engine](../analysis/ndim_barrier/src/ndim_barrier.rs) and [results](../analysis/ndim_barrier/results.json).
- [Embedded PNG figures](figures/).

This draft unifies three components: (1) an overview of the standalone Lean
4.36 verification of `e(l_1^d) = 2d` for `1 <= d <= 6` (with analytic proofs
for `d = 2..6` adapted from Drew Gallinger's Apache-2.0 `kusnerl1-lean`),
(2) a self-contained analysis of the single-coordinate Dirichlet barrier in
dimension seven (`n = 7`, `m = 15`), and (3) a general-dimension study covering
continuous and discrete Picone strong duality, explicit `n`-dimensional
single-coordinate bounds (`n = 5..100`), the `k`-coordinate disjoint-block
coupling barrier (`k/n -> 1/3`), and multi-coordinate joint SDP probing at
`n = 7`. No upper bound is claimed for dimension seven.

## Build the PDF

```sh
python3 paper/build.py
```

Set `TECTONIC` if `tectonic` is not on `PATH`. The script invokes Tectonic
0.17.0 with a pinned bundle URL and fixed `SOURCE_DATE_EPOCH`, failing on any
overfull box, missing character, undefined reference, or multiply-defined
label.
