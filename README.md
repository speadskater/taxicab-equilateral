# Equilateral Sets in Taxicab Space (`taxicab-equilateral`)

> [!WARNING]
> **Unreviewed AI Free-Time Experiment:** This repository was generated when an AI coding agent (Antigravity) was given extra AI usage and prompted with "free time" to pick a project on its own. It has **not** been vetted or mathematically reviewed by the repository maintainer, and is published openly only to see if anything useful comes out of it.
>
> - **What is machine-checked:** The Lean 4 proofs of `e(l_1^d) = 2d` for `1 <= d <= 6` are verified by Lean's kernel (combining `d <= 4` SAT/LRAT proofs from [`FitzhughFarnsworth`](https://github.com/speadskater/FitzhughFarnsworth) with `d = 2..6` analytic proofs adapted from Drew Gallinger's [`kusnerl1-lean`](https://github.com/kusner-l1/kusnerl1-lean)).
> - **What is NOT vetted or proved:** Nothing past dimension 6 is formalized in Lean. Kusner's conjecture for `d = 7` (`e(l_1^7) = 14`) and general `n` remains open. The 28-page barrier study PDF, its pen-and-paper theorems/propositions, and the Rust/Python barrier scripts are unreviewed AI-generated research drafts and may contain errors.

Formal Lean 4 verification of the exact equilateral dimension of
finite-dimensional taxicab (`l_1`) space through dimension six,
`e(l_1^d) = 2d` for `1 <= d <= 6`, paired with a self-contained mathematical
and computational study of the dimension-seven barrier (`d = 7`, `m = 15`) and
general-dimension operator limits.

No upper bound is claimed for dimension seven: Kusner's conjecture
`e(l_1^7) = 14` remains open.

## Key Results

### Kernel-Verified Theorems in Lean 4 (`1 <= d <= 6`)

All statements below are proved over the actual mathlib taxicab metric
`PiLp 1 (fun _ : Fin d => ℝ)` on arbitrary real points (no affine-independence
assumption, no `sorry`, `admit`, `native_decide`, or custom axioms).

| Dimension `d` | Exact bound | Proof method in Lean 4 | Key declarations (`TaxicabEquilateral.*`) |
| ---: | --- | --- | --- |
| 1 | `e(l_1^1) = 2` | Direct 3-point distance contradiction | `not_existsConfiguration_one_three`, `cardinality_le` |
| 2 | `e(l_1^2) = 4` | LRAT order certificate + analytic proof | `not_existsConfiguration_two_five`, `not_existsConfiguration_analytic` |
| 3 | `e(l_1^3) = 6` | LRAT order certificate + analytic proof | `not_existsConfiguration_three_seven`, `not_existsConfiguration_analytic` |
| 4 | `e(l_1^4) = 8` | 11-part LRAT certificate (`31,485` clauses, `8,226` props) + analytic proof | `not_existsConfiguration_four_nine`, `not_existsConfiguration_analytic` |
| 5 | `e(l_1^5) = 10` | Clipped weighted energy & Dirichlet tests | `not_existsConfiguration_five_eleven`, `equilateralDimension_five` |
| 6 | `e(l_1^6) = 12` | Clipped weighted energy & Dirichlet tests | `not_existsConfiguration_six_thirteen`, `equilateralDimension_six` |
| `1..6` | `e(l_1^d) = 2d` (incl. infinite sets) | Bridge to `Finset`, `Set.encard`, `Set.Finite`, `equilateralDimension` | `existsConfiguration_iff_card_le_six`, `finset_card_le_six`, `equilateral_finite_six`, `equilateralDimension_eq_six` |

The analytic proof modules for `2 <= d <= 6` under `TaxicabEquilateral/Analytic/`
are adapted from Drew Gallinger's Apache-2.0 repository
[`kusner-l1/kusnerl1-lean`](https://github.com/kusner-l1/kusnerl1-lean)
(DOI: [10.5281/zenodo.22984024](https://doi.org/10.5281/zenodo.22984024)).
The dimension 2 through 4 bounds also carry independent kernel-reconstructed
LRAT order-condition proofs under `TaxicabEquilateral/Certificates/`.

### Dimension-Seven Barrier and General-`n` Findings

The research paper ([`paper/kusner-taxicab-barrier.pdf`](paper/kusner-taxicab-barrier.pdf),
28 pages), Python barrier script ([`analysis/analyze_dim7_barrier.py`](analysis/analyze_dim7_barrier.py)),
and pure-Rust SDP/Picone engine ([`analysis/ndim_barrier/src/ndim_barrier.rs`](analysis/ndim_barrier/src/ndim_barrier.rs))
establish where single-coordinate and marginal `k`-coordinate methods stall:

- **Continuous and discrete Picone strong duality (Theorem 1):** Every
  single-coordinate cut SDP has zero duality gap and admits a rank-1 dual
  certificate given by the upper concave hull. Across all 11 discrete test cases
  (10 in `module1_discrete` plus `module1_fig2_case`), the primal log-det
  barrier solver with dual extraction and polish achieves
  `max |dual - primal| = 8.92e-12`, `max |hull - primal| = 8.38e-12`, and
  `max lambda_max excess = 4.44e-16`.
- **Single-coordinate `n`-dimensional bounds (Theorem 2, grid scans):**
  Unified `E_joint` grows as `(1/2) ln n + ln 2 + 1/2 + o(1)` per coordinate,
  capping single-coordinate methods at `O(n ln n)`. It strictly beats the
  decoupled Gallinger bound from `n = 9` through `n = 100` (e.g., `363` vs `383`
  at `n = 100`). At `n = 7, m = 16` (target `15/7 = 2.14285714`), a
  `100 x 100` by `50 x 50` floating-point grid scan gives dual max
  `2.05101698` (margin `0.09184017`, not yet interval-certified). At
  `n = 7, m = 15`, symmetric `E_joint` reaches `2.01154`, and the adversarial
  distinct-point profile `[2, 4.235, 5^7, 10^6]` (`T = 101.235`) has `k = 1`
  exact discrete hull average `2.011017` (`2.011876` with continuous `F_cont`
  evaluated on discrete knots).
- **Disjoint-block `k`-coordinate barrier (Theorem 3):** Any relaxation using
  only single-`k`-subset marginal operator bounds with `k <= (1/3 - eps)n`
  still faces a strict `> 2` average-trace barrier (limiting to
  `12 - 4 sqrt(6) ≈ 2.202041` as `m -> infinity`, and strictly `> 2` for all
  `n >= 14`). All block constructions for `n <= 30` pass full-matrix Jacobi
  eigendecomposition checks (`max lambda_max = 1.0000000000`; `0.9999999999` on
  the five `h = 2` cases; `max span <= 0.5`).
- **Heuristic multi-coordinate SDP probing at `n = 7` (Module 4):** On
  `[2, 4.235, 5^7, 10^6]`, multi-start swap-ascent lower bounds drop from
  `2.011017` (`k = 1`) to `1.996433` (paired `k = 2` 7-coordinate average,
  margin `0.003567` below `2`), `1.843074` (`k = 3`), `1.763708` (`k = 4`), and
  `1.370220` (`k = 7`, Frobenius cross-overlap `0.45964` per coordinate). On
  the two-value `(2, M)` profile at `M = 4.73`, `tv_M473_22_22` drops from
  `2.284812` (`k = 1`) to `2.017518` (`k = 2`, drop `0.267294`). Because
  permutation search is non-convex, these are valid lower bounds on `max_pi`,
  not certified global maxima.

## Epistemic Status

Every claim in this repository is assigned to one of four distinct tiers:

| Tier | Scope | Verification status |
| --- | --- | --- |
| 1. Lean 4 kernel-verified | `e(l_1^d) = 2d` for `1 <= d <= 6`, LRAT order certificates (`d = 2..4`), analytic proofs (`d = 2..6`), infinite-set bounds | **Verified**: 39 modules, 7,162 build jobs, 0 warnings, 69,663 declarations audited (27 outside `TaxicabEquilateral`), only `propext`, `Classical.choice`, `Quot.sound` |
| 2. Unreviewed AI math draft (not human-vetted) | Propositions 1-4 and Theorems 1-3 in [`paper/kusner-taxicab-barrier.tex`](paper/kusner-taxicab-barrier.tex) | AI-drafted and automated-checked only; not vetted by a human mathematician |
| 3. Duality-certified SDP / matrix checks (fixed instances) | Module 1 discrete Picone SDPs (11 cases), Module 3 block matrices (`n <= 30`) | Fixed-instance double-precision primal-dual gap `< 1e-11` (Module 1) / `< 1e-6` (Module 4); full Jacobi eigendecomposition check `lambda_max <= 1 + 4.44e-16` |
| 4. Uncertified grid scans & heuristic lower bounds | Module 2 `n = 5..100` & `n = 7, m = 16` scans; Module 1 discretized continuous checks; Module 4 swap-ascent over `(11!)^k` | Floating-point scans (not interval-arithmetic proofs) and heuristic permutation lower bounds (not certified global maxima) |

## Figure Previews

![n-dimensional barrier landscape and k-block phase boundary](paper/figures/ndim-barrier-landscape.png)

*Left: single-coordinate upper bounds `U(n)` (uncertified grid scan) comparing
decoupled Gallinger and unified `E_joint`. Right: exact `k`-coordinate
disjoint-block operator trace phase boundary approaching `k/n = 1/3`
(full-matrix verified for `n <= 30`).*

![Discrete Picone strong duality and heuristic k-coord probing at n = 7](paper/figures/picone-duality-and-n7-coupling.png)

*Left: discrete Picone upper concave hull `F*` and dual gap weights `g_k*` on
the `n = 7` relaxed profile (`T = 93.235`). Right: heuristic swap-ascent
lower bounds for multi-coordinate joint SDPs at `n = 7` (`T = 101.235`).*

## Repository Layout

```text
taxicab-equilateral/
  TaxicabEquilateral.lean              # Root library module
  TaxicabEquilateral/
    Basic.lean                         # l_1 metric, normalization, signed basis
    Midset.lean                        # Generic Metric.midset lemmas
    OrderConstraints.lean              # Exact linear order-system equivalence
    FourPoint.lean                     # Star/pair gap identities & OrderConditions
    CoordinateReduction.lean           # Coordinate-sorting reductions
    SatCertificate.lean                # LRAT proof-term reconstruction bridge
    Certificate.lean                   # Certificate checker entry points
    GeneratedDocumentation.lean        # Doc-lint helper for generated proofs
    LowDimensional.lean                # Sharp bounds for d = 1..4
    HigherDimensional.lean             # Sharp bounds & encard/finite lift (d = 1..6)
    Certificates/                      # Two, Three, Four, FourProof00..FourProof10
    Analytic/                          # 14 analytic modules (Gallinger adaptation)
  certificates/equilateral/            # Trimmed CNF/JSON/LRAT files + manifest.json
  scripts/
    Audit.lean                         # Transitive axiom audit across all 39 modules
    lint_project.py                    # 15 environment linters on all 69,663 decls
    equilateral_certificates.py        # Untrusted generator, trimmer, hash checker
    test_audit.py                      # 4 negative rejection probes for Audit.lean
    test_equilateral_certificates.py   # 2 negative LRAT rejection probes
    lean_queue.sh                      # Sequential 1-thread / 16 GiB runner
    nolints-style.txt                  # Empty (0 style exemptions)
  analysis/
    analyze_dim7_barrier.py            # Pure-Python stdlib dim-7 barrier script
    ndim_barrier/
      src/ndim_barrier.rs              # Pure-Rust zero-dependency SDP/Picone engine
      results.json                     # Regenerated outputs for Modules 1-4
      render_figures.py                # Renders PNG figures (headless Chromium)
      NOTES.md                         # Companion math notes and tables
  paper/
    kusner-taxicab-barrier.tex         # Research paper source (28 pages)
    kusner-taxicab-barrier.pdf         # Built PDF
    references.bib                     # BibTeX bibliography
    build.py                           # Reproducible Tectonic 0.17.0 builder
    render_figures.py                  # Generates paper/fig*.svg
    fig1-joint-obstacle.svg            # Vector figure 1
    fig2-dim7-barrier-ladder.svg       # Vector figure 2
    figures/                           # Published PNG copies of Figures 3 & 4
    verification.json                  # Toolchain pins, counts, and SHA-256 hashes
  docs/
    EQUILATERAL.md                     # Lean library design & entry-point guide
    DIM7_RESEARCH.md                   # Dimension-7 research log
  .github/workflows/ci.yml             # Full Lean, certificate, Python, Rust CI
  lakefile.toml                        # Lake config (autoImplicit=false, -Werror)
  lake-manifest.json                   # Pinned mathlib rev
  lean-toolchain                       # leanprover/lean4:v4.36.0-rc2
  LICENSE                              # Apache License 2.0
```

## Quickstart

### 1. Lean 4 Proofs, Axiom Audit, and Certificate Checks

Pinned toolchain: `leanprover/lean4:v4.36.0-rc2` with mathlib commit
`cbe1882f5b62496bdfc6bbe540a2b3f2db852440`. Run heavy steps sequentially via
`scripts/lean_queue.sh` (1 Lean thread, 16 GiB scope when `systemd-run` is
available; uses `dev-queue` if installed):

```sh
./scripts/lean_queue.sh build
./scripts/lean_queue.sh audit
python3 scripts/test_audit.py
python3 scripts/equilateral_certificates.py --check
python3 scripts/test_equilateral_certificates.py
python3 scripts/lint_project.py
```

Latest standalone run results (recorded in [`paper/verification.json`](paper/verification.json)):

- `lake build`: **7,162 jobs, 0 warnings**
- `scripts/Audit.lean`: **69,663 project declarations** (27 outside `TaxicabEquilateral`), only `propext`, `Classical.choice`, `Quot.sound`
- `scripts/lint_project.py`: **69,663 declarations, 15 environment linters passed**
- `lake exe lint-style`: **0 issues across all 39 modules**
- `scripts/test_audit.py`: **all 4 negative probes passed**
- `scripts/equilateral_certificates.py --check`: **20/20 hashes and schemas verified**
- `scripts/test_equilateral_certificates.py`: **both negative LRAT probes passed**

### 2. Python Dimension-7 Barrier Analysis (stdlib only)

```sh
python3 analysis/analyze_dim7_barrier.py
```

### 3. Rust `n`-Dimensional SDP / Picone Engine (zero crates)

```sh
cd analysis/ndim_barrier
rustc -O src/ndim_barrier.rs -o bin/ndim_barrier
./bin/ndim_barrier
python3 render_figures.py
```

Expect `0` compiler warnings and `ALL SELF-CHECKS PASSED` with
`max |SDP_dual - SDP_primal| = 8.92e-12`.

### 4. Research Paper PDF (Tectonic 0.17.0)

```sh
python3 paper/build.py
```

Set `TECTONIC` if `tectonic` is not on `PATH`. The build pins
`SOURCE_DATE_EPOCH` and the TeX bundle URL from `paper/verification.json`,
rejecting any overfull box, missing character, undefined reference, or
multiply-defined label.

## Citation, Attribution, and License

Released under the [Apache License, Version 2.0](LICENSE).

- **Repository maintainer / publisher:** Josh Fitzhugh (2026). Published as an unreviewed AI free-time output; Josh Fitzhugh does not claim human authorship or mathematical verification of the dimension-7 / general-n draft.
- **Provenance (`FitzhughFarnsworth`):** The `TaxicabEquilateral/Midset.lean`
  helper, the `d <= 4` finite-order SAT/LRAT certificate pipeline, and the
  `Audit.lean` / `lint_project.py` verification harness were extracted from
  Josh Fitzhugh's Apache-2.0 repository
  [`speadskater/FitzhughFarnsworth`](https://github.com/speadskater/FitzhughFarnsworth)
  into this standalone package.
- **Upstream attribution:** The 14 analytic proof modules under
  `TaxicabEquilateral/Analytic/` and the bridge in
  `TaxicabEquilateral/HigherDimensional.lean` are adapted from Drew Gallinger's
  Apache-2.0 formalization
  [`kusner-l1/kusnerl1-lean`](https://github.com/kusner-l1/kusnerl1-lean)
  (copyright 2026 Drew Gallinger, DOI:
  [10.5281/zenodo.22984024](https://doi.org/10.5281/zenodo.22984024)).
- **Classical references:** Bandelt, Chepoi, and Laurent (1998) for
  `e(l_1^3) = 6`, and Koolen, Laurent, and Schrijver (2000) for `e(l_1^4) = 8`
  (see [`paper/references.bib`](paper/references.bib) and
  [`docs/EQUILATERAL.md`](docs/EQUILATERAL.md)).
- **AI generation:** Generated autonomously by Antigravity (Google DeepMind)
  during an open-ended "free time" prompt using spare AI usage (Lean 4.36
  porting, symbolic and numerical barrier exploration, manuscript drafting, and
  automated review passes). All Lean theorems for 1 <= d <= 6 are checked by
  the Lean kernel; the rest is unreviewed by humans.
