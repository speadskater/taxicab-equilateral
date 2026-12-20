# Equilateral sets in finite-dimensional taxicab geometry

This standalone Lean 4 library formalizes finite and arbitrary equilateral sets
in the standard metric on `PiLp 1 (fun _ : Fin d => ℝ)`. The norm exponent is
always **one**; `d` is the dimension. Configurations are arbitrary real points
and need not be affinely independent. Their common distance is strictly
positive.

The verified finite-cardinality classification through dimension six is

```
ExistsConfiguration d m ↔ m ≤ 2 * d      (1 ≤ d ≤ 6),
equilateralDimension d = 2 * d           (1 ≤ d ≤ 6).
```

In particular, `equilateralDimension 5 = 10` and `equilateralDimension 6 = 12`.
The signed coordinate vectors give the lower bound in every positive dimension.
Normalization rescales the common distance to one and preserves distinctness.
The one-dimensional upper bound follows directly from the three distance
equations. Dimensions two through four have kernel-reconstructed finite order
certificates via `LowDimensional.lean`. Dimensions two through six (including
`d = 5` and `d = 6`) are proved analytically in `TaxicabEquilateral/Analytic/`
and bridged in `TaxicabEquilateral/HigherDimensional.lean`, adapted from Drew
Gallinger's Apache-2.0 formalization
[`kusnerl1-lean`](https://github.com/kusner-l1/kusnerl1-lean) accompanying the
preprint [Kusner's Conjecture in ℓ₁⁵ and ℓ₁⁶](https://doi.org/10.5281/zenodo.22984024).

The `Midset.lean` helper, low-dimensional (`d <= 4`) SAT/LRAT certificate
pipeline, and `Audit.lean` / `lint_project.py` verification harness were
extracted from Josh Fitzhugh's Apache-2.0 repository
[`FitzhughFarnsworth`](https://github.com/speadskater/FitzhughFarnsworth) into
this standalone package.

## Mathematical scope and sources

The cardinality bounds in dimensions three and four are established results:

- H.-J. Bandelt, V. Chepoi, M. Laurent, [Embedding into Rectilinear Spaces](https://pageperso.lis-lab.fr/~victor.chepoi/rectilinear.pdf),
  *Discrete & Computational Geometry* 19 (1998), 595-604.
- J. Koolen, M. Laurent, A. Schrijver, [Equilateral Dimension of the Rectilinear Space](https://ir.cwi.nl/pub/1171/1171D.pdf),
  *Designs, Codes and Cryptography* 21 (2000), 149-164. Proposition 2 relates
  configurations to weighted nested cuts; Theorem 9 proves a stronger
  four-dimensional cut-family statement implying the cardinality bound.

The Lean scope here is the sharp cardinality bound. The certificates give a
separate finite proof using order conditions. The source papers' full structural
classifications and other numbered results are outside this library's scope.
No novelty claim is made for the reduction or the known bounds.

## Proof structure

`TaxicabEquilateral/Midset.lean` provides generic `Metric.midset` lemmas
identifying the equidistance loci of singleton sets in every dimension.

`TaxicabEquilateral/Basic.lean` ties the coordinate formulas to mathlib's actual
metric, proves positive-distance normalization and injectivity, and constructs
the signed coordinate vectors.

`TaxicabEquilateral/OrderConstraints.lean` proves an exact equivalence between
metric configurations and a family of linear systems. Each coordinate has a
permutation of the point labels. Monotonicity in that order selects the sign of
every coordinate difference. Non-strict ordering retains all coordinate ties.
Sorting relabels the entire configuration; it does not apply an ambient
rotation.

`TaxicabEquilateral/FourPoint.lean` proves the necessary finite conditions. For
four scalar coordinates, `starGap` measures the gap isolating one coordinate
from the other three, and `pairGap` measures the gap separating two pairs. Both
are nonnegative. Two exact absolute-value identities show that an equilateral
configuration has:

- equal sums of the four singleton gaps across coordinates;
- equal sums of the three pair gaps across coordinates.

A sum of nonnegative gaps is positive exactly when some coordinate gap is
positive. This yields matching strict-separation predicates. Strict comparisons
also satisfy asymmetry, transitivity, and negative transitivity; neither
comparison holds when coordinates tie. Different point labels differ in some
coordinate. `OrderConditions` combines these necessary properties with sorting
the first coordinate.

`TaxicabEquilateral/Certificates/` proves that these conditions are inconsistent
for five points in dimension two, seven points in dimension three, and nine
points in dimension four. `TaxicabEquilateral/LowDimensional.lean` transfers
those results to the metric configurations, then to arbitrary finite
cardinalities and positive common distances.

## Certificates and trust

The Python generator and CaDiCaL are untrusted. The generator describes strict
comparisons, Boolean gates, and the source of each CNF clause. The Lean importer
proves every input clause from `OrderConditions`. It then uses mathlib's
`Mathlib.Tactic.Sat.FromLRAT` proof-term reconstruction for each LRAT step.
Intermediate clauses are named theorems, and the four-dimensional certificate
is divided into 11 segment modules (`FourProof00` through `FourProof10`) to keep
individual checks within the RAM cap.

All mathematical results are checked by the Lean kernel. There is no
`native_decide`, compiler-trust axiom, assumed SAT result, or mathematical axiom
specific to this project. The project audit includes generated auxiliaries by
module ownership and imports all 39 modules explicitly.

The checked artifacts are in `certificates/equilateral/`. `manifest.json`
records their SHA-256 hashes (with `four.json`'s `refutation` constant pointing
to `TaxicabEquilateral.Certificates.four.step_74999`). The freshness command
also checks that the retained CNF clauses belong to the geometric schema
produced by the generator.

## Verification status

The standalone library build passed with 7,162 jobs and zero warnings. The axiom
audit (`scripts/Audit.lean`) checked 69,663 project declarations (including 27
outside the `TaxicabEquilateral` namespace), allowing only `propext`,
`Classical.choice`, and `Quot.sound`. Declaration linting
(`scripts/lint_project.py`) checked all 69,663 project declarations with 15
environment linters, and `lake exe lint-style` passed with zero issues across
all 39 modules. Certificate hash and geometric input schema checks
(`scripts/equilateral_certificates.py --check`) passed.

The certificate rejection suite (`scripts/test_equilateral_certificates.py`)
rejected both a missing refutation and an invalid LRAT propagation step. The
audit control suite (`scripts/test_audit.py`) rejected a public unapproved
axiom, incomplete private-declaration coverage, an unused private axiom, and an
unfinished private proof. Heavy checks ran sequentially with one Lean thread.

## Entry points

All names below are in `TaxicabEquilateral` (with generic midset lemmas in
`Metric` and `IsometryEquiv`):

| Statement | Declaration |
| --- | --- |
| Standard metric as a coordinate sum | `dist_eq_sum` |
| Positive common distance implies distinct points | `IsEquilateral.injective` |
| Rescale to unit distance | `IsEquilateral.normalize` |
| Signed coordinate vectors in every dimension | `signedBasis_equilateral`, `existsConfiguration_two_mul` |
| Exact order-system reformulation | `existsConfiguration_iff_orderFeasible` |
| Necessary four-point conditions | `IsEquilateral.orderConditions` |
| Sharp upper bound for `1 ≤ d ≤ 4` | `cardinality_le`, `finset_card_le` |
| Exact finite existence classification (`1 ≤ d ≤ 4`) | `existsConfiguration_iff_card_le` |
| Ten equilateral points in taxicab dimension five | `existsConfiguration_five_ten` |
| At most eight points when a five-dimensional family has a constant coordinate | `five_cardinality_le_of_constant_coordinate` |
| Eleven-point target as linear feasibility | `five_eleven_iff_orderFeasible` |
| Analytic exclusion for `2 ≤ d ≤ 6` | `not_existsConfiguration_analytic` |
| No eleven points in dimension five | `not_existsConfiguration_five_eleven` |
| No thirteen points in dimension six | `not_existsConfiguration_six_thirteen` |
| Twelve points in dimension six | `existsConfiguration_six_twelve` |
| Sharp upper bound for `1 ≤ d ≤ 6` | `cardinality_le_six`, `finset_card_le_six` |
| Exact finite existence classification (`1 ≤ d ≤ 6`) | `existsConfiguration_iff_card_le_six` |
| Arbitrary (possibly infinite) equilateral set bound (`1 ≤ d ≤ 6`) | `equilateral_encard_le_six`, `equilateral_finite_six` |
| Exact equilateral dimension (`1 ≤ d ≤ 6`) | `equilateralDimension_eq_six` |
| `e(ℓ₁⁵) = 10` | `equilateralDimension_five` |
| `e(ℓ₁⁶) = 12` | `equilateralDimension_six` |

## Reproduction

Run heavy commands sequentially via `./scripts/lean_queue.sh` (which runs with
one Lean thread and a 16 GiB memory cap when `systemd-run` is available, and
delegates to `dev-queue` if present on `PATH`):

```sh
./scripts/lean_queue.sh build
./scripts/lean_queue.sh audit
python3 scripts/test_audit.py
python3 scripts/equilateral_certificates.py --check
python3 scripts/test_equilateral_certificates.py
python3 scripts/lint_project.py
```

The build reads the committed certificates and does not require rerunning a
solver. A fresh exploratory instance can be generated and solved with:

```sh
./scripts/lean_queue.sh run -- python3 scripts/equilateral_certificates.py \
  --emit 4 9 .cache/equilateral-four --solve --timeout 120
python3 scripts/equilateral_certificates.py \
  --trim .cache/equilateral-four .cache/equilateral-four-trimmed
```

CaDiCaL is supplied by the pinned Lean toolchain. Regeneration can produce a
different valid LRAT proof depending on solver options. Changes to committed
certificates require rebuilding the corresponding Lean modules and refreshing
the manifest after verification.

## Verified dimensions five and six, and the dimension-seven frontier

Dimensions five and six are fully verified in Lean against the pinned Lean
`v4.36.0-rc2` / mathlib revision (`cbe1882f5b62496bdfc6bbe540a2b3f2db852440`),
with no `sorry`, `admit`, `native_decide`, custom axioms, or `maxHeartbeats`
overrides. The 14 modules under `TaxicabEquilateral/Analytic/` adapt Drew
Gallinger's Apache-2.0 formalization (`kusnerl1-lean`, copyright 2026 Drew
Gallinger) directly to `Space` and `IsEquilateral`, while
`TaxicabEquilateral/HigherDimensional.lean` bridges the analytic exclusions to
`ExistsConfiguration`, `finset_card_le_six`, `IsEquilateralSet`,
`equilateral_encard_le_six`, `equilateral_finite_six`, and
`equilateralDimension`.

The active research frontier is dimension seven (`e(ℓ₁⁷) = 14`, excluding 15
points). See [DIM7_RESEARCH.md](DIM7_RESEARCH.md) and
`analysis/analyze_dim7_barrier.py` for a quantitative barrier analysis. The
original order-system framework (`TaxicabEquilateral/OrderConstraints.lean`,
`scripts/equilateral_certificates.py`) remains available for independent
combinatorial checks in dimension five and higher.
