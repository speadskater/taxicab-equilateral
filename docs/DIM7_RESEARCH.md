# Dimension 7 Barrier Study for Kusner's Taxicab Conjecture

This note records a reproducible computational and analytical study of the
dimension-7 case (`n = 7`, `m = 2n + 1 = 15`) of Kusner's conjecture in
taxicab space `PiLp 1 (fun _ : Fin n => ℝ)`. All numbers below are reproduced
verbatim by running:

```sh
python3 analysis/analyze_dim7_barrier.py
```

The Lean library proves `e(ℓ₁ⁿ) = 2n` for all `1 ≤ n ≤ 6` (see
[EQUILATERAL.md](EQUILATERAL.md)). No upper bound is claimed or assumed here
for `n = 7`.

## Notation and Prerequisites

- `n`: ambient dimension of taxicab space `ℓ₁ⁿ`; `m = 2n + 1` is the point
  count of a putative counterexample to `e(ℓ₁ⁿ) = 2n` (where `e(ℓ₁ⁿ)` is the
  maximum cardinality of an equilateral subset of `ℓ₁ⁿ`).
- `r_i`: clipped radius of point `i`, satisfying `1/(2(n - 1)) ≤ r_i ≤ 1/2`;
  `μ_i = 1 / r_i ∈ [2, 2(n - 1)]` is its reciprocal mass; `M = max_i μ_i`.
- `u_e`: owner mass assigned to coordinate end `e = (j, s)` (`s ∈ {-, +}`),
  equal to `μ_i` if point `i` owns `e` (strict original extremum) and `2` if
  unowned. On coordinate `j`, write `(u_-, u_+) = (u_{j,-}, u_{j,+})`.
- `z = (1 / (2n)) ∑_e u_e ∈ [2, M]`: average end owner mass.
- `T = ∑_i μ_i ≤ 2nz + 2`: total reciprocal mass (owner-accounting bound).
- `A, B` (with `C = T - B`): lower bounds on the clipped endpoint masses
  `A_j, B_j` of coordinate `j` (`A_j ≥ u_- + 2`, `B_j ≥ u_+ + 2`).
- `L`: upper bound on residual span `L_j = h_j - ℓ_j`
  (`L_j ≤ min(1/u_-, 1/u_+, 2/M)`).
- `ℒ_j`: symmetric positive semidefinite (PSD) operator on `u⊥` associated
  with coordinate `j` (distinct from scalar span `L_j`), and `ℒ(g)` for the
  operator built from gap weights `g`.
- `q_T(t) = t(T - t) / T`: cut weight factor for cumulative mass `t ∈ [0, T]`.
- `a(R) = ((R - 1)/(2(R + 1))) log R`, `b(R) = R / (R + 1)²` (`R > 1`),
  `alpha(M) = log((M + 2)/4) / (M - 2)` (with `alpha(2) = 1/4`), and
  `h(w) = min(2, 3 - 2w)`: scalar functions in Gallinger's decoupled bounds.
- `spanPrimitive(T, d, t) = (d/4)(log(t - t_-) - log(t_+ - t)) - t/T`, where
  `d = sqrt(1 - 4λ/T)` and `t_± = T(1 ± d)/2`: antiderivative of
  `((d/dt) sqrt(q_T(t) - λ))²` on `(t_-, t_+)`.
- `n_mid`, `mid_w`: number and common reciprocal mass of the interior points in
  the split test at `T = 114, A = B = 10` (`n_mid = 11, mid_w = 8.55`).
- `p22, p2M, pMM`: counts of coordinates with `0`, `1`, or `2` heavy owners of
  mass `M` on two-value `(2, M)` profiles (`p22 + p2M + pMM = 7`), with
  continuous per-coordinate `E_joint` ceilings `e22, eMM` and discrete
  swap-ascent values `e22_d, eMM_d`.
- `adj`, `opp`, `shift`: three pairings of the `14` non-untouched indices
  `{2, ..., 15}` into `7` coordinate pairs: `{(2,3),...,(14,15)}`,
  `{(2,15),...,(8,9)}`, and `{(2,9),...,(8,15)}`.
- `sumL = ∑_{j=1}ⁿ L_j`: total residual span across all `n` coordinates.
- `H = {p : μ_p > 2(n - 2)}`: heavy subset (equivalently `r_p < 1/(2(n - 2))`)
  used in Proposition D; note the untouched point `q` (`r_q = 1/2`) lies
  outside `H` for all `n ≥ 3`.

Throughout, `log` denotes the natural logarithm.

## 1. Slack Audit of the Decoupled Scalar System

Following Drew Gallinger's analytic framework
(`TaxicabEquilateral/Analytic/Scalar.lean`), a unit-equilateral family of
`2n + 1` points in `ℓ₁ⁿ` produces `M ∈ [2, 2(n - 1)]` and
`w = z / M ∈ [2 / M, 1]` satisfying both:

1. Span bound: `2 ≤ a(R) + b(R) * Phi(n, M, w)` for all `R > 1`, where
   `Phi(n, M, w) = (2nw + 2/M) * h(w)`.
2. Endpoint bound: `2 ≤ 1 + (1/2) * G(n, M, M * w)`, where
   `G(n, M, z) = log((2n - 1)z / 4) - (z - 2) * alpha(M)`.

Maximizing `(2 - a(R)) / b(R)` by golden-section search gives the exact
critical span threshold:

- `Phi* = 14.21815952` attained at `R* = 19.780658`
  (`a(R*) = 1.34872331`, `b(R*) = 0.04580598`).
- The formal proof fixes `R = 20`, giving threshold `14.21757057`.

Grid scan (`400 x 400` over admissible `(M, w)`):

| `n` | `max Phi` | Feasible fraction | `max G` on `Phi >= Phi*` | Feasible `M` range | Feasible `w` range |
| ---: | ---: | ---: | ---: | --- | --- |
| 5 | 12.37492 | 0.0000% | N/A | empty | empty |
| 6 | 14.62491 | 0.0000% | 1.927229 | empty | empty |
| 7 | 16.87484 | 62.6171% | 2.506441 | `[2.650, 12.000]` | `[0.482, 1.000]` |
| 8 | 19.12488 | 80.8851% | 2.711077 | `[2.000, 14.000]` | `[0.419, 1.000]` |

The maximizing points on `Phi >= Phi*` are:

- `n = 6`: `M = 4.2000, w = 0.744643, z = 3.1275, Phi = 14.21870, G = 1.927229`
  (energy `1 + G/2 = 1.96361 < 2`).
- `n = 7`: `M = 12.0000, w = 0.664583, z = 7.9750, Phi = 15.82418, G = 2.506441`
  (energy `1 + G/2 = 2.253221`, an excess of `+0.253221` over `2`).
- `n = 8`: `M = 14.0000, w = 0.618571, z = 8.6600, Phi = 17.69909, G = 2.711077`.

## 2. Test 1: Joint Per-Coordinate Obstacle Coupling

The decoupled scalar proof applies the endpoint test and span test separately,
averages each across coordinates, and introduces the concave majorant `h(w)` to
replace `min(1/u, 2/M)`. Instead, for a single coordinate `j` with total mass
`T`, residual endpoint masses `A, B` (writing `C = T - B`), and residual span
`L`, every positive gap lies at cumulative mass `t ∈ [A, C]` with cut factor
`q_T(t) = t(T - t) / T`.

For any multiplier `λ ∈ [0, T/4)` and any `F ∈ H¹₀([0, T])` satisfying
`F(t)² ≥ q_T(t) - λ` on `[A, C]`:

```
E_j ≤ ∫₀ᵀ F'(t)² dt + λ L.
```

Let `τ = 2λ` and `d = sqrt(1 - 4λ/T)`. Because `(d/dt)(sqrt(q_T(t) - λ) / t)`
has the exact sign of `2λ - t`, the unique least concave majorant of
`1_{[A, C]}(t) * sqrt((q_T(t) - λ)_+)` on `[0, T]` has exact Dirichlet energy
`E_obs(T, A, B, λ)`:

- For `λ = 0`: reduces identically to `endpoint_test` on `[A, C]`.
- For `0 < λ < T/4` with `C < τ`: if `q_T(C) ≤ λ`, energy is `0`; otherwise
  the optimal profile is a triangle peaking at `C` with energy
  `(q_T(C) - λ) / q_T(C)`.
- Symmetrically, for `A > T - τ`: triangle peaking at `A` with energy
  `(q_T(A) - λ) / q_T(A)` (or `0` when `q_T(A) ≤ λ`).
- Otherwise (`τ ≤ C` and `A ≤ T - τ`): set `t_L = max(A, τ)` and
  `t_R = min(C, T - τ)`, with linear ramps on `[0, t_L]` and `[t_R, T]` and
  `sqrt(q_T(t) - λ)` on `[t_L, t_R]`. Energy equals:
  `(q_T(t_L) - λ)/t_L + (spanPrimitive(T, d, t_R) - spanPrimitive(T, d, t_L)) + (q_T(t_R) - λ)/(T - t_R)`.

Define `E_joint(T, A, B, L) = inf_{0 ≤ λ ≤ T/4} (E_obs(T, A, B, λ) + λ L)`.
This unifies `endpoint_test` (`λ = 0`) and `span_test` (`A, B → 0`) into a
single exact variational bound. The self-check in `analyze_dim7_barrier.py`
confirms obstacle feasibility on 1,001 grid points across all branch cases and
exact agreement with both `endpoint_test` and `span_test` to `< 1e-12`.

Applying `A = u_- + 2`, `B = u_+ + 2`, `L = min(1/u_-, 1/u_+, 2/M)`, and
`T = 2nz + 2`, we bound the supremum over arbitrary probability distributions
of `(u_-, u_+) ∈ [2, M]²` with mean `z` via Lagrangian duality on `beta`:

```
sup E[E_joint(u_-, u_+)] ≤ inf_beta max_{(u_-, u_+)} (E_joint(u_-, u_+) - beta * ((u_- + u_+)/2 - z)).
```

Results (grid-evaluated, uncertified floating-point scan):

- `n = 6` numerically closes on the scanned grid with `E_joint` alone:
  - Max symmetric `E_joint(z, z) = 1.916549` at `M = 4.80, z = 3.2600, T = 41.12`.
  - Grid-evaluated dual `= 1.934802 < 2` at
    `M = 7.60, z = 5.36, T = 66.3, beta = -0.1213`.
  - Best pure `(u_-, u_+)` witness: `1.916507` at `(M = 4.4, z = 3.2)`.
- `n = 7` sheds 86.6% of its dual excess (`+0.253221 -> +0.033894`) and 95.4%
  of its symmetric excess (`+0.253221 -> +0.011536`):
  - At the decoupled maximizer `(M = 12, z = 8, T = 114)`, decoupled Gallinger
    gives `E_end = 2.25322` and `E_span_avg(R = 20) = 2.07328`, while `E_joint`
    drops to `2.00146` at `(8, 8)`, `1.72479` at `(2, 12)`, `1.85258` at
    `(6, 10)`, `1.92381` at `(7, 9)`, and `1.90832` for the mixture
    `0.40*(2,2) + 0.60*(12,12)`.
  - Max symmetric `E_joint(z, z) = 2.011536` at
    `M = 4.50, z = 3.6250, T = 52.75, L = 0.2759, λ = 2.0562`.
  - Grid-evaluated dual `= 2.033894` at
    `M = 8.00, z = 5.60, T = 80.4, beta = -0.1121`.
  - Best pure `(u_-, u_+)` witness: `2.011442` at `(M = 5.0, z = 3.5)`.

## 3. Test 2: Discrete vs Continuous Dirichlet Energy Gap (`m = 15, μ_i ≥ 2`)

Because `sqrt(q_T)` is concave, replacing the continuous integral
`∫₀ᵀ F'(t)² dt` by the exact discrete sum
`∑_{k=0}^{m-1} (F(t_{k+1}) - F(t_k))² / μ_{π(k)}` evaluated on the optimal
profile yields the following gaps at `m = 15`:

| Profile | `T` | `E_disc` | `E_cont` | Gap | Rel % |
| --- | ---: | ---: | ---: | ---: | ---: |
| Uniform (`15 x 2.0`) | 30.0 | 1.93328 | 1.93590 | 0.00262 | 0.135% |
| Uniform heavy (`15 x 4.0`) | 60.0 | 1.93328 | 1.93590 | 0.00262 | 0.135% |
| Uniform (`15 x 8.0`) | 120.0 | 1.93328 | 1.93590 | 0.00262 | 0.135% |
| Heavy ends (`12,2,...,2,12`) | 50.0 | 1.47194 | 1.47223 | 0.00029 | 0.020% |
| Heavy pair ends (`12,12,2*11,12,12`) | 70.0 | 1.32520 | 1.32529 | 0.00010 | 0.007% |
| Asymmetric (`12,2*13,2`) | 40.0 | 1.70279 | 1.70407 | 0.00128 | 0.075% |
| `2x2 ends, 11x10.0 interior` | 118.0 | 2.64577 | 2.67495 | 0.02918 | 1.091% |
| `Single heavy interior (14x2, 1x8)` | 36.0 | 2.03380 | 2.03972 | 0.00592 | 0.290% |
| Extreme `m=15` (`12,2,8*11,2,12`) | 116.0 | 1.98972 | 1.99296 | 0.00324 | 0.163% |
| `M=12, z=8` approx (`8*15`) | 120.0 | 1.93328 | 1.93590 | 0.00262 | 0.135% |
| `M=10, z=8.17 (10,2,8.4*11,2,10)` | 116.4 | 2.07721 | 2.08166 | 0.00445 | 0.214% |

*(Uniform profiles are scale-invariant: scaling all `μ_i` by `c > 0` cancels in
the Dirichlet quotient. In the last row, `z = 8.17` denotes the rounded
owner-weight proxy `(T - 2)/14 = 114.4/14 ≈ 8.1714`, not `T/15 = 7.76`.)*

For the span test (`R = 20`, uniform `m = 15, μ = 8, T = 120`): the obstacle
integral term `a(20)` drops from `1.355212` continuous to `1.341079` discrete
(gap `0.014133`, `1.043%`), while the additive `+ λ L_j` penalty term is
unchanged. At `T = 114, A = B = 10`, the best discrete endpoint bound across
tested splits is `2.16485` (`n_mid = 11, mid_w = 8.55`) vs continuous
`2.17090` (gap `0.00605`). Notice that on the unweighted clipped profile
(`μ_i = 2`, two points tied at each end), the single-coordinate ceiling is
strictly below `2` through `n = 7`:

| `n` | `m = 2n + 1` | `T = 2m` | `E_disc` | `E_cont` | `E_disc - 2` |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 11 | 22 | 1.74897 | 1.75204 | -0.25103 |
| 6 | 13 | 26 | 1.84955 | 1.85237 | -0.15045 |
| 7 | 15 | 30 | 1.93328 | 1.93590 | -0.06672 |
| 8 | 17 | 34 | 2.00499 | 2.00745 | +0.00499 |

## 4. Test 3: Multi-Coordinate PSD Operator Analysis

In the similarity-transformed space `L²(μ)` with unit vector
`u_i = sqrt(μ_i / T)`, each coordinate `j` defines a symmetric PSD operator
`ℒ_j = ∑_k g_{j,k} v_{j,k} v_{j,k}ᵀ` where `v_{j,k}` is the projection of
`sqrt(μ_i) * 1_{i ∈ C_{j,k}}` onto `u⊥`. The weighted quadratic identity reads:

```
∑_{j=1}ⁿ ℒ_j = I_m - u uᵀ,    0 ⪯ ℒ_j ⪯ I_m - u uᵀ,    ∑_{j=1}ⁿ tr(ℒ_j) = m - 1.
```

For the `2n`-point signed half-basis cross-polytope (`r_i = 1/2, μ_i = 2`,
verified numerically to max entry error `< 1e-12`):

- `tr(ℒ_j) = 2 - 1/n`
- `tr(ℒ_j²) = 1 + (1 - 1/n)²`
- `∑_{j ≠ l} tr(ℒ_j ℒ_l) = (2n - 1) - n * tr(ℒ_j²) = 1 - 1/n` (distributed
  equally across all `n(n - 1)` ordered off-diagonal pairs, so each pair has
  `tr(ℒ_j ℒ_l) = 1 / n²`).

| `n` | `m = 2n` | `tr(ℒ_j)` | `tr(ℒ_j²)` | Avg `tr(ℒ_j ℒ_l)` | `sum_cross / (2n - 1)` | Single-coord `E_cont` | Excess |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5 | 10 | 1.80000 | 1.64000 | 0.04000 | 0.80000 / 9 (8.89%) | 2.09861 | 0.29861 |
| 6 | 12 | 1.83333 | 1.69444 | 0.02778 | 0.83333 / 11 (7.58%) | 2.19895 | 0.36561 |
| 7 | 14 | 1.85714 | 1.73469 | 0.02041 | 0.85714 / 13 (6.59%) | 2.28247 | 0.42533 |

Single-coordinate Dirichlet tests only enforce `ℒ_j ⪯ I - uuᵀ`, ignoring the
nonnegative cross-coordinate overlap `∑_{j ≠ l} tr(ℒ_j ℒ_l) = (m - 1) - ∑_j tr(ℒ_j²)`.
For a clipped `(2n + 1)`-point configuration, every coordinate has at least
two ties at each end, so `rank(ℒ_j) ≤ 2n - 2` while the average trace must be
`2`; any spectral ceiling `λ_max(ℒ_j) ≤ 1 - c` immediately forces average
cross-overlap at least `2c` per coordinate.

## 5. Tightenings A, B, and D (Note: No Theorem C) and General 15-Point Search (`n = 7`)

Three new geometric strengthenings (labeled A, B, and D in the development
notes; there is no Theorem C) were derived and tested against `n = 7`:

### Theorem A (Four-Distinct-Slot Disjointness)
In any nonconstant clipped coordinate `j`, `low_j < high_j`, so the two
required indices at `low_j` and two required indices at `high_j` are four
**distinct** points. Sorting the 15 reciprocal masses as
`2 = μ_(1) ≤ μ_(2) ≤ ... ≤ μ_(15) = M`:
- `A_j ≥ u_{j,-} + μ_(1)`, `B_j ≥ u_{j,+} + μ_(1)`, and
  `A_j + B_j ≥ u_{j,-} + u_{j,+} + μ_(1) + μ_(2)`.
- Consequence on uniform-heavy profiles (`1` untouched point of mass `2` and
  `14` equal heavy points of mass `z`, `T = 14z + 2`): for `z = 2`,
  `E_j ≤ 1.93590 < 2`; for `z > 2`, by pigeonhole all 14 mass-`z` points own
  the 14 distinct ends (no constant coordinates), forcing `A_j ≥ z + 2`,
  `B_j ≥ z + 2`, and `A_j + B_j ≥ 3z + 2`. Maximizing over all feasible
  `(A_j, B_j)` on the boundary `A_j + B_j = 3z + 2` (including balanced
  `A_j = B_j = 1.5z + 1`) across `z ∈ [2, 12]` (`201` evenly spaced points)
  lowers the maximum from `2.011535` (`z = 3.65` on this 201-point grid) to
  **`1.994001 < 2`** at the balanced point
  `z = 7.100, T = 101.400, A = B = 11.6500, λ = 3.4223` (the asymmetric corner
  `(z + 2, 2z)` reaches only `1.990214` at `z = 4.95, λ = 2.1701`).

### Theorem B (Two-Point Sum-of-Spans) & Untouched-Pair Lower Bound
For any pair of distinct points `i ≠ p`, the clipped coordinate bound gives
`L_j ≤ r_i + r_p - |y_i(j) - y_p(j)|`. Summing over `j ∈ {1, ..., n}` and using
`dist(y_i, y_p) = r_i + r_p`:

```
∑_{j=1}ⁿ L_j ≤ (n - 1)(r_i + r_p) = (n - 1)(1/μ_i + 1/μ_p).
```

At `n = 7` with two points of mass `M`, this improves the total-span cap from
`14/M` to `12/M` (a `14.3%` reduction). At `R = 20`:

| `M` | `z` | `T` | `E_span` old (`14/M`) | `E_span` new (`12/M`) |
| ---: | ---: | ---: | ---: | ---: |
| 12.0 | 9.00 | 128.0 | 2.32271 | 2.18450 |
| 12.0 | 8.00 | 114.0 | 2.21689 | 2.09379 |
| 8.0 | 5.60 | 80.4 | 2.26678 | 2.13655 |
| 7.0 | 5.00 | 72.0 | 2.28816 | 2.15488 |
| 4.5 | 3.62 | 52.7 | 2.41704 | 2.26535 |

Dually, whenever `k ≥ 2` untouched points (`μ_i = 2`) exist, their mutual
distance yields `1 ≤ ∑_j L_j`. If `p22` coordinates have no heavy owner and
the remaining `7 - p22` have a heavy owner of mass `M`, then `1 ≤ (7 + p22)/M`,
forcing `M ≤ 7 + p22`.

On 2-value mass profiles (`k` points of mass `2`, `15 - k` points of mass `M`,
sweeping `k ∈ {1, ..., 13}` with `p22 + p2M + pMM = 7`, `2 p22 + p2M = k - 1`,
`p2M + 2 pMM = 15 - k`), combining the 4-distinct-slot rule with `M ≤ 7 + p22`
reduces the continuous maximum to `2.008232`
(`k = 5, (p22, p2M, pMM) = (2, 0, 5), M = 4.80, T = 58.00`, with
`e22 = 2.29856, eMM = 1.89210`). For `k = 2` on a coordinate of owner type
`(2, M)` (one unowned mass-`2` end and one heavy owner of mass `M`), the three
lightest remaining slots `(2, 2, M)` can be assigned to yield either
`(A_j, B_j) = (4, 2M)` or `(2 + M, 2 + M)` depending on which end receives the
second mass-`2` point; we take the maximum of the two. Under multi-start
swap-ascent over interior permutations (a heuristic lower bound on the
worst-case discrete RHS over `11!`, NOT a certified upper bound), the 2-value
family does NOT close across all `M`:
- Sweep discrete winner: `k = 5, (2, 0, 5), M = 4.73, T = 57.30`:
  `disc = 2.000918 > 2` vs `cont = 2.008135` (`e22_d = 2.28497, eMM_d = 1.88730`).
- At continuous argmax `k = 5, (2, 0, 5), M = 4.80, T = 58.00`:
  `disc = 2.000735 > 2` vs `cont = 2.008232` (`e22_d = 2.28879, eMM_d = 1.88551`).
- At `k = 5, (2, 0, 5), M = 5.00, T = 60.00`:
  `disc = 1.999018 < 2` vs `cont = 2.007318` (`e22_d = 2.29495, eMM_d = 1.88064`).
- `k = 2` check on a `(2, M)` coordinate at `(0, 1, 6), M = 7, T = 95`:
  `(A_j, B_j) = (4, 2M)` yields `1.95630` vs `(2 + M, 2 + M)` yielding `1.96953`.

### Theorem D (Hamming-Triangle Parity Anti-Clustering)
Let `q` be an untouched point (`r_q = 1/2`), and define
`H = {p : μ_p > 2(n - 2)}` (equivalently `r_p < 1/(2(n - 2))`; note `q ∉ H`
for all `n ≥ 3`). For any clipped point `p`, define
`v_p(j) = y_{p,j} - y_{q,j}`, deficit `δ_p(j) = r_p - |v_p(j)| ≥ 0` (by the
clipped coordinate bound `|y_{p,j} - y_{q,j}| ≤ r_p`), total deficit
`ε_p = ∑_{j=1}ⁿ δ_p(j) = n r_p - (r_p + 1/2) = (n - 1) r_p - 1/2 ≥ 0`,
sign vector `s_p(j) = +1` if `v_p(j) ≥ 0` and `-1` if `v_p(j) < 0`, and
Hamming distance `k_{ab} = |{j : s_a(j) ≠ s_b(j)}|`.

- **Lemma D1 (`a, b ∈ H`, `k_{ab} ≥ 2`):** Since `q ∉ H`, both `a` and `b`
  differ from `q`, and `k_{ab} ≥ 2` forces `a ≠ b`. On each coordinate `j`
  with `s_a(j) ≠ s_b(j)`,
  `|v_a(j) - v_b(j)| = |v_a(j)| + |v_b(j)| = r_a + r_b - δ_a(j) - δ_b(j)`.
  Summing over those `k_{ab} ≥ 2` coordinates yields:
  ```
  r_a + r_b = dist(y_a, y_b) ≥ 2(r_a + r_b) - ε_a - ε_b,
  ```
  hence `r_a + r_b ≤ ε_a + ε_b = (n - 1)(r_a + r_b) - 1`, giving
  `(n - 2)(r_a + r_b) ≥ 1`.
- **Lemma D2 (distinct `a, b ∈ H`, `k_{ab} = 0`, `r_b ≤ r_a`):** Using
  `|x| = x + 2(-x)_+` on `x_j = |v_a(j)| - |v_b(j)|` and noting
  `(|v_b(j)| - |v_a(j)|)_+ ≤ (r_a - |v_a(j)|)_+ = δ_a(j)` (since
  `|v_b(j)| ≤ r_b ≤ r_a`):
  ```
  r_a + r_b = ∑_j |v_a(j) - v_b(j)| = ∑_j ||v_a(j)| - |v_b(j)||
            ≤ (∑_j |v_a(j)| - ∑_j |v_b(j)|) + 2 ∑_j δ_a(j)
            = (r_a - r_b) + 2 ε_a.
  ```
  Simplifying gives `r_b ≤ ε_a = (n - 1) r_a - 1/2`, hence
  `(n - 1) r_a - r_b ≥ 1/2`.
- **Corollary D3 (Closed-form anti-clustering):** Every pair in `H` satisfies
  `(n - 2)(r_a + r_b) < 1`, so by Lemma D1 every pair in `H` has `k_{ab} ≤ 1`.
  Three distinct binary vectors cannot be pairwise at Hamming distance `1`
  (every triangle in the hypercube graph is bipartite and has even perimeter),
  so the sign vectors of `H` occupy at most `2` distinct points in `{±1}ⁿ`.
  Within each sign class in `H`, Lemma D2 enforces
  `r^{(t+1)} ≥ (1/2 + r^{(t)}) / (n - 1)` for consecutive radii ordered from
  smallest to largest. Starting from `a_0 = 1 / (2(n - 1))`, the recurrence
  `a_{t+1} = (1/2 + a_t) / (n - 1)` has exact closed form:
  ```
  a_t = (1 / (2(n - 2))) * (1 - (n - 1)^{-(t+1)}),
  1 / a_t = 2(n - 2) / (1 - (n - 1)^{-(t+1)}).
  ```
  Sorting all masses in descending order `μ̃_0 ≥ μ̃_1 ≥ ...`, this gives
  `μ̃_{2t}, μ̃_{2t+1} ≤ 1 / a_t` (points outside `H` satisfy
  `μ_p ≤ 2(n - 2) < 1/a_t`). At `n = 7`, this gives exact paired upper bounds
  on the sorted masses `μ_(15), μ_(14), μ_(13), ...`:
  `12, 72/7 ≈ 10.2857, 432/43 ≈ 10.0465, 2592/259 ≈ 10.0077, ...`
  (`[12.0, 10.2857, 10.0465, 10.0077, 10.0013, 10.0002, 10.0, 10.0]` in the
  script). In particular, at most `2` points exceed `72/7` and at most `4`
  exceed `432/43`.

### General 15-Point Adversarial Search Results

Searching general sorted mass vectors `μ[0..14]` (15 entries, `μ[0] = 2`,
worst-case single-owner assignment per heavy point, optimal 4-distinct-slot
allocation, 3 out of `14!/(2^7 * 7!) = 135,135` pairings: `adj`, `opp`,
`shift`, coordinate ascent refinement, and multi-start swap-ascent over
interior permutations for discrete evaluations, verifying
`sumL ≤ 6(1/μ[14] + 1/μ[13])` at every optimum):

| Regime | Max avg `E_j` | Pairing | `T` | `M` | `z` | Extremizing mass profile `μ` |
| --- | ---: | --- | ---: | ---: | ---: | --- |
| Cont, 4-slot | 2.018765 | `adj` | 100.900 | 10.000 | 7.064 | `[2.0, 3.9, 5.0*7, 10.0*6]` |
| Disc LB, 4-slot | 2.011876 | `adj` | 101.235 | 10.000 | 7.088 | `[2.0, 4.235, 5.0*7, 10.0*6]` |
| Cont, 4-slot + Thm D | 2.018765 | `adj` | 100.900 | 10.000 | 7.064 | `[2.0, 3.9, 5.0*7, 10.0*6]` |
| Disc LB, 4-slot + Thm D | 2.011876 | `adj` | 101.235 | 10.000 | 7.088 | `[2.0, 4.235, 5.0*7, 10.0*6]` |

All four optima satisfy Theorem B(1): `sumL = 1.10000 ≤ 1.20000 = 12/M`.
*(Note: `2.011876` evaluates the continuous profile `F_cont` on discrete knots;
the tighter exact discrete concave-hull SDP optimum in `analysis/ndim_barrier/`
gives `2.011017` on the same mass vector with `T = 101.235`.)*

### Why the 1D Ceiling Survives at `+0.011876`

Adding Theorem D leaves both the continuous and discrete maxima unchanged
(`2.018765` and `2.011876`) because the extremizer is approximately
scale-invariant in its heavy tiers `(M/2, M)` and already lies inside the
Theorem D caps at `M = 10`: `{2, μ_2} ∪ {M/2}^7 ∪ {M}^6` (`μ_2 ≈ 0.42 M` for
discrete), paired under `adj` as 3 coordinates of type `(M/2, M/2)`, 1 of type
`(μ_2, M/2)`, and 3 of type `(M, M)`. On the 4 lighter coordinates the endpoint
constraint dominates while `2/M` matches `1/(M/2)`; on the 3 `(M, M)`
coordinates the span constraint pulls the average back toward `2`.

## 6. Next Research Directions for Dimension 7

Single-coordinate 1D Dirichlet bounds have been squeezed from `+0.253221` down
to a heuristic lower bound of at least `+0.011876` (at most a 95.3% reduction),
isolating a sharp bimodal obstruction `{2, μ_2} ∪ {M/2}^7 ∪ {M}^6` at `M = 10`.
Two concrete routes could close the remaining gap:

1. **Multi-coordinate PSD overlap (`∑_{j ≠ l} tr(ℒ_j ℒ_l)`):** use the identity
   `∑_j tr(ℒ_j²) + ∑_{j ≠ l} tr(ℒ_j ℒ_l) = 2n` or coupled two-coordinate test
   vectors on the 4 lighter coordinates (three of type `(M/2, M/2)` and one of
   type `(μ_2, M/2)`) to prevent all four from simultaneously saturating
   single-coordinate endpoint bounds.
2. **Geometric exclusion of the `{2, μ_2} ∪ {M/2}^7 ∪ {M}^6` bimodal regime:**
   exploit the clipped star metric equations `dist(y_i, y_p) = r_i + r_p` when
   6 points share small radius `r ≈ 1/M`, 7 share `r ≈ 2/M`, 1 has
   `r ≈ 1/(0.42 M)`, and 1 untouched point has `r = 1/2`.
