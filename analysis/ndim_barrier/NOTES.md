# n-Dimensional Barrier Study for Kusner's Taxicab Conjecture

A self-contained mathematical and computational study of the general-$n$
barrier separating single-coordinate and $k$-coordinate operator relaxations from
Kusner's conjecture $e(\ell_1^n) = 2n$. All code, outputs, and figures live
inside `analysis/ndim_barrier/`.

Reproduce everything from scratch (from inside `analysis/ndim_barrier/`):

```sh
rustc -O src/ndim_barrier.rs -o bin/ndim_barrier
./bin/ndim_barrier
python3 render_figures.py
```

(Or from the repository root, pass `analysis/ndim_barrier` as the first
argument to `./analysis/ndim_barrier/bin/ndim_barrier analysis/ndim_barrier`.)

Companion artifacts:

- Engine: [src/ndim_barrier.rs](src/ndim_barrier.rs) (pure Rust, zero external crates)
- Data: [results.json](results.json)
- Figure 1: `ndim-barrier-landscape.png` (2400x1440)
- Figure 2: `picone-duality-and-n7-coupling.png` (2400x1404)

## Module Overview

- **Module 1 (Section 1):** Discrete single-coordinate SDP vs. Picone concave-hull verification (11 cases: 10 in `module1_discrete` plus `n7_bimodal_L02_4235_5` in `module1_fig2_case`) and 4 continuous Picone measure checks.
- **Module 2 (Section 2):** Uncertified floating-point grid scans of `E_joint` vs. Gallinger for `n = 5..100` and the fine `(M, z)` scan for `n = 7, m = 16`.
- **Module 3 (Section 3):** Disjoint-block `k`-coordinate SDP, asymptotic `k/n -> 1/3` phase table, and explicit full-matrix Jacobi eigendecomposition checks for `n <= 30`.
- **Module 4 (Section 4):** Heuristic multi-start swap-ascent probing of multi-coordinate joint SDPs at `n = 7` (`[2, 4.235, 5^7, 10^6]`) and 2-coordinate `(2, M)` coupling checks.

## Epistemic Status Legend

Throughout this note, results are separated cleanly into four tiers:

1. **Proved theorem (algebraic):** Holds universally for all parameters shown.
2. **Duality-certified SDP value (fixed instance):** Primal log-det barrier SDP
   with dual extraction and polish yielding a strictly dual-feasible certificate
   $(X, \lambda)$ satisfying $0 \le \text{dual} - \text{primal} < 10^{-11}$
   (Module 1) or $< 10^{-6}$ (Module 4).
3. **Uncertified floating-point grid scan:** Dense discrete scans over $(M, z)$ and
   $(u_-, u_+)$ (Module 2, including $n = 7, m = 16$). Not interval-arithmetic proofs.
4. **Heuristic permutation lower bound:** Multi-start swap-ascent over coordinate
   orderings (Module 4, $k \ge 2$). Provides valid lower bounds on
   $\max_\pi (1/k) \sum_j \operatorname{tr}(\mathcal{L}_j)$, not certified global maxima over
   $(11!)^k$.

---

## 1. Theorem 1: Continuous and Discrete Picone Strong Duality

For a clipped metric on $m$ points with reciprocal masses $\mu_0, \dots, \mu_{m-1} \ge 2$,
total mass $T = \sum_i \mu_i$, cumulative masses $t_0 = 0, t_k = \sum_{i < k} \mu_i$,
and cut factor $q_T(t) = t(T - t)/T$, project each cut indicator onto $u^\perp$
where $u_i = \sqrt{\mu_i / T}$:
$$v_{k, i} = \sqrt{\mu_i}\,\bigl(\mathbf{1}_{i < k} - t_k / T\bigr), \qquad \|v_k\|_2^2 = q_T(t_k).$$

Consider the single-coordinate SDP over active interior cuts $k \in \{2, \dots, m - 2\}$
(since clipping ties at least two points at each coordinate extreme) with span cap $L > 0$:

- **Primal:** $\max_{g \ge 0} \sum_{k=2}^{m-2} q_T(t_k) g_k$ subject to
  $\mathcal{L}(g) = \sum_k g_k v_k v_k^\top \preceq I_{m-1}$ and $\sum_k g_k \le L$.
- **Dual:** $\min_{X \succeq 0,\, \lambda \ge 0} \operatorname{tr}(X) + \lambda L$
  subject to $v_k^\top X v_k + \lambda \ge q_T(t_k)$ for all $k \in \{2, \dots, m - 2\}$.

### Proof of Discrete Zero Duality Gap

Restrict $X$ to rank 1: write $X = w w^\top$ with $w \perp u$, and define the
antiderivative $F_0 = 0$, $F_k = \sum_{i < k} \sqrt{\mu_i}\, w_i$, $F_m = 0$.
Then:

- $\operatorname{tr}(w w^\top) = \|w\|_2^2 = \sum_{i=0}^{m-1} (F_{i+1} - F_i)^2 / \mu_i$,
- $v_k^\top w = F_k$, so the dual constraint becomes $F_k^2 \ge (q_T(t_k) - \lambda)_+$
  for $k = 2, \dots, m - 2$ (with $F_0 = F_1 = F_{m-1} = F_m = 0$ allowed since no
  gap occurs inside tied endpoint pairs).

For fixed $\lambda \in [0, T/4]$, the unique Dirichlet-energy minimizer subject to
$F_k \ge \phi_k := \sqrt{(q_T(t_k) - \lambda)_+}$ (with $\phi_0 = \phi_1 = \phi_{m-1} = \phi_m = 0$)
is the **upper concave hull** $F^*(\lambda)$ of $\{(t_k, \phi_k)\}_{k=0}^m$, because
Dirichlet energy is strictly convex and any strictly sub-concave point lowers its
energy when raised onto the secant line. Define the discrete Picone weights:
$$g_k(\lambda) = \frac{1}{F_k^*}\left(\frac{F_k^* - F_{k-1}^*}{\mu_{k-1}} - \frac{F_{k+1}^* - F_k^*}{\mu_k}\right) \ge 0 \quad (\text{nonzero only at active hull vertices}).$$

For any test vector $S$ with $S_0 = S_m = 0$, write $r_k = S_k / F_k^*$ (where
$F_k^* > 0$). Expanding on every interval $i = 0, \dots, m - 1$ gives the exact
discrete Picone identity:
$$\frac{(S_{i+1} - S_i)^2}{\mu_i} - \frac{F_{i+1}^* - F_i^*}{\mu_i}\!\left(\frac{S_{i+1}^2}{F_{i+1}^*} - \frac{S_i^2}{F_i^*}\right) = \frac{F_i^* F_{i+1}^* (r_{i+1} - r_i)^2}{\mu_i} \ge 0.$$
Summing over $i$ and telescoping yields
$\sum_i (S_{i+1} - S_i)^2 / \mu_i \ge \sum_k g_k(\lambda) S_k^2$, i.e.
$\mathcal{L}(g(\lambda)) \preceq I_{m-1}$, with equality achieved at $S = F^*$. Moreover,
at every active hull vertex $k$ with $g_k > 0$, we have $(F_k^*)^2 = q_T(t_k) - \lambda$, so:
$$\operatorname{tr}(\mathcal{L}(g(\lambda))) = \sum_k g_k(\lambda) q_T(t_k) = E_{\mathrm{obs}}^{\mathrm{disc}}(\lambda) + \lambda \sum_k g_k(\lambda).$$
By the dual formulation $D(\lambda) = \min_{X \succeq 0}\{\operatorname{tr}(X) : v_k^\top X v_k + \lambda \ge q_T(t_k)\} = \max_{g \ge 0,\, \mathcal{L}(g) \preceq I} \sum_k g_k (q_T(t_k) - \lambda)$, which agrees pointwise with $E_{\mathrm{obs}}^{\mathrm{disc}}(\lambda)$, the function $\lambda \mapsto E_{\mathrm{obs}}^{\mathrm{disc}}(\lambda)$ is convex and $-\sum_k g_k(\lambda)$ lies in its subdifferential. At the minimizer $\lambda^*$ of $E_{\mathrm{obs}}^{\mathrm{disc}}(\lambda) + \lambda L$:
- If $\lambda^* = 0$, take $g^* = g(0^+)$; optimality implies $\sum_k g_k(0^+) \le L$, so primal feasibility and complementary slackness $\lambda^*(L - \sum_k g_k^*) = 0$ hold directly.
- If $\lambda^* > 0$, the subdifferential of $E_{\mathrm{obs}}^{\mathrm{disc}}$ at $\lambda^*$ is $[-\sum_k g_k(\lambda^{*-}), -\sum_k g_k(\lambda^{*+})]$ and contains $-L$. Taking the corresponding convex combination $g^*$ of left/right limits $g(\lambda^{*-})$ and $g(\lambda^{*+})$ (or placing mass $L$ on the peak cut(s) in the degenerate case $E_{\mathrm{obs}}^{\mathrm{disc}}(\lambda^*) = 0$) preserves $\mathcal{L}(g^*) \preceq I_{m-1}$ by convexity and satisfies $\sum_k g_k^* = L$.

In both cases we achieve:
$$\operatorname{tr}(\mathcal{L}(g^*)) = E_{\mathrm{obs}}^{\mathrm{disc}}(\lambda^*) + \lambda^* L = \text{Rank-1 Dual} \ge \text{General-Rank SDP Dual} \ge \text{SDP Primal}.$$
Thus **all inequalities are equalities**: the single-coordinate SDP has exact zero
duality gap and always admits a rank-1 dual certificate.

### Continuous Version (Sturm-Liouville Picone Identity)

In the continuum limit on $[0, T]$ with obstacle $\phi_\lambda(t) = \sqrt{q_T(t) - \lambda}$
on $[t_L, t_R] \subseteq [A, T - B]$ and linear ramps on $[0, t_L]$ and $[t_R, T]$:
$$-\frac{\phi_\lambda''(t)}{\phi_\lambda(t)} = \frac{1 - 4\lambda/T}{4\,(q_T(t) - \lambda)^2} > 0,$$
with Dirac masses at active contact points $t_L$ and $t_R$ equal to the slope jumps
divided by $\phi_\lambda$. Hence the unified $E_{\mathrm{joint}}(T, A, B, L)$ bound
from the dimension-7 study is **not** a loose relaxation: it is the exact optimum of
the continuous single-coordinate operator constraint $0 \preceq \mathcal{L}_j \preceq I - uu^\top$
with zero duality gap.

### Numerical Verification (Module 1, All 11 Discrete Cases)

Pure-Rust primal log-det barrier SDP with Jacobi diagonal Hessian scaling,
cancellation-free Armijo line search, and dual extraction/polish via tight-eigenspace
certification (10 cases in `module1_discrete` plus `n7_bimodal_L02_4235_5` in
`module1_fig2_case`):

| Case | $m$ | $L$ | SDP Primal | SDP Dual | Gap | Concave Hull | $|$Hull $-$ Primal$|$ | $\lambda_{\max}$ | $E_{\mathrm{cont}}$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `uniform_m11` | 11 | 0.5000 | 1.7489723721 | 1.7489723721 | `8.84e-12` | 1.7489723721 | `2.00e-12` | 1.0000000000 | 1.752039 |
| `uniform_m13` | 13 | 0.5000 | 1.8495527405 | 1.8495527405 | `3.61e-12` | 1.8495527405 | `6.99e-13` | 1.0000000000 | 1.852374 |
| `uniform_m15` | 15 | 0.5000 | 1.9332787385 | 1.9332787385 | `4.12e-12` | 1.9332787385 | `6.98e-13` | 1.0000000000 | 1.935901 |
| `uniform_m17` | 17 | 0.5000 | 2.0049894553 | 2.0049894553 | `4.70e-12` | 2.0049894553 | `6.99e-13` | 1.0000000000 | 2.007452 |
| `uniform_m19` | 19 | 0.5000 | 2.0677012062 | 2.0677012062 | `5.28e-12` | 2.0677012062 | `6.93e-13` | 1.0000000000 | 2.070033 |
| `uniform_m21` | 21 | 0.5000 | 2.1234210373 | 2.1234210373 | `5.86e-12` | 2.1234210373 | `6.84e-13` | 1.0000000000 | 2.125646 |
| `heavy_ends_m15` | 15 | 0.0833 | 1.0400000000 | 1.0400000000 | `8.38e-12` | 1.0400000000 | `8.38e-12` | 1.0000000000 | 1.040412 |
| `asym_m15` | 15 | 0.0833 | 0.8333333333 | 0.8333333333 | `6.36e-12` | 0.8333333333 | `2.95e-12` | 0.8333333333 | 0.833333 |
| `n7_bimodal_L01_10_10` | 15 | 0.1000 | 1.7054879504 | 1.7054879504 | `3.95e-12` | 1.7054879504 | `2.10e-12` | 1.0000000000 | 1.711283 |
| `n7_bimodal_L02_5_5` | 15 | 0.2000 | 2.1598279587 | 2.1598279587 | `8.92e-12` | 2.1598279587 | `3.99e-12` | 1.0000000000 | 2.171111 |
| `n7_bimodal_L02_4235_5` | 15 | 0.2000 | 2.1571965991 | 2.1571965991 | `3.60e-12` | 2.1571965991 | `1.40e-12` | 1.0000000000 | 2.171663 |

*(Note: in the last three single-coordinate test cases, `2.0` is placed at both outer slots `0` and `14`, matching the continuous relaxation `A = 2 + u_-`, `B = 2 + u_+`; Module 4 below uses the exact distinct-point mass vector `[2.0, 4.235, 5^7, 10^6]` with `T = 101.235`.)*

Continuous Picone measure check (250 equal intervals; $\lambda_{\max}$ checked via
60-bin Jacobi eigendecomposition):

| Regime | $T$ | $A$ | $B$ | $L$ | $\lambda^*$ | $E_{\mathrm{joint}}$ | $\operatorname{tr}(\nu_{250})$ | $|$Diff$|$ | $\lambda_{\max, 60}$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `interior_arc` | 100 | 6 | 6 | 0.25 | 1.8332 | 2.34148025 | 2.34146613 | `1.41e-5` | 1.0000000000 |
| `active_left_end` | 100 | 12 | 4 | 0.08 | 9.4486 | 1.59822260 | 1.59823955 | `1.70e-5` | 1.0000000000 |
| `active_both_ends` | 100 | 12 | 12 | 0.05 | 18.0199 | 1.21165019 | 1.21167048 | `2.03e-5` | 1.0000000000 |
| `degenerate_triangle` | 100 | 12 | 72 | 0.02 | 20.1600 | 0.40320000 | 0.40320000 | `7.54e-14` | 0.4032000000 |

---

## 2. Theorem 2: Explicit n-Dimensional Single-Coordinate Bounds

For $m = 2n + s$ ($s \ge 1$) unit-equilateral points in $\ell_1^n$, the owner-accounting
inequality yields $T \le 2nz + 2s$, while the identity $\sum_{j=1}^n \mathcal{L}_j = I_m - uu^\top$
forces average coordinate trace $(m - 1)/n = 2 + (s - 1)/n$. Moreover, for $s \ge 2$,
at least $s \ge 2$ points remain untouched ($\mu_i = 2$), giving $\mathbb{E}_j[L_j] \ge 1/n$.

- **Generalized decoupled Gallinger:**
  $G(n, s, M, z) = \log\bigl(((2n - 1)z + 2(s - 1))/4\bigr) - (z - 2)\alpha(M)$ and
  $\Phi(n, s, M, w) = (2nw + 2s/M)\min(2, 3 - 2w)$.
- **Unified $E_{\mathrm{joint}}$ dual:** minimize over $\beta \in \mathbb{R}, \gamma \ge 0$, with $\gamma = 0$ when $s = 1$:
  $$\inf_{\beta,\,\gamma \ge 0} \max_{(u_-, u_+) \in [2, M]^2} \left(E_{\mathrm{joint}}(2nz + 2s,\, u_- + 2,\, u_+ + 2,\, L(u_-, u_+)) - \beta\Bigl(\frac{u_- + u_+}{2} - z\Bigr) + \gamma\Bigl(L(u_-, u_+) - \frac{1}{n}\Bigr)\right).$$

**Asymptotic barrier:** For $m = 2n + 1$, the symmetric uniform-mass ceiling grows as
$$E_{\mathrm{sym}}(n) = \frac{1}{2}\ln n + \ln 2 + \frac{1}{2} + o(1),$$
so every single-coordinate method (even a full non-rank-1 SDP) can at best prove
$e(\ell_1^n) \le (\frac{1}{2} + o(1))\, n \ln n$ and fails to achieve $O(n)$ by
$\Theta(\ln n)$ per coordinate.

### Numerical Grid Scan Results (Module 2, Uncertified Floating-Point Scans)

| $n$ | $M_{\mathrm{Gallinger}}$ | $M_{E_{\mathrm{joint}}}$ | $E_{\mathrm{sym}}(2n+1)$ | $(M, z)$ | $E_{\mathrm{dual}}(2n+1)$ | $E_{\mathrm{dual}}(\text{ruleout})$ | $M_{E_j}/(n \ln n)$ | $E_{\mathrm{sym}} - \text{asymp}$ |
| ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 5 | 10 | 10 | 1.80253 | (3.65, 2.91) | 1.81812 | 1.81812 | 1.2427 | $-0.1953$ |
| 6 | 12 | 12 | 1.91655 | (5.50, 3.27) | 1.93621 | 1.93621 | 1.1162 | $-0.1725$ |
| 7 | 15 | 15 | 2.01154 | (4.38, 3.63) | 2.03336 | 2.05068 | 1.1012 | $-0.1546$ |
| 8 | 18 | 18 | 2.09271 | (4.70, 3.99) | 2.11679 | 2.14460 | 1.0820 | $-0.1402$ |
| 9 | 21 | **20** | 2.16344 | (7.08, 4.35) | 2.18879 | 2.21160 | 1.0114 | $-0.1283$ |
| 10 | 24 | **23** | 2.22602 | (4.80, 4.70) | 2.25185 | 2.28190 | 0.9989 | $-0.1184$ |
| 11 | 27 | **26** | 2.28208 | (5.38, 5.04) | 2.30884 | 2.34368 | 0.9857 | $-0.1100$ |
| 12 | 30 | **29** | 2.33282 | (5.50, 5.37) | 2.36025 | 2.39874 | 0.9725 | $-0.1028$ |
| 14 | 36 | **35** | 2.42169 | (6.80, 6.02) | 2.44988 | 2.49366 | 0.9473 | $-0.0910$ |
| 16 | 43 | **42** | 2.49768 | (8.30, 6.65) | 2.52622 | 2.57965 | 0.9468 | $-0.0818$ |
| 20 | 56 | **55** | 2.62279 | (8.30, 7.83) | 2.65170 | 2.71221 | 0.9180 | $-0.0682$ |
| 25 | 73 | **71** | 2.74579 | (9.48, 9.19) | 2.77524 | 2.83863 | 0.8823 | $-0.0568$ |
| 30 | 91 | **89** | 2.84493 | (13.90, 10.48) | 2.87438 | 2.94580 | 0.8722 | $-0.0488$ |
| 40 | 127 | **125** | 2.99922 | (13.40, 12.83) | 3.02844 | 3.10895 | 0.8471 | $-0.0384$ |
| 50 | 166 | **162** | 3.11738 | (22.40, 15.00) | 3.14665 | 3.23264 | 0.8282 | $-0.0318$ |
| 75 | 269 | **260** | 3.32939 | (36.68, 19.77) | 3.35803 | 3.46272 | 0.8029 | $-0.0225$ |
| 100 | 383 | **363** | 3.47816 | (28.95, 23.90) | 3.50713 | 3.62430 | 0.7882 | $-0.0176$ |

- **Fine scan for $n = 7, m = 16$ ($s = 2$, target $15/7 = 2.14285714$):** across a
  $100 \times 100$ $(M, z)$ grid with $50 \times 50$ $(u_-, u_+)$ dual evaluation,
  $\max E_{\mathrm{dual}} = 2.05101698$ at $M = 7.0004, z = 4.6920$, leaving a
  **margin of `0.09184017`** below $15/7$. (This strongly points to a formally
  provable theorem $e(\ell_1^7) \le 15$, one above Kusner's 14, once certified with
  interval arithmetic or Lean.)
- From $n = 9$ through $n = 100$, $E_{\mathrm{joint}}$ strictly beats the decoupled
  Gallinger bound, saving 20 points at $n = 100$ (363 vs. 383).

---

## 3. Theorem 3: k-Coordinate Disjoint-Block Coupling Barrier

Suppose a relaxation only enforces a single-$k$-subset marginal operator constraint
$\sum_{j \in S} \mathcal{L}_j \preceq I_m - uu^\top$ for subsets $S$ of at most $k$
coordinates (without overlapping-subset coupling or metric/sign constraints; plus
equal-mass $\mu_i = 2$, two-point endpoint ties, and span cap $L_j \le 1/2$). Set
$m = 2n + 1$ and $h = \lfloor m / (2k) \rfloor \ge 2$.
Partition $2kh$ points into $k$ disjoint blocks $B_1, \dots, B_k$ of size $2h$
(placing $m - 2kh$ leftover points at $0$). In block $B_j$, assign symmetric
coordinates $-c_1, \dots, -c_h, +c_h, \dots, +c_1$ with $c_1 = c_2 \ge c_3 \ge \dots \ge c_h \ge 0$,
and $0$ outside $B_j$.

Because every cut in $B_j$ has indicator contained inside $B_j$ (or its complement),
on any zero-mean vector $z$ ($\sum_i z_i = 0$) the cross-terms between blocks vanish
identically: $z^\top (\sum_{j=1}^k \mathcal{L}_j) z = \sum_{j=1}^k 2 \sum_{\text{cuts in } j} g\, (\sum_{i \in C} z_i)^2$.
Writing $\tilde{g}_r = 2(c_r - c_{r+1})$ for $2 \le r < h$ and $\tilde{g}_h = 2 c_h$,
the exact condition $\sum_{j=1}^k \mathcal{L}_j \preceq I_m - uu^\top$ reduces to the single
$h \times h$ SDP:
$$\max_{\tilde{g}_2, \dots, \tilde{g}_h \ge 0} \sum_{r=2}^h \tilde{g}_r \cdot 2r\!\left(1 - \frac{r}{m}\right) \quad \text{s.t.} \quad \sum_{r=2}^h \tilde{g}_r w_r w_r^\top \preceq I_h \;\; (w_r = \mathbf{1}_{1..r}), \quad \sum_{r=2}^h \tilde{g}_r \le \frac{1}{2}.$$

### Exact Asymptotic Phase Boundary $k / n \to 1/3$

- **$h = 2$ ($k > \lfloor m / 6 \rfloor$):** only $\tilde{g}_2 \le 1/2$ is available,
  giving $\operatorname{tr}(\mathcal{L}_j) \le 4 \cdot \frac{1}{2}(1 - 2/m) = 2 - 4/m < 2$.
- **$h = 3$ ($k = \lfloor (2n + 1) / 6 \rfloor \sim n/3$):** as $m \to \infty$, the
  $3 \times 3$ matrix reduces on its rank-2 support to
  $\bigl[\begin{smallmatrix} 2(\tilde{g}_2 + \tilde{g}_3) & \sqrt{2}\,\tilde{g}_3 \\ \sqrt{2}\,\tilde{g}_3 & \tilde{g}_3 \end{smallmatrix}\bigr] \preceq I_2$,
  i.e., $2\tilde{g}_2 + 3\tilde{g}_3 - 2\tilde{g}_2 \tilde{g}_3 \le 1$ with $0 \le \tilde{g}_3 \le 1/3$.
  Maximizing $4\tilde{g}_2 + 6\tilde{g}_3$ gives the exact closed-form limit:
  $$\tilde{g}_3^* = 1 - \sqrt{\tfrac{2}{3}} \approx 0.183503, \qquad \tilde{g}_2^* = \tfrac{3}{2} - \sqrt{\tfrac{3}{2}} \approx 0.275255, \qquad \operatorname{tr}(\mathcal{L}_j) \longrightarrow 12 - 4\sqrt{6} \approx 2.202041 > 2,$$
  with $\tilde{g}_2^* + \tilde{g}_3^* \approx 0.458759 < 1/2$ (span cap strictly slack).

Therefore, **any single-$k$-subset marginal operator relaxation with
$k \le (1/3 - \varepsilon)n$ still faces a strict $> 2$ barrier**. Breaking Kusner's
conjecture asymptotically with single-subset marginal operator constraints alone
requires coupling at least $k \ge n/3$ coordinates simultaneously.

### Verified Block Matrices and Phase Table (Module 3)

Every block construction for $n \le 30$ was explicitly assembled as a full
$(m - 1) \times (m - 1)$ matrix $S_k = \sum_{j=1}^k \mathcal{L}_j$ and checked by Jacobi
eigendecomposition: **max $\lambda_{\max}(S_k) = 1.0000000000$**, max span $= 0.5$
(with $\lambda_{\max} = 0.9999999999$ on the five $h = 2$ cases at $n \le 30$, namely
$(k, n) \in \{(3, 7), (3, 8), (4, 8), (4, 9), (4, 10)\}$, within $10^{-10}$ of $1$).

| $n$ | $m = 2n + 1$ | $k_{\max}$ | $h$ | $k_{\max} / n$ | $\operatorname{tr}(k_{\max})$ | $\operatorname{tr}(k_{\max} + 1)$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 15 | 0 | N/A | 0.0000 | N/A | N/A |
| 10 | 21 | 2 | 5 | 0.2000 | 2.066211 | 1.943046 |
| 15 | 31 | 5 | 3 | 0.3333 | 2.025843 | 1.870968 |
| 20 | 41 | 6 | 3 | 0.3000 | 2.068546 | 1.902439 |
| 30 | 61 | 10 | 3 | 0.3333 | 2.112137 | 1.934426 |
| 50 | 101 | 16 | 3 | 0.3200 | 2.147658 | 1.960396 |
| 100 | 201 | 33 | 3 | 0.3300 | 2.174683 | 1.980100 |
| 200 | 401 | 66 | 3 | 0.3300 | 2.188320 | 1.990025 |
| 500 | 1001 | 166 | 3 | 0.3320 | 2.196543 | 1.996004 |

*(For $n = 7, m = 15$, uniform $\mu_i = 2$ already has $\operatorname{tr} = 1.93328 < 2.0$ at $k = 1$; only heavy bimodal profiles cross $2.0$.)*

---

## 4. Probing Past the k = 1 Wall at n = 7 (Module 4, Heuristic Search)

Take the exact $n = 7$ adversarial mass vector $\mu = [2.0, 4.235, 5.0^7, 10.0^6]$
($T = 101.235$) with its 7 owner-disjoint coordinate pairs covering indices $1..14$:
three `(10, 10)` coordinates ($L = 0.1$), three `(5, 5)` coordinates ($L = 0.2$),
and one `(4.235, 5)` coordinate ($L = 0.2$). Slot 0 holds the untouched mass-`2.0`
point and slot 14 holds an unowned point.

Exact $k = 1$ single-coordinate values (`disc_joint_hull`):

- `(10, 10)` (slot 14 = `4.235`): `1.764009` ($E_{\mathrm{cont}} = 1.770041$)
- `(5, 5)` (slot 14 = `4.235`): `2.197293` ($E_{\mathrm{cont}} = 2.204990$)
- `(4.235, 5)` (slot 14 = `5.000`): `2.193213` ($E_{\mathrm{cont}} = 2.202089$)
- **7-coordinate average ($k = 1$):** **`2.011017`** ($E_{\mathrm{cont}} = 2.018169$)

Multi-coordinate joint SDP ($\sum_{j=1}^k \mathcal{L}_j \preceq I_{14}$), multi-start swap-ascent
(**heuristic lower bounds on $\max_\pi$, NOT certified global maxima over $(11!)^k$**).
Here `Frob. cross` denotes $\sum_{j \ne l} \operatorname{tr}(\mathcal{L}_j \mathcal{L}_l) = \|\sum_{j=1}^k \mathcal{L}_j\|_F^2 - \sum_{j=1}^k \|\mathcal{L}_j\|_F^2$,
and `Frob. cross/k` is `(1/k) Frob. cross`:

| Configuration | $k$ | Restarts | Best avg $\operatorname{tr}$ | Random avg $\operatorname{tr}$ | SDP gap | $\lambda_{\max}$ | Frob. cross$/k$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `k2_(10,10)+(10,10)` | 2 | 14 | 1.750990 | 1.667856 | `3.57e-8` | 1.00000000 | 0.10424 |
| `k2_(5,5)+(5,5)` | 2 | 14 | 2.173863 | 1.911503 | `4.48e-8` | 1.00000000 | 0.11741 |
| `k2_(10,10)+(5,5)` | 2 | 14 | **1.963118** | 1.805017 | `2.53e-8` | 1.00000000 | 0.10904 |
| `k2_(10,10)+(4.235,5)` | 2 | 14 | **1.962633** | 1.842346 | `4.17e-8` | 1.00000000 | 0.08536 |
| `k3_two10_one5` | 3 | 10 | **1.843074** | 1.654386 | `1.43e-7` | 1.00000000 | 0.16436 |
| `k4_two10_two5` | 4 | 8 | **1.763708** | 1.523574 | `1.94e-7` | 1.00000000 | 0.37689 |
| `k7_all_coords` | 7 | 20 | **1.370220** | **1.191588** | `8.81e-7` | 1.00000000 | **0.45964** |

Pairing the 7 coordinates as two `(10,10)+(5,5)`, one `(10,10)+(4.235,5)`, and one
unpaired `(5,5)` drops the heuristic 7-coordinate average from **`2.011017`** down to
**`1.996433`** (random average `1.871722`). Moving to $k = 3, 4, 7$ collapses the
achievable trace dramatically to **`1.8431`**, **`1.7637`**, and **`1.3702`** while
Frobenius cross-overlap per coordinate surges from `0.085..0.117` ($k = 2$) to
`0.460` ($k = 7$).

2-coordinate coupling check on the `(2, M)` two-value profile (5 points of mass `2`,
10 points of mass `M`; 12 restarts for `k = 2`, exact `disc_joint_hull` with two
mass-`2` outer slots for `k = 1` avg):

| Case | $M$ | $k = 1$ avg | $k = 2$ best | $k = 2$ rand | Drop | Frob. cross | SDP gap |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `tv_M473_22_22` | 4.73 | 2.284812 | 2.017518 | 1.778704 | 0.267294 | 0.562567 | `1.60e-7` |
| `tv_M473_22_MM` | 4.73 | 2.086024 | 2.065421 | 1.798027 | 0.020603 | 0.218715 | `3.95e-8` |
| `tv_M473_MM_MM` | 4.73 | 1.887237 | 1.866596 | 1.712444 | 0.020641 | 0.177752 | `1.08e-7` |
| `tv_M480_22_22` | 4.80 | 2.288600 | 2.018392 | 1.738077 | 0.270209 | 0.560161 | `1.32e-7` |
| `tv_M480_22_MM` | 4.80 | 2.087027 | 2.058224 | 1.835520 | 0.028803 | 0.258938 | `3.19e-8` |
| `tv_M480_MM_MM` | 4.80 | 1.885454 | 1.868537 | 1.748246 | 0.016917 | 0.147094 | `3.36e-8` |

*(Each `k = 2` entry is a swap-ascent lower bound over a non-convex permutation search,
not a certified global maximum; note that `tv_M473_22_22` and `tv_M480_22_22` drop by
`0.267` and `0.270` respectively once both `(2, 2)` coordinates compete over the
remaining single unowned mass-`2` point and mass-`M` pool.)*

---

## 5. Summary of What Comes Next

1. **Formalize $e(\ell_1^7) \le 15$:** `E_joint` leaves a huge `0.09184` margin on
   $n = 7, m = 16$ (target $15/7 = 2.14286$ vs. `2.05102`). That is directly amenable
   to a certified branch-and-bound + Lean proof matching the existing dimension 5-6
   pipeline.
2. **Prove a pairwise/cross-coordinate overlap lemma for $n = 7$:** On the surviving
   bimodal profile `[2, 4.235, 5^7, 10^6]`, coupling just $k = 2$ coordinates pushes
   the 7-coord heuristic average below `2.0` (`1.9964`), and $k = 7$ drops it to
   `1.3702` (leaving `0.63` slack). Turning the spectral-leakage inequality
   $\sum_{j \ne l} \operatorname{tr}(\mathcal{L}_j \mathcal{L}_l) = (m - 1) - \sum_j \operatorname{tr}(\mathcal{L}_j^2)$
   into a permutation-free lower bound on cross-overlap is the cleanest path to closing
   $e(\ell_1^7) = 14$.
3. **Asymptotic Kusner ($n \to \infty$):** By Theorem 3, any proof relying solely on
   single-$k$-subset marginal operator bounds must couple at least $k \ge n/3$
   coordinates simultaneously (or introduce overlapping-subset coupling, global
   rank/orthogonality, or metric-embedding constraints).
