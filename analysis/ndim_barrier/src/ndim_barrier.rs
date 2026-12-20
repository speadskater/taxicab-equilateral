//! Pure-Rust engine for the n-dimensional barrier study of Kusner's taxicab conjecture.
//!
//! Modules:
//!   1. Continuous and discrete Picone strong duality (exact concave-hull minimizer
//!      vs. general-rank primal-dual log-det barrier SDP solver).
//!   2. Explicit n-dimensional single-coordinate upper bounds e(l_1^n) <= M(n)
//!      comparing decoupled Gallinger bounds vs. unified E_joint Lagrangian dual.
//!   3. Exact k-coordinate disjoint-block coupling barrier for general n.
//!   4. Multi-coordinate joint SDP probing past k = 1 at n = 7 (m = 15) on
//!      mu = [2.0, 4.235, 5^7, 10^6] and (2, M) two-value profiles.
//!
//! Zero external crates. Writes <out_dir>/results.json (arg 1, default ".").

use std::fmt::Write as FmtWrite;
use std::fs;

// ---------------------------------------------------------------------------
// Basic scalar helpers (matching analyze_dim7_barrier.py verbatim)
// ---------------------------------------------------------------------------

#[inline]
fn h_fn(w: f64) -> f64 {
    2.0_f64.min(3.0 - 2.0 * w)
}

#[inline]
fn a_fn(r: f64) -> f64 {
    (r - 1.0) / (2.0 * (r + 1.0)) * r.ln()
}

#[inline]
fn b_fn(r: f64) -> f64 {
    r / ((r + 1.0) * (r + 1.0))
}

#[inline]
fn alpha_fn(m: f64) -> f64 {
    if (m - 2.0).abs() < 1e-12 {
        0.25
    } else {
        ((m + 2.0) / 4.0).ln() / (m - 2.0)
    }
}

#[inline]
fn q_fn(t_tot: f64, t: f64) -> f64 {
    t * (t_tot - t) / t_tot
}

fn golden_min<F: Fn(f64) -> f64>(f: F, mut lo: f64, mut hi: f64, iters: usize) -> (f64, f64) {
    let inv_phi = (5.0_f64.sqrt() - 1.0) * 0.5;
    let mut c = hi - inv_phi * (hi - lo);
    let mut d = lo + inv_phi * (hi - lo);
    let mut fc = f(c);
    let mut fd = f(d);
    for _ in 0..iters {
        if fc > fd {
            lo = c;
            c = d;
            fc = fd;
            d = lo + inv_phi * (hi - lo);
            fd = f(d);
        } else {
            hi = d;
            d = c;
            fd = fc;
            c = hi - inv_phi * (hi - lo);
            fc = f(c);
        }
    }
    let x = 0.5 * (lo + hi);
    let fx = f(x);
    if fc < fx && fc <= fd {
        (fc, c)
    } else if fd < fx {
        (fd, d)
    } else {
        (fx, x)
    }
}

#[inline]
fn span_primitive(t_tot: f64, d: f64, t: f64) -> f64 {
    let left = t_tot * (1.0 - d) * 0.5;
    let right = t_tot * (1.0 + d) * 0.5;
    (d * 0.25) * ((t - left).ln() - (right - t).ln()) - t / t_tot
}

fn obs_dirichlet_energy(t_tot: f64, a: f64, b: f64, lam: f64) -> f64 {
    let c = t_tot - b;
    if lam <= 0.0 {
        let d_left = q_fn(t_tot, a) / a;
        let d_right = q_fn(t_tot, c) / (t_tot - c);
        if c <= a {
            return d_left + d_right;
        }
        return d_left + (span_primitive(t_tot, 1.0, c) - span_primitive(t_tot, 1.0, a)) + d_right;
    }
    if lam >= 0.25 * t_tot {
        return 0.0;
    }
    let d = (1.0 - 4.0 * lam / t_tot).max(0.0).sqrt();
    let tau = 2.0 * lam;
    if c < tau {
        let val = q_fn(t_tot, c) - lam;
        return if val <= 0.0 { 0.0 } else { val / q_fn(t_tot, c) };
    }
    if a > t_tot - tau {
        let val = q_fn(t_tot, a) - lam;
        return if val <= 0.0 { 0.0 } else { val / q_fn(t_tot, a) };
    }
    let t_l = a.max(tau);
    let t_r = c.min(t_tot - tau);
    let e_l = (q_fn(t_tot, t_l) - lam).max(0.0) / t_l;
    let e_r = (q_fn(t_tot, t_r) - lam).max(0.0) / (t_tot - t_r);
    let e_mid = if t_r <= t_l {
        0.0
    } else {
        span_primitive(t_tot, d, t_r) - span_primitive(t_tot, d, t_l)
    };
    e_l + e_mid + e_r
}

fn obs_profile(t_tot: f64, a: f64, b: f64, lam: f64, t: f64) -> f64 {
    let c = t_tot - b;
    if lam >= 0.25 * t_tot {
        return 0.0;
    }
    let tau = 2.0 * lam;
    if c < tau {
        let val = q_fn(t_tot, c) - lam;
        if val <= 0.0 {
            return 0.0;
        }
        let peak = val.sqrt();
        return if t <= c {
            peak * (t / c)
        } else {
            peak * ((t_tot - t) / (t_tot - c))
        };
    }
    if a > t_tot - tau {
        let val = q_fn(t_tot, a) - lam;
        if val <= 0.0 {
            return 0.0;
        }
        let peak = val.sqrt();
        return if t <= a {
            peak * (t / a)
        } else {
            peak * ((t_tot - t) / (t_tot - a))
        };
    }
    let t_l = a.max(tau);
    let t_r = c.min(t_tot - tau);
    if t <= t_l {
        (q_fn(t_tot, t_l) - lam).max(0.0).sqrt() * (t / t_l)
    } else if t >= t_r {
        (q_fn(t_tot, t_r) - lam).max(0.0).sqrt() * ((t_tot - t) / (t_tot - t_r))
    } else {
        (q_fn(t_tot, t) - lam).max(0.0).sqrt()
    }
}

fn joint_coord_bound(t_tot: f64, a: f64, b: f64, l_cap: f64) -> (f64, f64) {
    let lam_max = (0.25 * t_tot - 1e-12).max(0.0);
    let n_grid = 40;
    let mut best_i = 0usize;
    let mut best_v = obs_dirichlet_energy(t_tot, a, b, 0.0);
    let mut pts = [0.0_f64; 41];
    for i in 1..=n_grid {
        let frac = i as f64 / n_grid as f64;
        let lam = lam_max * frac * frac;
        pts[i] = lam;
        let v = obs_dirichlet_energy(t_tot, a, b, lam) + lam * l_cap;
        if v < best_v {
            best_v = v;
            best_i = i;
        }
    }
    let lo = pts[best_i.saturating_sub(1)];
    let hi = pts[(best_i + 1).min(n_grid)];
    if hi <= lo {
        return (best_v, pts[best_i]);
    }
    let (v, lam) = golden_min(|x| obs_dirichlet_energy(t_tot, a, b, x) + x * l_cap, lo, hi, 48);
    let v0 = obs_dirichlet_energy(t_tot, a, b, 0.0);
    if v0 <= v {
        (v0, 0.0)
    } else if v < best_v {
        (v, lam)
    } else {
        (best_v, pts[best_i])
    }
}

// ---------------------------------------------------------------------------
// Dense linear algebra: Cholesky, inverse, Jacobi eigendecomposition
// ---------------------------------------------------------------------------

/// In-place Cholesky factorization A = L L^T (row-major n x n). Returns false if not PD.
fn cholesky(a: &mut [f64], n: usize) -> bool {
    for i in 0..n {
        for j in 0..=i {
            let mut sum = a[i * n + j];
            let row_i = &a[i * n..i * n + j];
            let row_j = &a[j * n..j * n + j];
            for k in 0..j {
                sum -= row_i[k] * row_j[k];
            }
            if i == j {
                if sum <= 0.0 || !sum.is_finite() {
                    return false;
                }
                a[i * n + i] = sum.sqrt();
            } else {
                a[i * n + j] = sum / a[j * n + j];
            }
        }
        for j in (i + 1)..n {
            a[i * n + j] = 0.0;
        }
    }
    true
}

fn log_det_from_chol(l: &[f64], n: usize) -> f64 {
    let mut s = 0.0;
    for i in 0..n {
        s += l[i * n + i].ln();
    }
    2.0 * s
}

/// Solve L x = b (lower triangular).
fn chol_solve_lower(l: &[f64], n: usize, b: &[f64], x: &mut [f64]) {
    for i in 0..n {
        let mut s = b[i];
        let row = &l[i * n..i * n + i];
        for k in 0..i {
            s -= row[k] * x[k];
        }
        x[i] = s / l[i * n + i];
    }
}

/// Solve (L L^T) x = b.
fn chol_solve(l: &[f64], n: usize, b: &[f64], x: &mut [f64]) {
    let mut y = vec![0.0; n];
    chol_solve_lower(l, n, b, &mut y);
    for i in (0..n).rev() {
        let mut s = y[i];
        for k in (i + 1)..n {
            s -= l[k * n + i] * x[k];
        }
        x[i] = s / l[i * n + i];
    }
}

/// Compute A^{-1} from Cholesky factor L of A = L L^T.
fn chol_inverse(l: &[f64], n: usize, inv: &mut [f64]) {
    let mut e = vec![0.0; n];
    let mut col = vec![0.0; n];
    for j in 0..n {
        e[j] = 1.0;
        chol_solve(l, n, &e, &mut col);
        e[j] = 0.0;
        for i in 0..n {
            inv[i * n + j] = col[i];
        }
    }
}

/// Symmetric Jacobi eigendecomposition returning (eigenvalues ascending, row-major eigenvectors V where row i is eigenvector i).
fn sym_eigendecomp(mat: &[f64], n: usize) -> (Vec<f64>, Vec<f64>) {
    if n == 0 {
        return (vec![], vec![]);
    }
    let mut a = mat.to_vec();
    let mut v = vec![0.0; n * n];
    for i in 0..n {
        v[i * n + i] = 1.0;
    }
    let max_sweeps = 120;
    for _ in 0..max_sweeps {
        let mut max_off = 0.0_f64;
        for p in 0..n {
            for q in (p + 1)..n {
                let val = a[p * n + q].abs();
                if val > max_off {
                    max_off = val;
                }
            }
        }
        if max_off < 1e-15 {
            break;
        }
        for p in 0..n {
            for q in (p + 1)..n {
                let apq = a[p * n + q];
                if apq.abs() <= 1e-16 {
                    continue;
                }
                let app = a[p * n + p];
                let aqq = a[q * n + q];
                let tau = (aqq - app) / (2.0 * apq);
                let t = if tau >= 0.0 {
                    1.0 / (tau + (1.0 + tau * tau).sqrt())
                } else {
                    -1.0 / (-tau + (1.0 + tau * tau).sqrt())
                };
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = t * c;
                a[p * n + p] = app - t * apq;
                a[q * n + q] = aqq + t * apq;
                a[p * n + q] = 0.0;
                a[q * n + p] = 0.0;
                for r in 0..n {
                    if r == p || r == q {
                        continue;
                    }
                    let arp = a[r * n + p];
                    let arq = a[r * n + q];
                    let nrp = c * arp - s * arq;
                    let nrq = s * arp + c * arq;
                    a[r * n + p] = nrp;
                    a[p * n + r] = nrp;
                    a[r * n + q] = nrq;
                    a[q * n + r] = nrq;
                }
                for r in 0..n {
                    let vrp = v[r * n + p];
                    let vrq = v[r * n + q];
                    v[r * n + p] = c * vrp - s * vrq;
                    v[r * n + q] = s * vrp + c * vrq;
                }
            }
        }
    }
    let mut pairs: Vec<(f64, usize)> = (0..n).map(|i| (a[i * n + i], i)).collect();
    pairs.sort_by(|x, y| x.0.partial_cmp(&y.0).unwrap_or(std::cmp::Ordering::Equal));
    let mut eigs = Vec::with_capacity(n);
    let mut evecs = vec![0.0; n * n];
    for (out_i, &(ev, col_i)) in pairs.iter().enumerate() {
        eigs.push(ev);
        for r in 0..n {
            evecs[out_i * n + r] = v[r * n + col_i];
        }
    }
    (eigs, evecs)
}

/// Symmetric Jacobi eigendecomposition returning eigenvalues sorted ascending.
fn sym_eigenvalues(mat: &[f64], n: usize) -> Vec<f64> {
    sym_eigendecomp(mat, n).0
}

// ---------------------------------------------------------------------------
// Deterministic xorshift64 PRNG (zero deps)
// ---------------------------------------------------------------------------

struct Rng(u64);
impl Rng {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = (self.next_u64() as usize) % (i + 1);
            slice.swap(i, j);
        }
    }
}

// ---------------------------------------------------------------------------
// Householder projection Q mapping u_i = sqrt(mu_i / T) to e_0, dropping row 0
// ---------------------------------------------------------------------------

struct OrthoProj {
    m: usize,
    d: usize, // m - 1
    t_tot: f64,
    q_rows: Vec<f64>, // d x m row-major orthonormal rows orthogonal to u
}

impl OrthoProj {
    fn new(mu: &[f64]) -> Self {
        let m = mu.len();
        let t_tot: f64 = mu.iter().sum();
        let u: Vec<f64> = mu.iter().map(|&x| (x / t_tot).sqrt()).collect();
        // Householder vector v = u - sign*e_0 (choose sign to avoid cancellation)
        let mut v = u.clone();
        if u[0] >= 0.0 {
            v[0] += 1.0;
        } else {
            v[0] -= 1.0;
        }
        let v_norm2: f64 = v.iter().map(|x| x * x).sum();
        let beta = if v_norm2 > 0.0 { 2.0 / v_norm2 } else { 0.0 };
        // Row r (for r = 1..m) of H = I - beta v v^T
        let d = m - 1;
        let mut q_rows = vec![0.0; d * m];
        for r in 1..m {
            for c in 0..m {
                let id = if r == c { 1.0 } else { 0.0 };
                q_rows[(r - 1) * m + c] = id - beta * v[r] * v[c];
            }
        }
        Self { m, d, t_tot, q_rows }
    }

    /// Project a prefix cut subset `cut_mask` (true for i in C) into R^{m-1}.
    fn project_cut(&self, mu: &[f64], cut_mask: &[bool]) -> (Vec<f64>, f64) {
        let mut c_mass = 0.0;
        for i in 0..self.m {
            if cut_mask[i] {
                c_mass += mu[i];
            }
        }
        let frac = c_mass / self.t_tot;
        let mut raw = vec![0.0; self.m];
        for i in 0..self.m {
            let ind = if cut_mask[i] { 1.0 } else { 0.0 };
            raw[i] = mu[i].sqrt() * (ind - frac);
        }
        let mut proj = vec![0.0; self.d];
        for r in 0..self.d {
            let row = &self.q_rows[r * self.m..(r + 1) * self.m];
            let mut s = 0.0;
            for c in 0..self.m {
                s += row[c] * raw[c];
            }
            proj[r] = s;
        }
        let q_val = q_fn(self.t_tot, c_mass);
        (proj, q_val)
    }
}

// ---------------------------------------------------------------------------
// General-rank Primal-Dual Log-Det Barrier SDP Solver
//
// Primal:
//   max_{g >= 0} sum_a c_a g_a
//   s.t. I_d - sum_a g_a v_a v_a^T >= 0
//        sum_{a in j} g_a <= L_j   (j = 0..n_coords-1)
//
// Dual:
//   min_{X >= 0, lam_j >= 0} tr(X) + sum_j lam_j L_j
//   s.t. v_a^T X v_a + lam_{j(a)} >= c_a
// ---------------------------------------------------------------------------

struct SdpResult {
    primal_obj: f64,
    dual_obj: f64, // certified strictly dual-feasible objective
    gap: f64,
    g: Vec<f64>,
    l_max_eig: f64,
    coord_traces: Vec<f64>,
    coord_spans: Vec<f64>,
}

fn solve_cut_sdp(
    d: usize,
    vecs: &[Vec<f64>],
    c: &[f64],
    coord_of: &[usize],
    l_caps: &[f64],
    tol_gap: f64,
) -> SdpResult {
    let p = vecs.len();
    let k_coords = l_caps.len();
    // Precompute counts per coordinate for strictly feasible initial point.
    let mut cnt = vec![0usize; k_coords];
    for &j in coord_of {
        cnt[j] += 1;
    }
    let mut max_single_sum = 0.0_f64;
    for a in 0..p {
        let j = coord_of[a];
        let g0 = 0.4 * l_caps[j] / (cnt[j] as f64);
        max_single_sum += g0 * c[a];
    }
    let init_scale = if max_single_sum >= 0.5 {
        0.5 / max_single_sum
    } else {
        1.0
    };
    let mut g: Vec<f64> = (0..p)
        .map(|a| init_scale * 0.4 * l_caps[coord_of[a]] / (cnt[coord_of[a]] as f64))
        .collect();

    let mut s_mat = vec![0.0; d * d];
    let mut chol_s = vec![0.0; d * d];
    let mut s_inv = vec![0.0; d * d];
    let mut w_vecs = vec![0.0; p * d]; // L_S^{-1} v_a
    let mut gram = vec![0.0; p * p];   // v_a^T S^{-1} v_b = w_a^T w_b
    let mut grad = vec![0.0; p];
    let mut hess = vec![0.0; p * p];
    let mut chol_h = vec![0.0; p * p];
    let mut step = vec![0.0; p];
    let mut g_trial = vec![0.0; p];
    let mut span_used = vec![0.0; k_coords];

    let build_state = |gv: &[f64], s_mat: &mut [f64], chol_s: &mut [f64], span_used: &mut [f64]| -> bool {
        span_used.fill(0.0);
        for a in 0..p {
            let j = coord_of[a];
            span_used[j] += gv[a];
            if gv[a] <= 0.0 {
                return false;
            }
        }
        for j in 0..k_coords {
            if span_used[j] >= l_caps[j] {
                return false;
            }
        }
        s_mat.fill(0.0);
        for i in 0..d {
            s_mat[i * d + i] = 1.0;
        }
        for a in 0..p {
            let ga = gv[a];
            let va = &vecs[a];
            for r in 0..d {
                let gar = ga * va[r];
                let row = &mut s_mat[r * d..(r + 1) * d];
                for col in 0..=r {
                    row[col] -= gar * va[col];
                }
            }
        }
        for r in 0..d {
            for col in (r + 1)..d {
                s_mat[r * d + col] = s_mat[col * d + r];
            }
        }
        chol_s.copy_from_slice(s_mat);
        cholesky(chol_s, d)
    };

    let eval_obj = |gv: &[f64], mu: f64, s_mat: &mut [f64], chol_s: &mut [f64], span_used: &mut [f64]| -> f64 {
        if !build_state(gv, s_mat, chol_s, span_used) {
            return f64::INFINITY;
        }
        let mut val = -mu * log_det_from_chol(chol_s, d);
        for a in 0..p {
            val -= c[a] * gv[a] + mu * gv[a].ln();
        }
        for j in 0..k_coords {
            val -= mu * (l_caps[j] - span_used[j]).ln();
        }
        val
    };

    let mut mu = 0.5_f64;
    let mut best_dual = f64::INFINITY;
    let mut d_scale = vec![0.0; p];
    let mut h_scaled = vec![0.0; p * p];
    let mut rhs_scaled = vec![0.0; p];
    let mut step_scaled = vec![0.0; p];
    let _ = eval_obj;

    let max_outer = 120;
    for _outer in 0..max_outer {
        for _inner in 0..45 {
            let ok = build_state(&g, &mut s_mat, &mut chol_s, &mut span_used);
            assert!(ok, "SDP state became infeasible during Newton iteration");
            // Compute w_a = L_S^{-1} v_a
            for a in 0..p {
                chol_solve_lower(&chol_s, d, &vecs[a], &mut w_vecs[a * d..(a + 1) * d]);
            }
            // Compute Gram matrix v_a^T S^{-1} v_b = w_a^T w_b
            for a in 0..p {
                let wa = &w_vecs[a * d..(a + 1) * d];
                for b in 0..=a {
                    let wb = &w_vecs[b * d..(b + 1) * d];
                    let mut dot = 0.0;
                    for r in 0..d {
                        dot += wa[r] * wb[r];
                    }
                    gram[a * p + b] = dot;
                    gram[b * p + a] = dot;
                }
            }
            // Gradient and Hessian of barrier objective f_mu(g)
            let mut grad_norm2 = 0.0;
            for a in 0..p {
                let j = coord_of[a];
                let slack = l_caps[j] - span_used[j];
                let ga = g[a];
                let gr = -c[a] + mu * gram[a * p + a] - mu / ga + mu / slack;
                grad[a] = gr;
                grad_norm2 += gr * gr;
            }
            for a in 0..p {
                let ja = coord_of[a];
                let sa2 = (l_caps[ja] - span_used[ja]).powi(2);
                for b in 0..=a {
                    let gab = gram[a * p + b];
                    let mut h = mu * gab * gab;
                    if a == b {
                        h += mu / (g[a] * g[a]);
                    }
                    if ja == coord_of[b] {
                        h += mu / sa2;
                    }
                    hess[a * p + b] = h;
                    hess[b * p + a] = h;
                }
            }
            // Jacobi diagonal scaling so tiny g_a and large mu/g_a^2 stay perfectly conditioned
            for a in 0..p {
                d_scale[a] = 1.0 / hess[a * p + a].max(1e-300).sqrt();
            }
            for a in 0..p {
                let da = d_scale[a];
                rhs_scaled[a] = -da * grad[a];
                for b in 0..=a {
                    let v = da * hess[a * p + b] * d_scale[b];
                    h_scaled[a * p + b] = v;
                    h_scaled[b * p + a] = v;
                }
            }
            let mut factored = false;
            let mut jitter = 0.0;
            for attempt in 0..10 {
                chol_h.copy_from_slice(&h_scaled);
                if jitter > 0.0 {
                    for a in 0..p {
                        chol_h[a * p + a] += jitter;
                    }
                }
                if cholesky(&mut chol_h, p) {
                    factored = true;
                    break;
                }
                jitter = if attempt == 0 { 1e-13 } else { jitter * 10.0 };
            }
            if !factored {
                break;
            }
            chol_solve(&chol_h, p, &rhs_scaled, &mut step_scaled);
            for a in 0..p {
                step[a] = d_scale[a] * step_scaled[a];
            }

            let mut dir_deriv = 0.0;
            for a in 0..p {
                dir_deriv += grad[a] * step[a];
            }
            let decrement2 = -dir_deriv;
            if decrement2 <= 0.0 {
                break;
            }
            if grad_norm2.sqrt() < 1e-13 || decrement2 < 1e-16 {
                break;
            }

            // Max step staying strictly positive on g and span slacks
            let mut alpha = 1.0_f64;
            for a in 0..p {
                if step[a] < 0.0 {
                    alpha = alpha.min(0.99 * (-g[a] / step[a]));
                }
            }
            let mut dspan = vec![0.0; k_coords];
            for a in 0..p {
                dspan[coord_of[a]] += step[a];
            }
            for j in 0..k_coords {
                if dspan[j] > 0.0 {
                    alpha = alpha.min(0.99 * (l_caps[j] - span_used[j]) / dspan[j]);
                }
            }
            let mut span0 = vec![0.0; k_coords];
            for a in 0..p {
                span0[coord_of[a]] += g[a];
            }
            let mut accepted = false;
            let ld0 = log_det_from_chol(&chol_s, d);
            for _ in 0..55 {
                for a in 0..p {
                    g_trial[a] = g[a] + alpha * step[a];
                }
                if build_state(&g_trial, &mut s_mat, &mut chol_s, &mut span_used) {
                    let ld_t = log_det_from_chol(&chol_s, d);
                    let mut delta_f = -mu * (ld_t - ld0);
                    for a in 0..p {
                        let dg = g_trial[a] - g[a];
                        delta_f -= c[a] * dg + mu * (dg / g[a]).ln_1p();
                    }
                    for j in 0..k_coords {
                        let s0 = l_caps[j] - span0[j];
                        let ds = span0[j] - span_used[j];
                        delta_f -= mu * (ds / s0).ln_1p();
                    }
                    if delta_f.is_finite() && (delta_f <= 1e-4 * alpha * dir_deriv || decrement2 < 1e-10 * mu) {
                        g.copy_from_slice(&g_trial);
                        accepted = true;
                        break;
                    }
                }
                alpha *= 0.5;
            }
            if !accepted {
                break;
            }
            if decrement2 < 1e-14 * mu.max(1e-16) {
                break;
            }
        }

        // Compute certified dual certificate (X, lam) at current central point.
        let ok = build_state(&g, &mut s_mat, &mut chol_s, &mut span_used);
        assert!(ok);
        chol_inverse(&chol_s, d, &mut s_inv);
        let mut x_cand = vec![0.0; d * d];
        let mut tr_x = 0.0;
        for i in 0..d {
            tr_x += mu * s_inv[i * d + i];
        }
        for idx in 0..(d * d) {
            x_cand[idx] = mu * s_inv[idx];
        }
        // Compute tightest feasible lam_j >= 0 so v_a^T X v_a + lam_{j(a)} >= c_a identically
        let mut lam_cand = vec![0.0_f64; k_coords];
        for a in 0..p {
            let va = &vecs[a];
            let mut vx = 0.0;
            for r in 0..d {
                let mut row_dot = 0.0;
                let row = &x_cand[r * d..(r + 1) * d];
                for col in 0..d {
                    row_dot += row[col] * va[col];
                }
                vx += va[r] * row_dot;
            }
            let req = (c[a] - vx).max(0.0);
            let j = coord_of[a];
            if req > lam_cand[j] {
                lam_cand[j] = req;
            }
        }
        let mut dual_obj = tr_x;
        for j in 0..k_coords {
            dual_obj += lam_cand[j] * l_caps[j];
        }
        if dual_obj < best_dual {
            best_dual = dual_obj;
        }
        // Also polish a rank-deficient certified dual on the tight eigenspace of S when mu is small
        // (eliminates eps_mach / mu amplification in chol_inverse while keeping exact feasibility).
        if mu < 1e-7 {
            let (seigs, sevecs) = sym_eigendecomp(&s_mat, d);
            // Collect tight eigenvectors (e_i <= max(1e-5, 1e3 * mu))
            let tight_thr = (1e3 * mu).max(1e-6);
            let tight_idxs: Vec<usize> = (0..d).filter(|&i| seigs[i] <= tight_thr).collect();
            if !tight_idxs.is_empty() {
                // Build raw X_clean from tight modes weighted by mu / max(e_i, 1e-15) (only relative weights matter for rank 1)
                let mut x_clean = vec![0.0; d * d];
                let mut tr_clean = 0.0;
                for &i in &tight_idxs {
                    let wt = if tight_idxs.len() == 1 {
                        1.0
                    } else {
                        mu / seigs[i].max(1e-15)
                    };
                    tr_clean += wt;
                    let ui = &sevecs[i * d..(i + 1) * d];
                    for r in 0..d {
                        let wui = wt * ui[r];
                        for col in 0..d {
                            x_clean[r * d + col] += wui * ui[col];
                        }
                    }
                }
                // Precompute q_a = v_a^T X_clean v_a for each cut
                let mut q_clean = vec![0.0; p];
                for a in 0..p {
                    let va = &vecs[a];
                    let mut vx = 0.0;
                    for r in 0..d {
                        let mut rd = 0.0;
                        let row = &x_clean[r * d..(r + 1) * d];
                        for col in 0..d {
                            rd += row[col] * va[col];
                        }
                        vx += va[r] * rd;
                    }
                    q_clean[a] = vx;
                }
                // Certified optimal scale s >= 0 minimizing s * tr(X_clean) + sum_j L_j * max_{a in j}(c_a - s * q_a)_+
                // Breakpoints are s = c_a / q_a (plus s = 0 and current s_est).
                let eval_scale = |sc: f64| -> f64 {
                    let mut obj = sc * tr_clean;
                    let mut lmax_j = vec![0.0_f64; k_coords];
                    for a in 0..p {
                        let req = (c[a] - sc * q_clean[a]).max(0.0);
                        let j = coord_of[a];
                        if req > lmax_j[j] {
                            lmax_j[j] = req;
                        }
                    }
                    for j in 0..k_coords {
                        obj += lmax_j[j] * l_caps[j];
                    }
                    obj
                };
                if k_coords == 1 {
                    let mut s_best = f64::INFINITY;
                    let mut cand_s: Vec<f64> = vec![0.0];
                    for a in 0..p {
                        if q_clean[a] > 1e-14 {
                            cand_s.push(c[a] / q_clean[a]);
                        }
                    }
                    // Also check breakpoints where two lines c_a - s*q_a == c_b - s*q_b
                    for a in 0..p {
                        for b in (a + 1)..p {
                            let dq = q_clean[a] - q_clean[b];
                            if dq.abs() > 1e-14 {
                                let sc = (c[a] - c[b]) / dq;
                                if sc >= 0.0 {
                                    cand_s.push(sc);
                                }
                            }
                        }
                    }
                    for sc in cand_s {
                        let val = eval_scale(sc);
                        if val < s_best {
                            s_best = val;
                        }
                    }
                    if s_best < best_dual {
                        best_dual = s_best;
                    }
                } else {
                    // For multi-coord, optimize scalar sc via golden search around 1.0
                    let s_hi = (0..p)
                        .filter(|&a| q_clean[a] > 1e-12)
                        .map(|a| c[a] / q_clean[a])
                        .fold(2.0_f64, f64::max);
                    let (sv, _) = golden_min(eval_scale, 0.0, s_hi, 60);
                    if sv < best_dual {
                        best_dual = sv;
                    }
                }
            }
        }
        let primal_obj: f64 = (0..p).map(|a| c[a] * g[a]).sum();
        if best_dual - primal_obj < tol_gap {
            break;
        }
        if mu < 1e-16 {
            break;
        }
        mu *= 0.35;
    }

    // Assemble final L = sum_a g_a v_a v_a^T and verify eigenvalue <= 1
    let mut l_mat = vec![0.0; d * d];
    let mut coord_traces = vec![0.0; k_coords];
    let mut coord_spans = vec![0.0; k_coords];
    for a in 0..p {
        let ga = g[a];
        let j = coord_of[a];
        coord_traces[j] += ga * c[a];
        coord_spans[j] += ga;
        let va = &vecs[a];
        for r in 0..d {
            let gar = ga * va[r];
            for col in 0..d {
                l_mat[r * d + col] += gar * va[col];
            }
        }
    }
    let eigs = sym_eigenvalues(&l_mat, d);
    let l_max_eig = *eigs.last().unwrap_or(&0.0);
    let primal_obj: f64 = (0..p).map(|a| c[a] * g[a]).sum();
    let gap = best_dual - primal_obj;
    SdpResult {
        primal_obj,
        dual_obj: best_dual,
        gap,
        g,
        l_max_eig,
        coord_traces,
        coord_spans,
    }
}

/// Build single-coordinate cut set (active cuts k = 2..=m-2) for a mass sequence mu.
fn single_coord_cuts(mu: &[f64]) -> (OrthoProj, Vec<Vec<f64>>, Vec<f64>, Vec<usize>) {
    let m = mu.len();
    let proj = OrthoProj::new(mu);
    let mut vecs = Vec::new();
    let mut c = Vec::new();
    let mut cut_ks = Vec::new();
    let mut mask = vec![false; m];
    for k in 2..=(m - 2) {
        mask.fill(false);
        for i in 0..k {
            mask[i] = true;
        }
        let (v, qv) = proj.project_cut(mu, &mask);
        vecs.push(v);
        c.push(qv);
        cut_ks.push(k);
    }
    (proj, vecs, c, cut_ks)
}

// ---------------------------------------------------------------------------
// Discrete Picone exact concave-hull minimizer (Theorem 1 discrete version)
// ---------------------------------------------------------------------------

struct DiscHullResult {
    e_obs: f64,
    f_vals: Vec<f64>,  // length m+1
    g_vals: Vec<f64>,  // length m+1 (nonzero only at 2..=m-2)
    hull_verts: Vec<usize>,
    sum_g: f64,
}

fn disc_concave_hull(mu: &[f64], lam: f64) -> DiscHullResult {
    let m = mu.len();
    let mut t = vec![0.0; m + 1];
    for i in 0..m {
        t[i + 1] = t[i] + mu[i];
    }
    let t_tot = t[m];
    let mut phi = vec![0.0; m + 1];
    for k in 2..=(m - 2) {
        let qv = q_fn(t_tot, t[k]);
        phi[k] = (qv - lam).max(0.0).sqrt();
    }
    // Upper concave hull of {(t[k], phi[k]) : k = 0..=m}
    let mut hull: Vec<usize> = Vec::with_capacity(m + 1);
    for k in 0..=m {
        while hull.len() >= 2 {
            let i = hull[hull.len() - 2];
            let j = hull[hull.len() - 1];
            let s1 = (phi[j] - phi[i]) * (t[k] - t[j]);
            let s2 = (phi[k] - phi[j]) * (t[j] - t[i]);
            if s1 <= s2 + 1e-15 * t_tot * (phi[j] + phi[k] + phi[i] + 1.0) {
                hull.pop();
            } else {
                break;
            }
        }
        hull.push(k);
    }
    // Linearly interpolate F between hull vertices
    let mut f_vals = vec![0.0; m + 1];
    for win in hull.windows(2) {
        let a = win[0];
        let b = win[1];
        let dt = t[b] - t[a];
        for k in a..=b {
            let u = if dt > 0.0 { (t[k] - t[a]) / dt } else { 0.0 };
            f_vals[k] = phi[a] + u * (phi[b] - phi[a]);
        }
    }
    let mut e_obs = 0.0;
    for i in 0..m {
        let df = f_vals[i + 1] - f_vals[i];
        e_obs += df * df / mu[i];
    }
    let mut g_vals = vec![0.0; m + 1];
    let mut sum_g = 0.0;
    for &k in &hull {
        if k >= 2 && k <= m - 2 && f_vals[k] > 1e-14 {
            let sl = (f_vals[k] - f_vals[k - 1]) / mu[k - 1];
            let sr = (f_vals[k + 1] - f_vals[k]) / mu[k];
            let gk = ((sl - sr) / f_vals[k]).max(0.0);
            g_vals[k] = gk;
            sum_g += gk;
        }
    }
    DiscHullResult {
        e_obs,
        f_vals,
        g_vals,
        hull_verts: hull,
        sum_g,
    }
}

struct DiscJointResult {
    e_joint: f64,
    lam_star: f64,
    f_vals: Vec<f64>,
    g_star: Vec<f64>,
    hull_verts: Vec<usize>,
    sum_g_star: f64,
    e_disc_cont_profile: f64,
    e_cont: f64,
}

fn disc_joint_hull(mu: &[f64], l_cap: f64) -> DiscJointResult {
    let m = mu.len();
    let mut t = vec![0.0; m + 1];
    for i in 0..m {
        t[i + 1] = t[i] + mu[i];
    }
    let t_tot = t[m];
    let lam_max = (0.25 * t_tot - 1e-12).max(0.0);
    // Find best lambda on fine grid + golden refinement
    let n_grid = 200;
    let mut best_i = 0usize;
    let mut best_v = disc_concave_hull(mu, 0.0).e_obs;
    let mut pts = vec![0.0; n_grid + 1];
    for i in 1..=n_grid {
        let frac = i as f64 / n_grid as f64;
        let lam = lam_max * frac * frac;
        pts[i] = lam;
        let v = disc_concave_hull(mu, lam).e_obs + lam * l_cap;
        if v < best_v {
            best_v = v;
            best_i = i;
        }
    }
    let lo = pts[best_i.saturating_sub(1)];
    let hi = pts[(best_i + 1).min(n_grid)];
    let (v_ref, lam_ref) = golden_min(
        |x| disc_concave_hull(mu, x).e_obs + x * l_cap,
        lo,
        hi,
        80,
    );
    let (e_joint, lam_star) = {
        let v0 = disc_concave_hull(mu, 0.0).e_obs;
        if v0 <= v_ref && v0 <= best_v {
            (v0, 0.0)
        } else if v_ref <= best_v {
            (v_ref, lam_ref)
        } else {
            (best_v, pts[best_i])
        }
    };

    // Extract primal gap vector g* (handling subgradient jump / degenerate peak at lam_star)
    let center = disc_concave_hull(mu, lam_star);
    let mut g_star = center.g_vals.clone();
    let mut sum_g_star = center.sum_g;
    if lam_star > 1e-11 && (sum_g_star - l_cap).abs() > 1e-7 {
        let eps = (lam_star * 1e-7).min(1e-7).max(1e-11);
        let left = disc_concave_hull(mu, (lam_star - eps).max(0.0));
        let right = disc_concave_hull(mu, (lam_star + eps).min(lam_max));
        if left.sum_g >= l_cap - 1e-9 && right.sum_g <= l_cap + 1e-9 && left.sum_g > right.sum_g + 1e-14 {
            let theta = ((left.sum_g - l_cap) / (left.sum_g - right.sum_g)).clamp(0.0, 1.0);
            sum_g_star = 0.0;
            for k in 0..=m {
                g_star[k] = (1.0 - theta) * left.g_vals[k] + theta * right.g_vals[k];
                sum_g_star += g_star[k];
            }
        } else if center.e_obs < 1e-12 {
            // Degenerate peak mode: lam_star = max_{k in 2..=m-2} q_T(t_k); place span l_cap on peak cut(s)
            let mut max_q = -1.0_f64;
            for k in 2..=(m - 2) {
                let qv = q_fn(t_tot, t[k]);
                if qv > max_q { max_q = qv; }
            }
            let peaks: Vec<usize> = (2..=(m - 2))
                .filter(|&k| (q_fn(t_tot, t[k]) - max_q).abs() < 1e-11)
                .collect();
            g_star.fill(0.0);
            let share = l_cap / (peaks.len() as f64);
            for k in peaks {
                g_star[k] = share;
            }
            sum_g_star = l_cap;
        }
    }

    // Continuous bound and continuous-profile evaluated on discrete knots (linear on clamped ends [0, A] and [T-B, T])
    let a = mu[0] + mu[1];
    let b = mu[m - 2] + mu[m - 1];
    let (e_cont, lam_cont) = joint_coord_bound(t_tot, a, b, l_cap);
    let fa = obs_profile(t_tot, a, b, lam_cont, a);
    let fb = obs_profile(t_tot, a, b, lam_cont, t_tot - b);
    let mut e_disc_cp = lam_cont * l_cap + (fa * fa) / a + (fb * fb) / b;
    let mut f_prev = fa;
    for i in 2..(m - 2) {
        let f_next = obs_profile(t_tot, a, b, lam_cont, t[i + 1]);
        let df = f_next - f_prev;
        e_disc_cp += df * df / mu[i];
        f_prev = f_next;
    }

    DiscJointResult {
        e_joint,
        lam_star,
        f_vals: center.f_vals,
        g_star,
        hull_verts: center.hull_verts,
        sum_g_star,
        e_disc_cont_profile: e_disc_cp,
        e_cont,
    }
}

// ---------------------------------------------------------------------------
// Utility: assemble L(g) matrix and compute trace & lambda_max
// ---------------------------------------------------------------------------

fn eval_operator_stats(d: usize, vecs: &[Vec<f64>], g: &[f64]) -> (f64, f64) {
    let mut l_mat = vec![0.0; d * d];
    for (a, va) in vecs.iter().enumerate() {
        let ga = g[a];
        if ga == 0.0 {
            continue;
        }
        for r in 0..d {
            let gar = ga * va[r];
            for col in 0..d {
                l_mat[r * d + col] += gar * va[col];
            }
        }
    }
    let tr: f64 = (0..d).map(|i| l_mat[i * d + i]).sum();
    let eigs = sym_eigenvalues(&l_mat, d);
    let lmax = *eigs.last().unwrap_or(&0.0);
    (tr, lmax)
}

/// Build the n = 7 adversarial bimodal profile mu = [2, 4.235, 5^7, 10^6] with a
/// chosen endpoint pair (u_-, u_+) and a specific interior ordering.
fn build_n7_coord_mu(u_left: f64, u_right: f64, interior: &[f64]) -> Vec<f64> {
    let mut mu = Vec::with_capacity(15);
    mu.push(2.0);
    mu.push(u_left);
    mu.extend_from_slice(interior);
    mu.push(u_right);
    mu.push(2.0);
    mu
}

/// Best-known interior ordering from multi-start swap-ascent for a single coordinate.
fn best_single_order_for_mu(u_left: f64, u_right: f64, pool: &[f64], l_cap: f64, seed: u64) -> Vec<f64> {
    let n_mid = pool.len();
    let mut sorted = pool.to_vec();
    sorted.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let mut starts: Vec<Vec<f64>> = Vec::new();
    // 1. Smallest at edges, largest in center
    let mut s_edges = vec![0.0; n_mid];
    let (mut lo, mut hi) = (0usize, n_mid - 1);
    for (idx, &val) in sorted.iter().enumerate() {
        if idx % 2 == 0 {
            s_edges[lo] = val;
            lo += 1;
        } else {
            s_edges[hi] = val;
            hi -= 1;
        }
    }
    starts.push(s_edges.clone());
    s_edges.reverse();
    starts.push(s_edges);
    starts.push(sorted.clone());
    let mut rev = sorted.clone();
    rev.reverse();
    starts.push(rev);

    let mut rng = Rng(seed);
    for _ in 0..10 {
        let mut p = sorted.clone();
        rng.shuffle(&mut p);
        starts.push(p);
    }

    let mut best_val = -1.0;
    let mut best_perm = starts[0].clone();
    for st in starts {
        let mut cur = st;
        let mut cur_val = disc_joint_hull(&build_n7_coord_mu(u_left, u_right, &cur), l_cap).e_joint;
        let mut improved = true;
        while improved {
            improved = false;
            for i in 0..(n_mid - 1) {
                for j in (i + 1)..n_mid {
                    if (cur[i] - cur[j]).abs() < 1e-12 {
                        continue;
                    }
                    cur.swap(i, j);
                    let v = disc_joint_hull(&build_n7_coord_mu(u_left, u_right, &cur), l_cap).e_joint;
                    if v > cur_val + 1e-11 {
                        cur_val = v;
                        improved = true;
                    } else {
                        cur.swap(i, j);
                    }
                }
            }
        }
        if cur_val > best_val {
            best_val = cur_val;
            best_perm = cur;
        }
    }
    best_perm
}

// ---------------------------------------------------------------------------
// Module 1: Continuous & Discrete Picone Strong Duality Verification
// ---------------------------------------------------------------------------

fn run_module1(json: &mut String) -> (f64, f64, f64) {
    println!("=== Module 1: Continuous & Discrete Picone Strong Duality ===");
    let mut max_sdp_gap = 0.0_f64;
    let mut max_hull_diff = 0.0_f64;
    let mut max_lmax_excess = 0.0_f64;

    // 10 discrete single-coordinate test cases here (plus n7_bimodal_L02_4235_5 in module1_fig2_case below, 11 total)
    let n7_mid_10 = best_single_order_for_mu(
        10.0, 10.0, &[4.235, 5.0, 5.0, 5.0, 5.0, 5.0, 5.0, 5.0, 10.0, 10.0, 10.0], 0.1, 701,
    );
    let n7_mid_5 = best_single_order_for_mu(
        5.0, 5.0, &[4.235, 5.0, 5.0, 5.0, 5.0, 5.0, 10.0, 10.0, 10.0, 10.0, 10.0], 0.2, 702,
    );
    // For the (4.235, 5) profile, also put heavy ends with L = 0.2
    let cases: Vec<(String, Vec<f64>, f64)> = vec![
        ("uniform_m11".into(), vec![2.0; 11], 0.5),
        ("uniform_m13".into(), vec![2.0; 13], 0.5),
        ("uniform_m15".into(), vec![2.0; 15], 0.5),
        ("uniform_m17".into(), vec![2.0; 17], 0.5),
        ("uniform_m19".into(), vec![2.0; 19], 0.5),
        ("uniform_m21".into(), vec![2.0; 21], 0.5),
        (
            "heavy_ends_m15".into(),
            {
                let mut v = vec![12.0];
                v.extend(std::iter::repeat(2.0).take(13));
                v.push(12.0);
                v
            },
            1.0 / 12.0,
        ),
        (
            "asym_m15".into(),
            {
                let mut v = vec![12.0];
                v.extend(std::iter::repeat(2.0).take(13));
                v.push(2.0);
                v
            },
            1.0 / 12.0,
        ),
        (
            "n7_bimodal_L01_10_10".into(),
            build_n7_coord_mu(10.0, 10.0, &n7_mid_10),
            0.1,
        ),
        (
            "n7_bimodal_L02_5_5".into(),
            build_n7_coord_mu(5.0, 5.0, &n7_mid_5),
            0.2,
        ),
    ];

    writeln!(json, "  \"module1_discrete\": [").unwrap();
    for (idx, (name, mu, l_cap)) in cases.iter().enumerate() {
        let (proj, vecs, c, cut_ks) = single_coord_cuts(mu);
        let coord_of = vec![0usize; vecs.len()];
        let sdp = solve_cut_sdp(proj.d, &vecs, &c, &coord_of, &[*l_cap], 1e-11);
        let hull = disc_joint_hull(mu, *l_cap);
        // Check Picone g_star primal feasibility and trace
        let g_picone: Vec<f64> = cut_ks.iter().map(|&k| hull.g_star[k]).collect();
        let (tr_picone, lmax_picone) = eval_operator_stats(proj.d, &vecs, &g_picone);
        let hull_diff = (hull.e_joint - sdp.primal_obj).abs();
        let tr_diff = (tr_picone - sdp.primal_obj).abs();
        let lmax_exc = (lmax_picone - 1.0).max(sdp.l_max_eig - 1.0).max(0.0);
        max_sdp_gap = max_sdp_gap.max(sdp.gap);
        max_hull_diff = max_hull_diff.max(hull_diff).max(tr_diff);
        max_lmax_excess = max_lmax_excess.max(lmax_exc);

        println!(
            "  {:22} sdp_p={:.10} sdp_d={:.10} gap={:.2e} hull={:.10} |h-p|={:.2e} |tr-p|={:.2e} lmax={:.10} cont={:.6} d_cp={:.6}",
            name, sdp.primal_obj, sdp.dual_obj, sdp.gap, hull.e_joint, hull_diff, tr_diff, lmax_picone, hull.e_cont, hull.e_disc_cont_profile
        );

        let comma = if idx + 1 == cases.len() { "" } else { "," };
        write!(
            json,
            "    {{\"name\":\"{}\",\"m\":{},\"L\":{:.6},\"sdp_primal\":{:.12},\"sdp_dual\":{:.12},\"gap\":{:.3e},\"e_disc_hull\":{:.12},\"hull_diff\":{:.3e},\"picone_tr\":{:.12},\"picone_lmax\":{:.12},\"lam_star\":{:.10},\"sum_g\":{:.10},\"e_disc_cont_profile\":{:.10},\"e_cont\":{:.10},\"mu\":[",
            name, mu.len(), l_cap, sdp.primal_obj, sdp.dual_obj, sdp.gap, hull.e_joint, hull_diff, tr_picone, lmax_picone, hull.lam_star, hull.sum_g_star, hull.e_disc_cont_profile, hull.e_cont
        ).unwrap();
        for (i, &mv) in mu.iter().enumerate() {
            if i > 0 { write!(json, ",").unwrap(); }
            write!(json, "{:.4}", mv).unwrap();
        }
        write!(json, "],\"f_hull\":[").unwrap();
        for (i, &fv) in hull.f_vals.iter().enumerate() {
            if i > 0 { write!(json, ",").unwrap(); }
            write!(json, "{:.8}", fv).unwrap();
        }
        write!(json, "],\"g_star\":[").unwrap();
        for (i, &gv) in hull.g_star.iter().enumerate() {
            if i > 0 { write!(json, ",").unwrap(); }
            write!(json, "{:.8}", gv).unwrap();
        }
        write!(json, "],\"sdp_g\":[").unwrap();
        for (i, &gv) in sdp.g.iter().enumerate() {
            if i > 0 { write!(json, ",").unwrap(); }
            write!(json, "{:.8}", gv).unwrap();
        }
        write!(json, "],\"hull_verts\":[").unwrap();
        for (i, &hv) in hull.hull_verts.iter().enumerate() {
            if i > 0 { write!(json, ",").unwrap(); }
            write!(json, "{}", hv).unwrap();
        }
        writeln!(json, "]}}{}", comma).unwrap();
    }
    writeln!(json, "  ],").unwrap();

    // Also include the n = 7 bimodal profile (4.235, 5.0) detail for Figure 2
    let n7_mid_4 = best_single_order_for_mu(
        4.235, 5.0, &[5.0, 5.0, 5.0, 5.0, 5.0, 5.0, 10.0, 10.0, 10.0, 10.0, 10.0], 0.2, 703,
    );
    let mu_n7_4 = build_n7_coord_mu(4.235, 5.0, &n7_mid_4);
    let (p4, v4, c4, k4) = single_coord_cuts(&mu_n7_4);
    let sdp4 = solve_cut_sdp(p4.d, &v4, &c4, &vec![0usize; v4.len()], &[0.2], 1e-11);
    let hull4 = disc_joint_hull(&mu_n7_4, 0.2);
    let g4: Vec<f64> = k4.iter().map(|&k| hull4.g_star[k]).collect();
    let (tr4, lmax4) = eval_operator_stats(p4.d, &v4, &g4);
    let hull_diff4 = (hull4.e_joint - sdp4.primal_obj).abs();
    let tr_diff4 = (tr4 - sdp4.primal_obj).abs();
    let lmax_exc4 = (lmax4 - 1.0).max(sdp4.l_max_eig - 1.0).max(0.0);
    max_sdp_gap = max_sdp_gap.max(sdp4.gap);
    max_hull_diff = max_hull_diff.max(hull_diff4).max(tr_diff4);
    max_lmax_excess = max_lmax_excess.max(lmax_exc4);
    println!(
        "  {:22} sdp_p={:.10} sdp_d={:.10} gap={:.2e} hull={:.10} |h-p|={:.2e} |tr-p|={:.2e} lmax={:.10} cont={:.6}",
        "n7_bimodal_L02_4235_5", sdp4.primal_obj, sdp4.dual_obj, sdp4.gap, hull4.e_joint, hull_diff4, tr_diff4, lmax4, hull4.e_cont
    );
    // Write also to json as fig2_profile
    write!(
        json,
        "  \"module1_fig2_case\": {{\"name\":\"n7_bimodal_L02_4235_5\",\"L\":0.2,\"sdp_primal\":{:.12},\"sdp_dual\":{:.12},\"gap\":{:.3e},\"e_disc_hull\":{:.12},\"hull_diff\":{:.3e},\"picone_tr\":{:.12},\"picone_lmax\":{:.12},\"lam_star\":{:.10},\"e_cont\":{:.10},\"mu\":[",
        sdp4.primal_obj, sdp4.dual_obj, sdp4.gap, hull4.e_joint, hull_diff4, tr4, lmax4, hull4.lam_star, hull4.e_cont
    ).unwrap();
    for (i, &mv) in mu_n7_4.iter().enumerate() {
        if i > 0 { write!(json, ",").unwrap(); }
        write!(json, "{:.4}", mv).unwrap();
    }
    write!(json, "],\"f_hull\":[").unwrap();
    for (i, &fv) in hull4.f_vals.iter().enumerate() {
        if i > 0 { write!(json, ",").unwrap(); }
        write!(json, "{:.8}", fv).unwrap();
    }
    write!(json, "],\"g_star\":[").unwrap();
    for (i, &gv) in hull4.g_star.iter().enumerate() {
        if i > 0 { write!(json, ",").unwrap(); }
        write!(json, "{:.8}", gv).unwrap();
    }
    writeln!(json, "]}},").unwrap();

    // Continuous Picone measure verification on 250-point grid across 4 regimes
    let cont_regimes: Vec<(&str, f64, f64, f64, f64)> = vec![
        ("interior_arc", 100.0, 6.0, 6.0, 0.25),
        ("active_left_end", 100.0, 12.0, 4.0, 0.08),
        ("active_both_ends", 100.0, 12.0, 12.0, 0.05),
        ("degenerate_triangle", 100.0, 12.0, 72.0, 0.02),
    ];
    println!("  -- Continuous Picone measure check (M_grid = 250 equal intervals) --");
    writeln!(json, "  \"module1_continuous\": [").unwrap();
    for (idx, &(rname, t_tot, a, b, l_cap)) in cont_regimes.iter().enumerate() {
        let n_bins = 250usize;
        let dt = t_tot / n_bins as f64;
        let c = t_tot - b;
        let (e_cont, lam) = joint_coord_bound(t_tot, a, b, l_cap);
        // Construct discrete grid approximating the continuous measure on [a, c]
        let tau = 2.0 * lam;
        let t_l = a.max(tau);
        let t_r = c.min(t_tot - tau);
        let mut g_tot = 0.0;
        let mut tr_nu = 0.0;
        // Build knots so a and c sit on grid boundaries (actually exact endpoints on 250-pt grid)
        let mut knots = vec![0.0_f64];
        for i in 1..n_bins {
            let x = i as f64 * dt;
            if x > a + 1e-9 && x < c - 1e-9 {
                knots.push(x);
            }
        }
        knots.push(a);
        if c > a + 1e-9 {
            knots.push(c);
        }
        if lam > 0.0 && tau > a + 1e-9 && tau < c - 1e-9 {
            knots.push(tau);
        }
        if lam > 0.0 && t_tot - tau > a + 1e-9 && t_tot - tau < c - 1e-9 {
            knots.push(t_tot - tau);
        }
        knots.push(t_tot);
        knots.sort_by(|x, y| x.partial_cmp(y).unwrap());
        knots.dedup_by(|x, y| (*x - *y).abs() < 1e-10);
        let m_g = knots.len() - 1;
        let mu_g: Vec<f64> = (0..m_g).map(|i| knots[i + 1] - knots[i]).collect();
        // Evaluate exact obs_profile on knots, extract Picone weights g_k
        let f_g: Vec<f64> = knots.iter().map(|&tk| obs_profile(t_tot, a, b, lam, tk)).collect();
        let mut e_obs_g = 0.0;
        for i in 0..m_g {
            let df = f_g[i + 1] - f_g[i];
            e_obs_g += df * df / mu_g[i];
        }
        // Compute exact continuous Picone measure weights (Dirac at t_l, t_r + density on (t_l, t_r))
        let mut g_k = vec![0.0; m_g + 1];
        let is_degen_peak = e_cont > 0.0 && (obs_dirichlet_energy(t_tot, a, b, lam) < 1e-11);
        if is_degen_peak {
            let t_pk = if c < 2.0 * lam { c } else { a };
            g_tot = l_cap;
            tr_nu = l_cap * q_fn(t_tot, t_pk);
        } else {
            for k in 1..m_g {
                if knots[k] >= a - 1e-9 && knots[k] <= c + 1e-9 && f_g[k] > 1e-14 {
                    let sl = (f_g[k] - f_g[k - 1]) / mu_g[k - 1];
                    let sr = (f_g[k + 1] - f_g[k]) / mu_g[k];
                    let gk = ((sl - sr) / f_g[k]).max(0.0);
                    g_k[k] = gk;
                    g_tot += gk;
                    tr_nu += gk * q_fn(t_tot, knots[k]);
                }
            }
        }
        // Check discrete 60-bin operator lambda_max via Jacobi
        let (tr_check, lmax_check) = if is_degen_peak {
            let t_pk = if c < 2.0 * lam { c } else { a };
            let q_pk = q_fn(t_tot, t_pk);
            (l_cap * q_pk, l_cap * q_pk)
        } else {
            let nb2 = 60usize;
            let mut kn2 = Vec::new();
            for i in 0..=nb2 {
                kn2.push(t_tot * i as f64 / nb2 as f64);
            }
            kn2.push(a);
            if c > a + 1e-9 { kn2.push(c); }
            if lam > 0.0 && tau > a + 1e-9 && tau < c - 1e-9 { kn2.push(tau); }
            if lam > 0.0 && t_tot - tau > a + 1e-9 && t_tot - tau < c - 1e-9 { kn2.push(t_tot - tau); }
            kn2.sort_by(|x, y| x.partial_cmp(y).unwrap());
            kn2.dedup_by(|x, y| (*x - *y).abs() < 1e-10);
            let m2 = kn2.len() - 1;
            let mu2: Vec<f64> = (0..m2).map(|i| kn2[i + 1] - kn2[i]).collect();
            let f2: Vec<f64> = kn2.iter().map(|&tk| obs_profile(t_tot, a, b, lam, tk)).collect();
            let proj2 = OrthoProj::new(&mu2);
            let mut v2 = Vec::new();
            let mut g2 = Vec::new();
            let mut mask = vec![false; m2];
            for k in 1..m2 {
                if kn2[k] >= a - 1e-9 && kn2[k] <= c + 1e-9 && f2[k] > 1e-14 {
                    let sl = (f2[k] - f2[k - 1]) / mu2[k - 1];
                    let sr = (f2[k + 1] - f2[k]) / mu2[k];
                    let gk = ((sl - sr) / f2[k]).max(0.0);
                    if gk > 0.0 {
                        mask.fill(false);
                        for i in 0..k { mask[i] = true; }
                        let (vv, _) = proj2.project_cut(&mu2, &mask);
                        v2.push(vv);
                        g2.push(gk);
                    }
                }
            }
            eval_operator_stats(proj2.d, &v2, &g2)
        };
        let _ = (t_l, t_r, e_obs_g, tr_check);
        println!(
            "    {:20} T={:.0} A={:.0} B={:.0} L={:.2} lam*={:.4} E_joint={:.8} tr_nu250={:.8} diff={:.2e} lmax60={:.10}",
            rname, t_tot, a, b, l_cap, lam, e_cont, tr_nu, (tr_nu - e_cont).abs(), lmax_check
        );
        let comma = if idx + 1 == cont_regimes.len() { "" } else { "," };
        writeln!(
            json,
            "    {{\"name\":\"{}\",\"T\":{:.1},\"A\":{:.1},\"B\":{:.1},\"L\":{:.4},\"lam_star\":{:.8},\"e_joint\":{:.10},\"tr_nu_250\":{:.10},\"sum_g_250\":{:.8},\"diff_250\":{:.3e},\"lmax_60\":{:.10}}}{}",
            rname, t_tot, a, b, l_cap, lam, e_cont, tr_nu, g_tot, (tr_nu - e_cont).abs(), lmax_check, comma
        ).unwrap();
    }
    writeln!(json, "  ],").unwrap();

    assert!(max_sdp_gap < 1e-8, "SDP duality gap too large: {:.3e}", max_sdp_gap);
    assert!(max_hull_diff < 1e-7, "Discrete hull vs SDP mismatch: {:.3e}", max_hull_diff);
    assert!(max_lmax_excess < 1e-8, "Discrete Picone lmax exceeded 1: {:.3e}", max_lmax_excess);
    (max_sdp_gap, max_hull_diff, max_lmax_excess)
}

// ---------------------------------------------------------------------------
// Module 2: Explicit n-Dim Single-Coordinate Upper Bounds e(l_1^n) <= M(n)
// ---------------------------------------------------------------------------

fn gallinger_rules_out(n: usize, s: usize) -> bool {
    let target = (2 * n + s - 1) as f64 / n as f64;
    let m_lo = 2.0;
    let m_hi = 2.0 * (n - 1) as f64;
    // Maximize (target - a(R)) / b(R) over R > 1 to get exact critical Phi_crit(target)
    let (neg_phi_crit, _) = golden_min(
        |r| -(target - a_fn(r)) / b_fn(r),
        1.05,
        200.0,
        70,
    );
    let phi_crit = -neg_phi_crit;
    // Check if there exists (M, w) with Phi(n, s, M, w) >= phi_crit and E_end >= target
    let steps = 250;
    for im in 0..=steps {
        let m_val = m_lo + (m_hi - m_lo) * (im as f64 / steps as f64);
        let w_lo = 2.0 / m_val;
        let alpha = alpha_fn(m_val);
        for iw in 0..=steps {
            let w = w_lo + (1.0 - w_lo) * (iw as f64 / steps as f64);
            let phi = (2.0 * n as f64 * w + 2.0 * s as f64 / m_val) * h_fn(w);
            if phi >= phi_crit {
                let z = m_val * w;
                let g = (((2 * n - 1) as f64 * z + 2.0 * (s - 1) as f64) / 4.0).ln() - (z - 2.0) * alpha;
                let e_end = 1.0 + 0.5 * g;
                if e_end >= target {
                    return false;
                }
            }
        }
    }
    true
}

/// Evaluate Lagrangian dual bound over (u_-, u_+) in [2, M]^2 with E[(u_-+u_+)/2] = z,
/// and for s >= 2 also E[min(1/u_-, 1/u_+, 2/M)] >= 1/n.
fn ejoint_dual_at(
    n: usize,
    s: usize,
    m_val: f64,
    z: f64,
    u_steps: usize,
) -> f64 {
    let t_cap = 2.0 * n as f64 * z + 2.0 * s as f64;
    let l_min = 1.0 / n as f64;
    // Precompute E_joint and L on symmetric upper triangle i <= j of [2, M]^2
    let mut grid_u = vec![0.0; u_steps + 1];
    for i in 0..=u_steps {
        grid_u[i] = 2.0 + (m_val - 2.0) * (i as f64 / u_steps as f64);
    }
    let mut vals = Vec::with_capacity((u_steps + 1) * (u_steps + 2) / 2);
    let mut ls = Vec::with_capacity((u_steps + 1) * (u_steps + 2) / 2);
    let mut means = Vec::with_capacity((u_steps + 1) * (u_steps + 2) / 2);
    let inv_m2 = 2.0 / m_val;
    for i in 0..=u_steps {
        let um = grid_u[i];
        let inv_um = 1.0 / um;
        for j in i..=u_steps {
            let up = grid_u[j];
            let l_cap = inv_um.min(1.0 / up).min(inv_m2);
            let (ev, _) = joint_coord_bound(t_cap, um + 2.0, up + 2.0, l_cap);
            vals.push(ev);
            ls.push(l_cap);
            means.push(0.5 * (um + up) - z);
        }
    }
    let eval_beta = |beta: f64, gamma: f64| -> f64 {
        let mut mx = f64::NEG_INFINITY;
        for idx in 0..vals.len() {
            let v = vals[idx] - beta * means[idx] + gamma * (ls[idx] - l_min);
            if v > mx {
                mx = v;
            }
        }
        mx
    };
    if s == 1 {
        let (dual, _) = golden_min(|beta| eval_beta(beta, 0.0), -0.8, 0.8, 48);
        return dual;
    }
    // 2D convex minimization over (beta in [-0.8, 0.8], gamma >= 0) via coarse + coordinate refinement
    let (mut best, mut best_b) = golden_min(|beta| eval_beta(beta, 0.0), -0.8, 0.8, 36);
    let mut best_g = 0.0;
    for ig in 1..=12 {
        let g = (ig as f64 / 12.0).powi(2) * 4.0;
        let (d_val, b_opt) = golden_min(|beta| eval_beta(beta, g), -0.8, 0.8, 30);
        if d_val < best {
            best = d_val;
            best_b = b_opt;
            best_g = g;
        }
    }
    // Alternating local polish
    let mut step_g = 0.4;
    for _ in 0..8 {
        for &dg in &[-step_g, step_g] {
            let g = (best_g + dg).max(0.0);
            let (d_val, b_opt) = golden_min(|beta| eval_beta(beta, g), (best_b - 0.15).max(-1.0), (best_b + 0.15).min(1.0), 28);
            if d_val < best {
                best = d_val;
                best_b = b_opt;
                best_g = g;
            }
        }
        step_g *= 0.5;
    }
    best
}

fn ejoint_max_dual(n: usize, s: usize, mz_steps: usize, u_steps: usize) -> (f64, f64, f64) {
    let m_max = 2.0 * (n - 1) as f64;
    let mut best = f64::NEG_INFINITY;
    let mut best_m = 2.0;
    let mut best_z = 2.0;
    // Focus M across [2, m_max] and z across [2, M]
    for im in 0..=mz_steps {
        let frac = im as f64 / mz_steps as f64;
        // Mild clustering toward smaller M where peak occurs for large n
        let m_val = 2.0 + (m_max - 2.0) * (0.45 * frac + 0.55 * frac * frac);
        if m_val < 2.0 + 1e-9 {
            let v = ejoint_dual_at(n, s, 2.0, 2.0, 1);
            if v > best {
                best = v;
                best_m = 2.0;
                best_z = 2.0;
            }
            continue;
        }
        for iz in 0..=mz_steps {
            let z = 2.0 + (m_val - 2.0) * (iz as f64 / mz_steps as f64);
            let v = ejoint_dual_at(n, s, m_val, z, u_steps);
            if v > best {
                best = v;
                best_m = m_val;
                best_z = z;
            }
        }
    }
    // Fine local refinement around best (M, z)
    let mut dm = (m_max - 2.0) / mz_steps as f64;
    let mut dz = (best_m - 2.0).max(0.5) / mz_steps as f64;
    for _ in 0..4 {
        let m0 = best_m;
        let z0 = best_z;
        for im in -2..=2 {
            let m_val = (m0 + im as f64 * dm).clamp(2.0, m_max);
            for iz in -2..=2 {
                let z = (z0 + iz as f64 * dz).clamp(2.0, m_val);
                let v = ejoint_dual_at(n, s, m_val, z, u_steps);
                if v > best {
                    best = v;
                    best_m = m_val;
                    best_z = z;
                }
            }
        }
        dm *= 0.4;
        dz *= 0.4;
    }
    (best, best_m, best_z)
}

fn ejoint_max_sym(n: usize, s: usize) -> (f64, f64, f64) {
    let m_max = 2.0 * (n - 1) as f64;
    let mut best = f64::NEG_INFINITY;
    let mut best_m = 2.0;
    let mut best_z = 2.0;
    let steps = 80;
    for im in 0..=steps {
        let m_val = 2.0 + (m_max - 2.0) * (im as f64 / steps as f64);
        for iz in 0..=steps {
            let z = 2.0 + (m_val - 2.0) * (iz as f64 / steps as f64);
            let t_cap = 2.0 * n as f64 * z + 2.0 * s as f64;
            let l_cap = (1.0 / z).min(2.0 / m_val);
            let (ev, _) = joint_coord_bound(t_cap, z + 2.0, z + 2.0, l_cap);
            if ev > best {
                best = ev;
                best_m = m_val;
                best_z = z;
            }
        }
    }
    (best, best_m, best_z)
}

fn run_module2(json: &mut String) -> (f64, f64) {
    println!("\n=== Module 2: Explicit n-Dim Single-Coordinate Upper Bounds ===");
    let ns: Vec<usize> = vec![5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 20, 25, 30, 40, 50, 75, 100];
    writeln!(json, "  \"module2_ndim_bounds\": [").unwrap();

    for (idx, &n) in ns.iter().enumerate() {
        // Gallinger smallest m = 2n + s ruled out
        let mut s_gal = 1usize;
        while !gallinger_rules_out(n, s_gal) {
            s_gal += 1;
            if s_gal > n * 10 {
                break;
            }
        }
        let m_gal = 2 * n + s_gal - 1;

        // Unified E_joint smallest m = 2n + s ruled out (binary search; monotonic in s)
        let mz_s = if n <= 20 { 32 } else { 22 };
        let u_s = if n <= 20 { 22 } else { 16 };
        let (dual_at_2n1, _, _) = ejoint_max_dual(n, 1, mz_s, u_s);
        let mut s_ej = 1usize;
        let mut dual_at_ruleout = dual_at_2n1;
        if dual_at_2n1 >= (2 * n) as f64 / n as f64 {
            let mut lo = 1usize; // known infeasible (dual >= target)
            let mut hi = 2usize;
            loop {
                let target = (2 * n + hi - 1) as f64 / n as f64;
                let (dval, _, _) = ejoint_max_dual(n, hi, mz_s, u_s);
                if dval < target || hi > n * 10 {
                    dual_at_ruleout = dval;
                    break;
                }
                lo = hi;
                hi *= 2;
            }
            while lo + 1 < hi {
                let mid = (lo + hi) / 2;
                let target = (2 * n + mid - 1) as f64 / n as f64;
                let (dval, _, _) = ejoint_max_dual(n, mid, mz_s, u_s);
                if dval < target {
                    hi = mid;
                    dual_at_ruleout = dval;
                } else {
                    lo = mid;
                }
            }
            s_ej = hi;
        }
        let m_ej = 2 * n + s_ej - 1;
        let (sym_2n1, sym_m, sym_z) = ejoint_max_sym(n, 1);
        let asymp_ref = 0.5 * (n as f64).ln() + 2.0_f64.ln() + 0.5;
        let ratio = m_ej as f64 / (n as f64 * (n as f64).ln());

        println!(
            "  n={:3}  M_gal={:3}  M_Ej={:3}  E_sym={:.5} (M={:.2},z={:.2})  E_dual(2n+1)={:.5}  E_dual(ruleout)={:.5}  M_Ej/(n ln n)={:.4}  gap_asymp={:+.4}",
            n, m_gal, m_ej, sym_2n1, sym_m, sym_z, dual_at_2n1, dual_at_ruleout, ratio, sym_2n1 - asymp_ref
        );
        let comma = if idx + 1 == ns.len() { "" } else { "," };
        writeln!(
            json,
            "    {{\"n\":{},\"m_gallinger\":{},\"m_ejoint\":{},\"s_ejoint\":{},\"e_sym_2n1\":{:.8},\"sym_m\":{:.4},\"sym_z\":{:.4},\"e_dual_2n1\":{:.8},\"e_dual_ruleout\":{:.8},\"target_ruleout\":{:.8},\"ratio_nlnn\":{:.6},\"asymp_ref\":{:.6}}}{}",
            n, m_gal, m_ej, s_ej, sym_2n1, sym_m, sym_z, dual_at_2n1, dual_at_ruleout, (2 * n + s_ej - 1) as f64 / n as f64, ratio, asymp_ref, comma
        ).unwrap();
    }
    writeln!(json, "  ],").unwrap();

    // Extra-fine certificate scan for n = 7, m = 16 (s = 2, target = 15/7 = 2.14285714)
    println!("  -- Fine certificate scan: n = 7, m = 16 (s = 2, target = 15/7 = {:.8}) --", 15.0 / 7.0);
    let (fine_val, fine_m, fine_z) = ejoint_max_dual(7, 2, 100, 50);
    let n7_m16_dual = fine_val;
    let n7_m16_margin = 15.0 / 7.0 - fine_val;
    println!(
        "    max E_dual(n=7, m=16) = {:.8} at M={:.4}, z={:.4}  (margin below 15/7 = {:.8})",
        fine_val, fine_m, fine_z, n7_m16_margin
    );
    writeln!(
        json,
        "  \"module2_n7_m16_fine\": {{\"dual_max\":{:.10},\"target\":{:.10},\"margin\":{:.10},\"M\":{:.6},\"z\":{:.6},\"mz_steps\":100,\"u_steps\":50}},",
        fine_val, 15.0 / 7.0, n7_m16_margin, fine_m, fine_z
    ).unwrap();
    assert!(n7_m16_dual < 15.0 / 7.0, "E_joint did not rule out m = 16 at n = 7!");
    (n7_m16_dual, n7_m16_margin)
}

// ---------------------------------------------------------------------------
// Module 3: Exact k-Coordinate Disjoint-Block Coupling Barrier for General n
// ---------------------------------------------------------------------------

/// Compute exact optimal block trace via h-dim SDP:
///   max_{tg_2..tg_h >= 0} sum_{r=2}^h tg_r * 2r * (1 - r/m)
///   s.t. sum_{r=2}^h tg_r w_r w_r^T <= I_h  (w_r = 1_{1..r}),  sum tg_r <= 0.5
fn block_sdp_opt(m: usize, h: usize) -> (f64, Vec<f64>, f64) {
    assert!(h >= 2);
    let mut vecs = Vec::with_capacity(h - 1);
    let mut c = Vec::with_capacity(h - 1);
    let mut coord_of = Vec::with_capacity(h - 1);
    for r in 2..=h {
        let mut w = vec![0.0; h];
        for i in 0..r {
            w[i] = 1.0;
        }
        vecs.push(w);
        c.push(2.0 * r as f64 * (1.0 - r as f64 / m as f64));
        coord_of.push(0);
    }
    let res = solve_cut_sdp(h, &vecs, &c, &coord_of, &[0.5], 1e-10);
    (res.primal_obj, res.g, res.dual_obj)
}

/// Evaluate analytical baseline F_r = sqrt(r) (F_0 = 0, F_1 = F_2 / 2, Neumann F_{h+1} = F_h).
fn block_sqrt_baseline(m: usize, h: usize) -> (f64, Vec<f64>) {
    let mut f = vec![0.0; h + 1];
    for r in 2..=h {
        f[r] = (r as f64).sqrt();
    }
    f[1] = 0.5 * f[2];
    let mut tg = vec![0.0; h - 1];
    let mut sum_tg = 0.0;
    for r in 2..=h {
        let sl = f[r] - f[r - 1];
        let sr = if r < h { f[r + 1] - f[r] } else { 0.0 };
        let g = ((sl - sr) / f[r]).max(0.0);
        tg[r - 2] = g;
        sum_tg += g;
    }
    // Scale down only if sum_tg > 0.5 (never happens for sqrt(r), kept safe)
    if sum_tg > 0.5 {
        let sc = 0.5 / sum_tg;
        for g in &mut tg {
            *g *= sc;
        }
    }
    let mut tr = 0.0;
    for r in 2..=h {
        tr += tg[r - 2] * 2.0 * r as f64 * (1.0 - r as f64 / m as f64);
    }
    (tr, tg)
}

/// Assemble full m x m sum S_k = sum_{j=1}^k L_j for equal-mass mu_i = 2 and verify lambda_max(S_k) <= 1.
fn verify_full_block_matrix(m: usize, k: usize, h: usize, tg: &[f64]) -> (f64, f64, f64) {
    let mu = vec![2.0; m];
    let proj = OrthoProj::new(&mu);
    let d = proj.d;
    let mut s_mat = vec![0.0; d * d];
    let mut mask = vec![false; m];
    let has_leftovers = m > 2 * k * h;
    let mut max_span = 0.0_f64;
    let mut total_tr = 0.0_f64;

    for j in 0..k {
        let base = j * 2 * h;
        let mut span_j = 0.0;
        for r in 2..h {
            let g_half = 0.5 * tg[r - 2];
            if g_half <= 0.0 {
                continue;
            }
            span_j += 2.0 * g_half;
            // Negative-side cut: first r points of block j
            mask.fill(false);
            for s in 0..r {
                mask[base + s] = true;
            }
            let (vn, qn) = proj.project_cut(&mu, &mask);
            total_tr += g_half * qn;
            for a in 0..d {
                let ga = g_half * vn[a];
                for b in 0..d {
                    s_mat[a * d + b] += ga * vn[b];
                }
            }
            // Positive-side cut: complement of last r points of block j
            mask.fill(true);
            for s in 0..r {
                mask[base + 2 * h - 1 - s] = false;
            }
            let (vp, qp) = proj.project_cut(&mu, &mask);
            total_tr += g_half * qp;
            for a in 0..d {
                let ga = g_half * vp[a];
                for b in 0..d {
                    s_mat[a * d + b] += ga * vp[b];
                }
            }
        }
        // Center cut(s) r = h
        let gh = tg[h - 2];
        if has_leftovers {
            let g_half = 0.5 * gh;
            span_j += 2.0 * g_half;
            mask.fill(false);
            for s in 0..h {
                mask[base + s] = true;
            }
            let (vn, qn) = proj.project_cut(&mu, &mask);
            total_tr += g_half * qn;
            for a in 0..d {
                let ga = g_half * vn[a];
                for b in 0..d {
                    s_mat[a * d + b] += ga * vn[b];
                }
            }
            mask.fill(true);
            for s in 0..h {
                mask[base + h + s] = false;
            }
            let (vp, qp) = proj.project_cut(&mu, &mask);
            total_tr += g_half * qp;
            for a in 0..d {
                let ga = g_half * vp[a];
                for b in 0..d {
                    s_mat[a * d + b] += ga * vp[b];
                }
            }
        } else {
            span_j += gh;
            mask.fill(false);
            for s in 0..h {
                mask[base + s] = true;
            }
            let (vc, qc) = proj.project_cut(&mu, &mask);
            total_tr += gh * qc;
            for a in 0..d {
                let ga = gh * vc[a];
                for b in 0..d {
                    s_mat[a * d + b] += ga * vc[b];
                }
            }
        }
        if span_j > max_span {
            max_span = span_j;
        }
    }
    let eigs = sym_eigenvalues(&s_mat, d);
    let lmax = *eigs.last().unwrap_or(&0.0);
    (total_tr / k as f64, lmax, max_span)
}

fn run_module3(json: &mut String) -> f64 {
    println!("\n=== Module 3: Exact k-Coordinate Coupling Barrier for General n ===");
    let mut max_block_lmax = 0.0_f64;

    // 1. Fixed k sweep across n
    let fixed_ks = [1usize, 2, 3, 4, 8];
    let fixed_ns = [7usize, 8, 9, 10, 12, 14, 16, 20, 30, 50, 100, 200, 500, 1000];
    writeln!(json, "  \"module3_fixed_k\": [").unwrap();
    let mut first = true;
    for &k in &fixed_ks {
        for &n in &fixed_ns {
            let m = 2 * n + 1;
            let h = m / (2 * k);
            if h < 2 {
                continue;
            }
            let (tr_sqrt, tg_sqrt) = block_sqrt_baseline(m, h);
            let (tr_opt, tg_opt, dual_opt) = if h <= 60 {
                block_sdp_opt(m, h)
            } else {
                // For very large h, evaluate discrete concave hull baseline with exact lambda optimization!
                // Construct 1D block mass vector of length h+1: [2, 2, ..., 2] with Neumann end = giant mass.
                // Instead, use exact 1D Neumann concave hull optimization directly!
                let (tr_n, tg_n) = block_neumann_hull(m, h);
                (tr_n, tg_n, tr_n)
            };
            let mut lmax_chk = -1.0_f64;
            let mut span_chk = -1.0_f64;
            if n <= 30 {
                let (tr_mat, lmax, mspan) = verify_full_block_matrix(m, k, h, &tg_opt);
                assert!((tr_mat - tr_opt).abs() < 1e-7, "Block matrix trace mismatch {} vs {}", tr_mat, tr_opt);
                assert!(lmax <= 1.0 + 1e-9, "Block lambda_max exceeded 1: {} at n={}, k={}", lmax, n, k);
                assert!(mspan <= 0.5 + 1e-10, "Block span exceeded 0.5: {} at n={}, k={}", mspan, n, k);
                max_block_lmax = max_block_lmax.max(lmax);
                lmax_chk = lmax;
                span_chk = mspan;
            }
            let _ = (tg_sqrt, dual_opt);
            if k == 1 || (k == 2 && n <= 100) || (k == 4 && (n == 16 || n == 50 || n == 200 || n == 1000)) || (k == 8 && n >= 50) {
                println!(
                    "  k={} n={:4} h={:4} tr_sqrt={:.5} tr_opt={:.5} lmax_chk={:.6}",
                    k, n, h, tr_sqrt, tr_opt, lmax_chk
                );
            }
            if !first { writeln!(json, ",").unwrap(); }
            first = false;
            write!(
                json,
                "    {{\"k\":{},\"n\":{},\"m\":{},\"h\":{},\"tr_sqrt\":{:.8},\"tr_opt\":{:.8},\"lmax_verified\":{:.10},\"span_verified\":{:.10}}}",
                k, n, m, h, tr_sqrt, tr_opt, lmax_chk, span_chk
            ).unwrap();
        }
    }
    writeln!(json, "\n  ],").unwrap();

    // 2. Fractional k sweep for phase diagram + k_max(n)
    let frac_ns = [7usize, 10, 15, 20, 30, 50, 100, 200, 500];
    writeln!(json, "  \"module3_phase_diagram\": [").unwrap();
    let mut kmax_rows: Vec<(usize, usize, usize, f64, f64, f64)> = Vec::new();
    let mut first_p = true;
    for &n in &frac_ns {
        let m = 2 * n + 1;
        let k_hi = m / 4;
        let mut k_max = 0usize;
        let mut tr_at_kmax = 0.0;
        let mut tr_at_next = 0.0;
        // Sample k across [1, k_hi] (all k if n <= 50, log+dense near n/3 otherwise)
        let mut ks: Vec<usize> = Vec::new();
        if k_hi <= 35 {
            ks = (1..=k_hi).collect();
        } else {
            for k in 1..=12 { ks.push(k); }
            for i in 1..=18 {
                let kv = ((12.0 * (k_hi as f64 / 12.0).powf(i as f64 / 18.0)).round() as usize).clamp(1, k_hi);
                ks.push(kv);
            }
            for dk in -4..=4 {
                let kv = ((m / 6) as isize + dk).clamp(1, k_hi as isize) as usize;
                ks.push(kv);
            }
            ks.sort();
            ks.dedup();
        }
        // Compute exact k_max by checking k around m/6 (and all small k)
        let mut found_threshold = false;
        let mut prev_tr = 0.0;
        let k_check_lo = (m / 6).saturating_sub(5).max(1);
        let k_check_hi = (m / 6 + 5).min(k_hi);
        for kv in k_check_lo..=k_check_hi {
            let hv = m / (2 * kv);
            let (trv, _, _) = if hv <= 60 { block_sdp_opt(m, hv) } else { let (t, g) = block_neumann_hull(m, hv); (t, g, t) };
            if trv > 2.0 {
                k_max = kv;
                tr_at_kmax = trv;
                found_threshold = true;
            } else if found_threshold && tr_at_next == 0.0 {
                tr_at_next = trv;
            }
            let _ = prev_tr;
            prev_tr = trv;
        }
        if !found_threshold {
            // Check downward from k_check_lo - 1
            for kv in (1..k_check_lo).rev() {
                let hv = m / (2 * kv);
                let (trv, _, _) = if hv <= 60 { block_sdp_opt(m, hv) } else { let (t, g) = block_neumann_hull(m, hv); (t, g, t) };
                if trv > 2.0 {
                    k_max = kv;
                    tr_at_kmax = trv;
                    break;
                }
                tr_at_next = trv;
            }
        }
        // Also check the exact block matrix for n=7,10,15,20,30 at k=k_max
        if k_max > 0 && n <= 30 {
            let hv = m / (2 * k_max);
            let (_, tg, _) = block_sdp_opt(m, hv);
            let (tr_mat, lmax, mspan) = verify_full_block_matrix(m, k_max, hv, &tg);
            assert!(lmax <= 1.0 + 1e-9, "lmax {} > 1 at n={} k_max={}", lmax, n, k_max);
            assert!(mspan <= 0.5 + 1e-10);
            max_block_lmax = max_block_lmax.max(lmax);
            tr_at_kmax = tr_mat;
        }
        println!(
            "  Phase n={:3} (m={:4}): k_max={:3} (h={:2}, k_max/n={:.4})  tr(k_max)={:.6}  tr(k_max+1)={:.6}",
            n, m, k_max, if k_max > 0 { m / (2 * k_max) } else { 0 }, k_max as f64 / n as f64, tr_at_kmax, tr_at_next
        );
        kmax_rows.push((n, m, k_max, k_max as f64 / n as f64, tr_at_kmax, tr_at_next));

        for &kv in &ks {
            let hv = m / (2 * kv);
            let (trv, _, _) = if hv <= 60 { block_sdp_opt(m, hv) } else { let (t, g) = block_neumann_hull(m, hv); (t, g, t) };
            if !first_p { writeln!(json, ",").unwrap(); }
            first_p = false;
            write!(
                json,
                "    {{\"n\":{},\"k\":{},\"k_over_n\":{:.6},\"h\":{},\"tr_opt\":{:.8}}}",
                n, kv, kv as f64 / n as f64, hv, trv
            ).unwrap();
        }
    }
    writeln!(json, "\n  ],").unwrap();

    writeln!(json, "  \"module3_kmax_summary\": [").unwrap();
    for (idx, &(n, m, k_max, alpha, tr_k, tr_n)) in kmax_rows.iter().enumerate() {
        let comma = if idx + 1 == kmax_rows.len() { "" } else { "," };
        writeln!(
            json,
            "    {{\"n\":{},\"m\":{},\"k_max\":{},\"alpha\":{:.6},\"tr_kmax\":{:.8},\"tr_next\":{:.8}}}{}",
            n, m, k_max, alpha, tr_k, tr_n, comma
        ).unwrap();
    }
    writeln!(json, "  ],").unwrap();
    max_block_lmax
}

/// Fast exact concave-hull solver for the Neumann h-block problem (for h > 60).
fn block_neumann_hull(m: usize, h: usize) -> (f64, Vec<f64>) {
    let eval_lam = |lam: f64| -> (f64, Vec<f64>) {
        // Points (r, phi_r) for r = 0..=h with phi_0 = phi_1 = 0, phi_r = sqrt((2r(1-r/m) - lam)_+).
        // Neumann right boundary: replace monotone decreasing tail by horizontal ray (keep max!).
        let mut phi = vec![0.0; h + 1];
        let mut max_phi = 0.0_f64;
        for r in 2..=h {
            let q = 2.0 * r as f64 * (1.0 - r as f64 / m as f64);
            let p = (q - lam).max(0.0).sqrt();
            if p > max_phi {
                max_phi = p;
            }
            phi[r] = p;
        }
        // Upper concave hull with right flat cap at running max? Just build hull of (0,0),(1,0),(2..h, phi) plus (h+1e6, max_phi)
        let mut hull: Vec<usize> = Vec::with_capacity(h + 2);
        for r in 0..=h {
            while hull.len() >= 2 {
                let i = hull[hull.len() - 2];
                let j = hull[hull.len() - 1];
                let s1 = (phi[j] - phi[i]) * (r as f64 - j as f64);
                let s2 = (phi[r] - phi[j]) * (j as f64 - i as f64);
                if s1 <= s2 + 1e-14 {
                    hull.pop();
                } else {
                    break;
                }
            }
            hull.push(r);
        }
        // Enforce nondecreasing hull (Neumann right boundary: slope >= 0)
        while hull.len() >= 2 {
            let i = hull[hull.len() - 2];
            let j = hull[hull.len() - 1];
            if phi[j] < phi[i] {
                hull.pop();
            } else {
                break;
            }
        }
        let mut f = vec![0.0; h + 1];
        for win in hull.windows(2) {
            let a = win[0];
            let b = win[1];
            let dt = (b - a) as f64;
            for r in a..=b {
                f[r] = phi[a] + (r - a) as f64 / dt * (phi[b] - phi[a]);
            }
        }
        let last = *hull.last().unwrap();
        for r in last..=h {
            f[r] = phi[last];
        }
        let mut e_obs = 0.0;
        for r in 1..=h {
            let df = f[r] - f[r - 1];
            e_obs += df * df;
        }
        let mut tg = vec![0.0; h - 1];
        for &r in &hull {
            if r >= 2 && f[r] > 1e-14 {
                let sl = f[r] - f[r - 1];
                let sr = if r < h { f[r + 1] - f[r] } else { 0.0 };
                tg[r - 2] = ((sl - sr) / f[r]).max(0.0);
            }
        }
        (e_obs + lam * 0.5, tg)
    };
    let (v, lam) = golden_min(|l| eval_lam(l).0, 0.0, 0.5 * m as f64, 70);
    let (_, tg) = eval_lam(lam);
    (v, tg)
}

// ---------------------------------------------------------------------------
// Module 4: Multi-Coordinate Joint SDP Probing Past k = 1 at n = 7 (m = 15)
// ---------------------------------------------------------------------------

/// Build multi-coordinate cut matrix for `k` coordinates sharing the same 15-point mass vector `mu`.
/// Each coordinate `j` is specified by a permutation `perm[0..15]` of indices `0..15`.
fn eval_multi_coord_sdp(
    mu: &[f64],
    proj: &OrthoProj,
    perms: &[Vec<usize>],
    l_caps: &[f64],
    compute_overlap: bool,
) -> (f64, Vec<f64>, Vec<f64>, f64, f64, f64) {
    let m = mu.len();
    let k_coords = perms.len();
    let mut vecs = Vec::with_capacity(k_coords * (m - 3));
    let mut c = Vec::with_capacity(k_coords * (m - 3));
    let mut coord_of = Vec::with_capacity(k_coords * (m - 3));
    let mut mask = vec![false; m];
    for j in 0..k_coords {
        let pm = &perms[j];
        for cut_k in 2..=(m - 2) {
            mask.fill(false);
            for s in 0..cut_k {
                mask[pm[s]] = true;
            }
            let (v, qv) = proj.project_cut(mu, &mask);
            vecs.push(v);
            c.push(qv);
            coord_of.push(j);
        }
    }
    let res = solve_cut_sdp(proj.d, &vecs, &c, &coord_of, l_caps, 1e-9);
    let avg_tr = res.primal_obj / k_coords as f64;
    let mut frob_cross = 0.0;
    let mut frob_total_diag = 0.0;
    if compute_overlap {
        let d = proj.d;
        let mut l_mats = vec![vec![0.0; d * d]; k_coords];
        for a in 0..vecs.len() {
            let j = coord_of[a];
            let ga = res.g[a];
            let va = &vecs[a];
            for r in 0..d {
                let gar = ga * va[r];
                for col in 0..d {
                    l_mats[j][r * d + col] += gar * va[col];
                }
            }
        }
        let mut l_sum = vec![0.0; d * d];
        for j in 0..k_coords {
            let mut tr2 = 0.0;
            for idx in 0..(d * d) {
                tr2 += l_mats[j][idx] * l_mats[j][idx];
                l_sum[idx] += l_mats[j][idx];
            }
            frob_total_diag += tr2;
        }
        let mut tr_sum2 = 0.0;
        for idx in 0..(d * d) {
            tr_sum2 += l_sum[idx] * l_sum[idx];
        }
        frob_cross = (tr_sum2 - frob_total_diag).max(0.0);
    }
    (avg_tr, res.coord_traces, res.coord_spans, res.gap, res.l_max_eig, frob_cross)
}

/// Optimize `perms` for `k` coordinates keeping each coordinate's 2 owned endpoints fixed at slots `1` and `13`
/// and the unowned mass-2 tie points at slots `0` and `14` (distinct owned ends across all coordinates!).
fn optimize_multi_coord(
    mu: &[f64],
    owned_pairs: &[(usize, usize)],
    l_caps: &[f64],
    n_restarts: usize,
    seed: u64,
    do_local_swap: bool,
) -> (f64, f64, f64, f64, f64, Vec<f64>, Vec<Vec<usize>>, f64) {
    let m = mu.len();
    let k_coords = owned_pairs.len();
    let proj = OrthoProj::new(mu);
    let mut rng = Rng(seed);

    let mut best_avg = -1.0;
    let mut best_gap = 0.0;
    let mut best_lmax = 0.0;
    let mut best_cross = 0.0;
    let mut best_traces = Vec::new();
    let mut best_perms = Vec::new();
    let mut rand_sum = 0.0;
    let mut rand_cnt = 0usize;

    // Identify two unowned tie slots for each coordinate: prefer index 0 if it is unowned,
    // otherwise pick the lowest-index minimum-mass unowned point for slot 0 and another
    // distinct unowned index for slot m - 1.
    let make_random_perm = |rng: &mut Rng, (own_l, own_r): (usize, usize)| -> Vec<usize> {
        let mut others: Vec<usize> = (0..m).filter(|&i| i != own_l && i != own_r).collect();
        let mut p = vec![0usize; m];
        p[1] = own_l;
        p[m - 2] = own_r;
        let pos_end0 = others
            .iter()
            .position(|&i| i == 0)
            .unwrap_or_else(|| {
                let mut best_pos = 0usize;
                for pos in 1..others.len() {
                    if mu[others[pos]] < mu[others[best_pos]] - 1e-12 {
                        best_pos = pos;
                    }
                }
                best_pos
            });
        let end0 = others.swap_remove(pos_end0);
        rng.shuffle(&mut others);
        p[0] = end0;
        p[m - 1] = others[0];
        for s in 0..(m - 4) {
            p[2 + s] = others[1 + s];
        }
        let mut seen = vec![false; m];
        for &idx in &p {
            assert!(idx < m && !seen[idx], "make_random_perm produced non-bijection: {:?}", p);
            seen[idx] = true;
        }
        p
    };

    // Also include a baseline "orthogonal-ish" restart where we choose the second end as smallest mass (index 1 if not owned)
    for r in 0..n_restarts {
        let mut perms: Vec<Vec<usize>> = owned_pairs.iter().map(|&op| make_random_perm(&mut rng, op)).collect();
        let (mut cur, traces0, _, gap0, lmax0, _) = eval_multi_coord_sdp(mu, &proj, &perms, l_caps, false);
        rand_sum += cur;
        rand_cnt += 1;
        let mut cur_traces = traces0;
        let mut cur_gap = gap0;
        let mut cur_lmax = lmax0;

        if do_local_swap {
            // Coordinate-wise random/guided interior swaps (and end-slot swap) to push average trace UP
            let max_passes = if k_coords <= 2 { 25 } else if k_coords <= 4 { 16 } else { 10 };
            for _pass in 0..max_passes {
                let mut improved = false;
                let j = (rng.next_u64() as usize) % k_coords;
                let (own_l, own_r) = owned_pairs[j];
                // Try swapping two random interior positions (including slot 14, the second unowned end, or even flipping slot 0/14)
                let n_trials = if k_coords <= 2 { 14 } else { 8 };
                for _ in 0..n_trials {
                    let a = 2 + (rng.next_u64() as usize) % (m - 3); // 2..=13? wait: m-2 is own_r!
                    let a = if a == m - 2 { m - 1 } else { a };
                    let b = 2 + (rng.next_u64() as usize) % (m - 3);
                    let b = if b == m - 2 { m - 1 } else { b };
                    if a == b || perms[j][a] == own_l || perms[j][a] == own_r || perms[j][b] == own_l || perms[j][b] == own_r {
                        continue;
                    }
                    perms[j].swap(a, b);
                    let (cand, trc, _, gapc, lmaxc, _) = eval_multi_coord_sdp(mu, &proj, &perms, l_caps, false);
                    if cand > cur + 1e-6 {
                        cur = cand;
                        cur_traces = trc;
                        cur_gap = gapc;
                        cur_lmax = lmaxc;
                        improved = true;
                        break;
                    } else {
                        perms[j].swap(a, b);
                    }
                }
                if !improved && r == 0 {
                    // One exhaustive pass over coordinate j interior for k <= 2
                    if k_coords <= 2 {
                        'outer_sw: for a in 2..(m - 2) {
                            for b in (a + 1)..(m - 2) {
                                if (mu[perms[j][a]] - mu[perms[j][b]]).abs() < 1e-12 {
                                    continue;
                                }
                                perms[j].swap(a, b);
                                let (cand, trc, _, gapc, lmaxc, _) = eval_multi_coord_sdp(mu, &proj, &perms, l_caps, false);
                                if cand > cur + 1e-6 {
                                    cur = cand;
                                    cur_traces = trc;
                                    cur_gap = gapc;
                                    cur_lmax = lmaxc;
                                    improved = true;
                                    break 'outer_sw;
                                } else {
                                    perms[j].swap(a, b);
                                }
                            }
                        }
                    }
                }
                if !improved && _pass > 4 {
                    break;
                }
            }
        }
        if cur > best_avg {
            let (ev_f, tr_f, _, gap_f, lmax_f, cross_f) = eval_multi_coord_sdp(mu, &proj, &perms, l_caps, true);
            best_avg = ev_f;
            best_traces = tr_f;
            best_gap = gap_f;
            best_lmax = lmax_f;
            best_cross = cross_f;
            best_perms = perms;
            let _ = (cur_traces, cur_gap, cur_lmax);
        }
    }
    let rand_avg = rand_sum / rand_cnt.max(1) as f64;
    (best_avg, rand_avg, best_gap, best_lmax, best_cross, best_traces, best_perms, best_avg - 2.0)
}

fn run_module4(json: &mut String) {
    println!("\n=== Module 4: Multi-Coordinate Joint SDP Probing Past k = 1 at n = 7 (m = 15) ===");
    // mu = [2.0, 4.235, 5.0^7, 10.0^6]
    // indices:
    //   0: 2.0 (untouched)
    //   1: 4.235
    //   2..=8: 5.0 (7 pts)
    //   9..=14: 10.0 (6 pts)
    let mu: Vec<f64> = vec![
        2.0, 4.235,
        5.0, 5.0, 5.0, 5.0, 5.0, 5.0, 5.0,
        10.0, 10.0, 10.0, 10.0, 10.0, 10.0,
    ];
    // 7 coordinates with distinct heavy owners covering indices 1..=14:
    //   coord 0: (9, 10)   [10, 10], L = 0.1
    //   coord 1: (11, 12)  [10, 10], L = 0.1
    //   coord 2: (13, 14)  [10, 10], L = 0.1
    //   coord 3: (2, 3)    [5, 5],   L = 0.2
    //   coord 4: (4, 5)    [5, 5],   L = 0.2
    //   coord 5: (6, 7)    [5, 5],   L = 0.2
    //   coord 6: (1, 8)    [4.235, 5], L = 0.2
    let all_owners = vec![
        (9usize, 10usize),
        (11, 12),
        (13, 14),
        (2, 3),
        (4, 5),
        (6, 7),
        (1, 8),
    ];
    let all_ls = vec![0.1, 0.1, 0.1, 0.2, 0.2, 0.2, 0.2];

    // Also compute k = 1 exact single-coordinate SDP values using the 3 coordinate types (with index 0 at slot 0, smallest available at slot 14? Wait: let's check both slot14=4.235/5.0!)
    let proj = OrthoProj::new(&mu);
    let mut k1_types = Vec::new();
    for (label, owned, l_cap, seed) in [
        ("(10,10)", (9usize, 10usize), 0.1_f64, 901u64),
        ("(5,5)", (2, 3), 0.2, 902),
        ("(4.235,5)", (1, 8), 0.2, 903),
    ] {
        // Use index 0 at slot 0 and smallest remaining at slot 14
        let second_end = if owned.0 != 1 && owned.1 != 1 { 1 } else { 2 };
        let pool: Vec<f64> = (0..15)
            .filter(|&i| i != 0 && i != second_end && i != owned.0 && i != owned.1)
            .map(|i| mu[i])
            .collect();
        let best_mid = best_single_order_for_mu(mu[owned.0], mu[owned.1], &pool, l_cap, seed);
        // Check with slot 14 = mu[second_end]
        let mut perm_mu = vec![2.0, mu[owned.0]];
        perm_mu.extend_from_slice(&best_mid);
        perm_mu.push(mu[owned.1]);
        perm_mu.push(mu[second_end]);
        let res = disc_joint_hull(&perm_mu, l_cap);
        let (_, _, _, _, _, _) = (proj.d, 0, 0, 0, 0, 0);
        println!("  k=1 type {:10} (slot0=2, slot14={:.3}): E_disc_hull={:.6} (E_cont={:.6})", label, mu[second_end], res.e_joint, res.e_cont);
        k1_types.push((label, res.e_joint, res.e_cont));
    }
    let k1_avg_hull = (3.0 * k1_types[0].1 + 3.0 * k1_types[1].1 + k1_types[2].1) / 7.0;
    let k1_avg_cont = (3.0 * k1_types[0].2 + 3.0 * k1_types[1].2 + k1_types[2].2) / 7.0;
    println!("  k=1 7-coord avg: E_disc_hull={:.6} (E_cont={:.6})", k1_avg_hull, k1_avg_cont);

    // Multi-coordinate sweeps: k = 2 (3 pair types), k = 3, k = 4, k = 7
    let configs: Vec<(&str, usize, Vec<usize>, usize, u64)> = vec![
        ("k2_(10,10)+(10,10)", 2, vec![0, 1], 14, 1001),
        ("k2_(5,5)+(5,5)", 2, vec![3, 4], 14, 1002),
        ("k2_(10,10)+(5,5)", 2, vec![0, 3], 14, 1003),
        ("k2_(10,10)+(4.235,5)", 2, vec![0, 6], 14, 1004),
        ("k3_two10_one5", 3, vec![0, 1, 3], 10, 1005),
        ("k4_two10_two5", 4, vec![0, 1, 3, 4], 8, 1006),
        ("k7_all_coords", 7, vec![0, 1, 2, 3, 4, 5, 6], 20, 1007),
    ];

    writeln!(json, "  \"module4_n7_k1_types\": [").unwrap();
    for (idx, &(lbl, eh, ec)) in k1_types.iter().enumerate() {
        let comma = if idx + 1 == k1_types.len() { "" } else { "," };
        writeln!(json, "    {{\"type\":\"{}\",\"e_disc_hull\":{:.8},\"e_cont\":{:.8}}}{}", lbl, eh, ec, comma).unwrap();
    }
    writeln!(json, "  ],").unwrap();
    writeln!(json, "  \"module4_n7_k1_avg\": {{\"e_disc_hull\":{:.8},\"e_cont\":{:.8}}},", k1_avg_hull, k1_avg_cont).unwrap();

    writeln!(json, "  \"module4_n7_multi\": [").unwrap();
    for (idx, (label, k, idxs, n_rest, seed)) in configs.iter().enumerate() {
        let own: Vec<(usize, usize)> = idxs.iter().map(|&i| all_owners[i]).collect();
        let ls: Vec<f64> = idxs.iter().map(|&i| all_ls[i]).collect();
        let (best_avg, rand_avg, gap, lmax, frob_cross, traces, _perms, _slack) =
            optimize_multi_coord(&mu, &own, &ls, *n_rest, *seed, true);
        let avg_cross_per_coord = if *k >= 2 { frob_cross / (*k as f64) } else { 0.0 };
        println!(
            "  {:22} k={} best_avg={:.6} rand_avg={:.6} gap={:.2e} lmax={:.8} frob_cross/k={:.5}",
            label, k, best_avg, rand_avg, gap, lmax, avg_cross_per_coord
        );
        let comma = if idx + 1 == configs.len() { "" } else { "," };
        write!(
            json,
            "    {{\"label\":\"{}\",\"k\":{},\"n_restarts\":{},\"best_avg_tr\":{:.8},\"rand_avg_tr\":{:.8},\"gap\":{:.3e},\"lmax\":{:.10},\"frob_cross\":{:.8},\"frob_cross_per_coord\":{:.8},\"coord_traces\":[",
            label, k, n_rest, best_avg, rand_avg, gap, lmax, frob_cross, avg_cross_per_coord
        ).unwrap();
        for (i, &tv) in traces.iter().enumerate() {
            if i > 0 { write!(json, ",").unwrap(); }
            write!(json, "{:.6}", tv).unwrap();
        }
        writeln!(json, "]}}{}", comma).unwrap();
    }
    writeln!(json, "  ],").unwrap();

    // Check 2-coordinate coupling on the k=5 two-value (2, M) profile at M = 4.73 and M = 4.80
    // (5 pts of mass 2, 10 pts of mass M -> 2 coords of type (2,2), 5 coords of type (M,M)).
    println!("  -- 2-coordinate coupling on (2, M) profile (k=5 pts mass 2, 10 pts mass M) --");
    writeln!(json, "  \"module4_two_value_k2\": [").unwrap();
    let tv_cases = [
        ("tv_M473_22_22", 4.73, (0usize, 1usize), (2, 3)),
        ("tv_M473_22_MM", 4.73, (0, 1), (5, 6)),
        ("tv_M473_MM_MM", 4.73, (5, 6), (7, 8)),
        ("tv_M480_22_22", 4.80, (0, 1), (2, 3)),
        ("tv_M480_22_MM", 4.80, (0, 1), (5, 6)),
        ("tv_M480_MM_MM", 4.80, (5, 6), (7, 8)),
    ];
    for (idx, &(lbl, m_val, op1, op2)) in tv_cases.iter().enumerate() {
        let mut mu_tv = vec![2.0; 5];
        mu_tv.extend(std::iter::repeat(m_val).take(10));
        let l1 = if op1.0 < 5 { 2.0 / m_val } else { 1.0 / m_val };
        let l2 = if op2.0 < 5 { 2.0 / m_val } else { 1.0 / m_val };
        let (best_avg, rand_avg, gap, lmax, frob_cross, _, _, _) =
            optimize_multi_coord(&mu_tv, &[op1, op2], &[l1, l2], 12, 2000 + idx as u64, true);
        // Compute uncoupled k=1 single-coordinate hull optima with two mass-2 outer slots
        let k1_single = |op: (usize, usize), l_cap: f64, seed: u64| -> f64 {
            let mut rem_twos = 2usize;
            let mut pool: Vec<f64> = Vec::with_capacity(mu_tv.len() - 4);
            for (i, &mv) in mu_tv.iter().enumerate() {
                if i == op.0 || i == op.1 {
                    continue;
                }
                if (mv - 2.0).abs() < 1e-12 && rem_twos > 0 {
                    rem_twos -= 1;
                    continue;
                }
                pool.push(mv);
            }
            assert_eq!(rem_twos, 0, "expected at least two unowned mass-2 outer points");
            let best_mid = best_single_order_for_mu(mu_tv[op.0], mu_tv[op.1], &pool, l_cap, seed);
            let perm_mu = build_n7_coord_mu(mu_tv[op.0], mu_tv[op.1], &best_mid);
            disc_joint_hull(&perm_mu, l_cap).e_joint
        };
        let b1 = k1_single(op1, l1, 2100 + idx as u64);
        let b2 = k1_single(op2, l2, 2200 + idx as u64);
        let k1_avg = 0.5 * (b1 + b2);
        println!(
            "    {:16} M={:.2} k1_avg={:.6} k2_best={:.6} k2_rand={:.6} drop={:.6} gap={:.2e} lmax={:.8}",
            lbl, m_val, k1_avg, best_avg, rand_avg, k1_avg - best_avg, gap, lmax
        );
        let comma = if idx + 1 == tv_cases.len() { "" } else { "," };
        writeln!(
            json,
            "    {{\"label\":\"{}\",\"M\":{:.2},\"k1_avg\":{:.8},\"k2_best\":{:.8},\"k2_rand\":{:.8},\"drop\":{:.8},\"frob_cross\":{:.8},\"gap\":{:.3e},\"lmax\":{:.10}}}{}",
            lbl, m_val, k1_avg, best_avg, rand_avg, k1_avg - best_avg, frob_cross, gap, lmax, comma
        ).unwrap();
    }
    writeln!(json, "  ]").unwrap();
}

fn main() {
    let out_dir = std::env::args().nth(1).unwrap_or_else(|| ".".to_string());
    let _ = fs::create_dir_all(&out_dir);

    let mut json = String::from("{\n");
    let (max_sdp_gap, max_hull_diff, max_lmax_excess) = run_module1(&mut json);
    let (n7_m16_dual, n7_m16_margin) = run_module2(&mut json);
    let max_block_lmax = run_module3(&mut json);
    run_module4(&mut json);
    writeln!(json, "}}").unwrap();

    let out_path = format!("{}/results.json", out_dir.trim_end_matches('/'));
    fs::write(&out_path, &json).expect("failed to write results.json");
    println!(
        "\nWrote {} ({} bytes)",
        out_path,
        json.len()
    );
    println!(
        "ALL SELF-CHECKS PASSED: max |SDP_dual - SDP_primal| = {:.2e}, max |E_disc_hull - SDP_primal| = {:.2e}, max lmax excess = {:.2e}, max block lmax = {:.10}, n=7 m=16 dual = {:.8} (margin {:.8})",
        max_sdp_gap, max_hull_diff, max_lmax_excess, max_block_lmax, n7_m16_dual, n7_m16_margin
    );
}
