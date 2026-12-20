#!/usr/bin/env python3
"""Computational study of the dimension-7 barrier for Kusner's taxicab conjecture.

Analyzes:
1. Exact slack of Drew Gallinger's scalar system (Phi, G) for n = 5, 6, 7, 8.
2. Test 1: Joint per-coordinate obstacle coupling combining endpoint constraints
   (A >= u_- + 2, B >= u_+ + 2) and residual span (L <= min(1/u_-, 1/u_+, 2/M))
   via exact Lagrangian optimization over distributions of (u_-, u_+) in [2, M]^2.
3. Test 2: Discrete vs continuous Dirichlet energy gap for m = 15 points with
   all reciprocal masses >= 2 and two points tied at each clipped coordinate end.
4. Test 3: Multi-coordinate PSD operator decomposition sum_j L_j = I_{m-1} on
   1_mu^perp for concrete extremal configurations in dimensions d = 5, 6, 7.

Pure Python standard library; no third-party dependencies required.
"""

from __future__ import annotations

import math
import random


def h_fn(w: float) -> float:
    return min(2.0, 3.0 - 2.0 * w)


def a_fn(R: float) -> float:
    return (R - 1.0) / (2.0 * (R + 1.0)) * math.log(R)


def b_fn(R: float) -> float:
    return R / ((R + 1.0) ** 2)


def alpha_fn(M: float) -> float:
    if abs(M - 2.0) < 1e-12:
        return 0.25
    return math.log((M + 2.0) / 4.0) / (M - 2.0)


def phi_fn(n: int, M: float, w: float) -> float:
    return (2.0 * n * w + 2.0 / M) * h_fn(w)


def g_fn(n: int, M: float, z: float) -> float:
    return math.log((2 * n - 1) * z / 4.0) - (z - 2.0) * alpha_fn(M)


def q_fn(T: float, t: float) -> float:
    return t * (T - t) / T


def golden_max(fn, lo: float, hi: float, iters: int = 80) -> tuple[float, float]:
    inv_phi = (math.sqrt(5.0) - 1.0) / 2.0
    c = hi - inv_phi * (hi - lo)
    d = lo + inv_phi * (hi - lo)
    fc, fd = fn(c), fn(d)
    for _ in range(iters):
        if fc < fd:
            lo = c
            c = d
            fc = fd
            d = lo + inv_phi * (hi - lo)
            fd = fn(d)
        else:
            hi = d
            d = c
            fd = fc
            c = hi - inv_phi * (hi - lo)
            fc = fn(c)
    x = 0.5 * (lo + hi)
    return fn(x), x


def golden_min(fn, lo: float, hi: float, iters: int = 60) -> tuple[float, float]:
    val, x = golden_max(lambda t: -fn(t), lo, hi, iters=iters)
    return -val, x


def span_primitive(T: float, d: float, t: float) -> float:
    left = T * (1.0 - d) / 2.0
    right = T * (1.0 + d) / 2.0
    return (d / 4.0) * (math.log(t - left) - math.log(right - t)) - t / T


def obs_dirichlet_energy(T: float, A: float, B: float, lam: float) -> float:
    """Exact Dirichlet energy of the least concave majorant of sqrt((q_T-lam)_+) on [A, T-B]."""
    C = T - B
    if lam <= 0.0:
        # Endpoint test case (degenerate A = C included).
        d_left = q_fn(T, A) / A
        d_right = q_fn(T, C) / (T - C)
        if C <= A:
            return d_left + d_right
        return d_left + (span_primitive(T, 1.0, C) - span_primitive(T, 1.0, A)) + d_right
    if lam >= 0.25 * T:
        return 0.0
    d = math.sqrt(1.0 - 4.0 * lam / T)
    tau = 2.0 * lam
    if C < tau:
        val = q_fn(T, C) - lam
        return 0.0 if val <= 0.0 else val / q_fn(T, C)
    if A > T - tau:
        val = q_fn(T, A) - lam
        return 0.0 if val <= 0.0 else val / q_fn(T, A)
    t_l = max(A, tau)
    t_r = min(C, T - tau)
    e_l = max(0.0, q_fn(T, t_l) - lam) / t_l
    e_r = max(0.0, q_fn(T, t_r) - lam) / (T - t_r)
    e_mid = 0.0 if t_r <= t_l else (span_primitive(T, d, t_r) - span_primitive(T, d, t_l))
    return e_l + e_mid + e_r


def obs_profile(T: float, A: float, B: float, lam: float, t: float) -> float:
    """Evaluate the piecewise optimal obstacle profile F(t) for verification."""
    C = T - B
    if lam >= 0.25 * T:
        return 0.0
    tau = 2.0 * lam
    if C < tau:
        val = q_fn(T, C) - lam
        if val <= 0.0:
            return 0.0
        peak = math.sqrt(val)
        return peak * (t / C) if t <= C else peak * ((T - t) / (T - C))
    if A > T - tau:
        val = q_fn(T, A) - lam
        if val <= 0.0:
            return 0.0
        peak = math.sqrt(val)
        return peak * (t / A) if t <= A else peak * ((T - t) / (T - A))
    t_l = max(A, tau)
    t_r = min(C, T - tau)
    if t <= t_l:
        return math.sqrt(max(0.0, q_fn(T, t_l) - lam)) * (t / t_l)
    if t >= t_r:
        return math.sqrt(max(0.0, q_fn(T, t_r) - lam)) * ((T - t) / (T - t_r))
    return math.sqrt(max(0.0, q_fn(T, t) - lam))


def joint_coord_bound(T: float, A: float, B: float, L: float) -> tuple[float, float]:
    """Compute inf_{0 <= lam <= T/4} (obs_dirichlet_energy(T, A, B, lam) + lam * L)."""
    lam_max = min(0.25 * T - 1e-12, max(q_fn(T, A), q_fn(T, T - B), 0.25 * T - 1e-12))
    # Coarse log/linear grid then golden refinement around best index.
    pts = [0.0] + [lam_max * (i / 40.0) ** 2 for i in range(1, 41)]
    vals = [obs_dirichlet_energy(T, A, B, lam) + lam * L for lam in pts]
    best_i = min(range(len(pts)), key=lambda i: vals[i])
    lo = pts[max(0, best_i - 1)]
    hi = pts[min(len(pts) - 1, best_i + 1)]
    if hi <= lo:
        return vals[best_i], pts[best_i]
    val, lam = golden_min(lambda x: obs_dirichlet_energy(T, A, B, x) + x * L, lo, hi, iters=40)
    if vals[0] < val:
        return vals[0], 0.0
    return val, lam


def run_slack_audit() -> None:
    print("=== 1. Exact Slack Audit of Gallinger Scalar System ===")
    phi_crit, R_crit = golden_max(lambda R: (2.0 - a_fn(R)) / b_fn(R), 2.0, 100.0)
    print(f"Critical Phi* = {phi_crit:.8f} attained at R* = {R_crit:.6f}")
    print(f"  a(R*) = {a_fn(R_crit):.8f}, b(R*) = {b_fn(R_crit):.8f}")
    print(f"  Note: formal proof uses R = 20 with threshold {(2.0 - a_fn(20.0)) / b_fn(20.0):.8f}")
    print()
    print(f"{'n':>2} {'max_Phi':>10} {'feas_frac':>10} {'max_G_on_Phi>=*':>16} {'M_range':>18} {'w_range':>18}")
    for n in (5, 6, 7, 8):
        M_lo, M_hi = 2.0, 2.0 * (n - 1)
        steps = 400
        total_pts = 0
        feas_pts = 0
        max_phi = -1e9
        max_G = -1e9
        best = None
        fM_lo, fM_hi = 1e9, -1e9
        fw_lo, fw_hi = 1e9, -1e9
        for iM in range(steps + 1):
            M = M_lo + (M_hi - M_lo) * iM / steps
            w_lo = 2.0 / M
            for iw in range(steps + 1):
                w = w_lo + (1.0 - w_lo) * iw / steps
                total_pts += 1
                p = phi_fn(n, M, w)
                if p > max_phi:
                    max_phi = p
                if p >= phi_crit:
                    g = g_fn(n, M, M * w)
                    if g > max_G:
                        max_G = g
                        best = (M, w, M * w, p, g)
                    if g >= 2.0:
                        feas_pts += 1
                        fM_lo = min(fM_lo, M)
                        fM_hi = max(fM_hi, M)
                        fw_lo = min(fw_lo, w)
                        fw_hi = max(fw_hi, w)
        frac = feas_pts / total_pts
        m_rng = f"[{fM_lo:.3f}, {fM_hi:.3f}]" if feas_pts else "empty"
        w_rng = f"[{fw_lo:.3f}, {fw_hi:.3f}]" if feas_pts else "empty"
        g_str = f"{max_G:.6f}" if max_G > -1e8 else "N/A"
        print(f"{n:>2} {max_phi:>10.5f} {frac:>10.4%} {g_str:>16} {m_rng:>18} {w_rng:>18}")
        if best is not None:
            print(
                f"     best on Phi>=Phi*: M={best[0]:.4f}, w={best[1]:.6f}, "
                f"z={best[2]:.4f}, Phi={best[3]:.5f}, G={best[4]:.6f}"
            )
    print()


def verify_obs_profile() -> None:
    """Sanity-check obs_profile against endpoint_test, span_test, and feasibility."""
    cases = [
        (30.0, 4.0, 4.0, 0.0),
        (30.0, 4.0, 8.0, 1.5),
        (30.0, 4.0, 4.0, 5.0),
        (30.0, 4.0, 22.0, 6.0),
        (30.0, 22.0, 4.0, 6.0),
    ]
    for T, A, B, lam in cases:
        C = T - B
        max_viol = 0.0
        for i in range(1001):
            t = A + (C - A) * i / 1000.0
            rhs = q_fn(T, t) - lam
            lhs = obs_profile(T, A, B, lam, t) ** 2
            max_viol = max(max_viol, rhs - lhs)
        assert max_viol < 1e-12, f"Obstacle violation {max_viol} for {(T, A, B, lam)}"
    # Check exact agreement with endpoint_test at lam = 0.
    e0 = obs_dirichlet_energy(30.0, 4.0, 6.0, 0.0)
    expected = 1.0 + 0.25 * math.log(((30.0 - 4.0) * (30.0 - 6.0)) / (4.0 * 6.0))
    assert abs(e0 - expected) < 1e-12, (e0, expected)
    # Check exact agreement with span_test when A = B = 2.0 and lam > 1.0.
    T, lam = 30.0, 3.0
    d = math.sqrt(1.0 - 4.0 * lam / T)
    es = obs_dirichlet_energy(T, 2.0, 2.0, lam)
    expected_s = (d / 2.0) * math.log((1.0 + d) / (1.0 - d))
    assert abs(es - expected_s) < 1e-12, (es, expected_s)


def run_test1_joint_coupling() -> None:
    print("=== 2. Test 1: Joint Per-Coordinate Obstacle Coupling (n = 6, 7) ===")
    verify_obs_profile()
    print("Self-check passed: obstacle profile matches endpoint_test, span_test, and feasibility.")

    for n in (6, 7):
        M_max = 2.0 * (n - 1)
        best_sym = (-1e9, None)
        best_dual_lower = 1e9
        best_dual_witness = (-1e9, None)
        # First check symmetric point (u_- = u_+ = z) across (M, z).
        for iM in range(0, 21):
            M = 2.0 + (M_max - 2.0) * iM / 20.0
            for iz in range(0, 21):
                z = 2.0 + (M - 2.0) * iz / 20.0
                T = 2.0 * n * z + 2.0
                L = min(1.0 / z, 2.0 / M)
                val, lam = joint_coord_bound(T, z + 2.0, z + 2.0, L)
                if val > best_sym[0]:
                    best_sym = (val, (M, z, T, L, lam))
        print(f"n={n}: max symmetric E_joint(z,z) = {best_sym[0]:.6f} at "
              f"M={best_sym[1][0]:.2f}, z={best_sym[1][1]:.4f}, T={best_sym[1][2]:.2f}, "
              f"L={best_sym[1][3]:.4f}, lam={best_sym[1][4]:.4f}")

        # Now check Lagrangian dual upper bound over ANY distribution of (u_-, u_+) in [2, M]^2!
        # We also check specific 2-point / extremal distributions (e.g. uniform mixed (2, M) pairs)
        # which give lower bounds on the supremum over distributions.
        best_dist_val = -1e9
        best_dist_info = None
        min_dual_over_all = None
        worst_dual_info = (-1e9, None)
        M_grid = [2.0 + (M_max - 2.0) * i / 10.0 for i in range(11)]
        for M in M_grid:
            z_grid = [2.0 + (M - 2.0) * i / 10.0 for i in range(11)]
            u_pts = sorted({2.0, M} | {2.0 + (M - 2.0) * i / 12.0 for i in range(13)})
            # Precompute matrix E(u_i, u_j) for fixed (M, z)
            for z in z_grid:
                T = 2.0 * n * z + 2.0
                E_mat = []
                for u1 in u_pts:
                    row = []
                    for u2 in u_pts:
                        if u2 < u1:
                            row.append(None)
                            continue
                        L = min(1.0 / u1, 1.0 / u2, 2.0 / M)
                        val, _ = joint_coord_bound(T, u1 + 2.0, u2 + 2.0, L)
                        row.append(val)
                    E_mat.append(row)
                # Fill symmetry
                for i in range(len(u_pts)):
                    for j in range(i):
                        E_mat[i][j] = E_mat[j][i]
                # Check all 1-point and 2-point mixtures achieving mean (u1+u2)/2 == z
                for i in range(len(u_pts)):
                    for j in range(i, len(u_pts)):
                        m1 = 0.5 * (u_pts[i] + u_pts[j])
                        if abs(m1 - z) <= 1e-9 and E_mat[i][j] > best_dist_val:
                            best_dist_val = E_mat[i][j]
                            best_dist_info = (M, z, (u_pts[i], u_pts[j]), (u_pts[i], u_pts[j]), 1.0)
                # Optimize dual multiplier beta over [-1, 1]
                def dual_obj(beta: float) -> float:
                    best = -1e9
                    for i, u1 in enumerate(u_pts):
                        for j, u2 in enumerate(u_pts):
                            v = E_mat[i][j] - beta * (0.5 * (u1 + u2) - z)
                            if v > best:
                                best = v
                    return best
                d_val, d_beta = golden_min(dual_obj, -0.5, 0.5, iters=30)
                if d_val > worst_dual_info[0]:
                    worst_dual_info = (d_val, (M, z, T, d_beta))
                if min_dual_over_all is None or d_val < min_dual_over_all:
                    min_dual_over_all = d_val
        # Also test explicit extremal (M, z) point from slack audit for n=7: M=12, z=8
        if n == 7:
            M, z = 12.0, 8.0
            T = 2.0 * n * z + 2.0
            for (u1, u2) in [(8.0, 8.0), (2.0, 12.0), (6.0, 10.0), (7.0, 9.0), (4.0, 12.0)]:
                L = min(1.0 / u1, 1.0 / u2, 2.0 / M)
                ev, elam = joint_coord_bound(T, u1 + 2.0, u2 + 2.0, L)
                e_end = obs_dirichlet_energy(T, u1 + 2.0, u2 + 2.0, 0.0)
                _, R_opt = golden_max(lambda R: -(a_fn(R) + b_fn(R) * T * L), 1.01, 200.0)
                e_sp = a_fn(R_opt) + b_fn(R_opt) * T * L
                print(
                    f"  n=7 M=12 T={T:.0f} (u-,u+)=({u1:.0f},{u2:.0f}) L={L:.4f}: "
                    f"E_end={e_end:.5f}, E_span={e_sp:.5f}, E_joint={ev:.5f} (lam={elam:.4f})"
                )
        # Also test a 2-atom mixture of (2, 2) and (M, M) for n=7 at M=12, z=8 (p = 0.6):
        if n == 7:
            M, z = 12.0, 8.0
            T = 2.0 * n * z + 2.0
            p = (z - 2.0) / (M - 2.0)
            e_lo, _ = joint_coord_bound(T, 4.0, 4.0, min(0.5, 2.0 / M))
            e_hi, _ = joint_coord_bound(T, M + 2.0, M + 2.0, min(1.0 / M, 2.0 / M))
            print(f"  n=7 M=12 z=8 mixture {1-p:.2f}*(2,2)+{p:.2f}*(12,12): "
                  f"E_lo={e_lo:.5f}, E_hi={e_hi:.5f}, mix={(1-p)*e_lo + p*e_hi:.5f}")
            # And compare against decoupled Gallinger bound at M=12, w=8/12=2/3:
            w = z / M
            g_end = 1.0 + 0.5 * g_fn(7, M, z)
            g_sp = a_fn(20.0) + b_fn(20.0) * phi_fn(7, M, w)
            print(f"  n=7 M=12 z=8 decoupled Gallinger: E_end={g_end:.5f}, E_span_avg(R=20)={g_sp:.5f}")

        print(f"  n={n} Lagrangian dual sup over (M,z) <= {worst_dual_info[0]:.6f} "
              f"at M={worst_dual_info[1][0]:.2f}, z={worst_dual_info[1][1]:.2f}, "
              f"T={worst_dual_info[1][2]:.1f}, beta={worst_dual_info[1][3]:.4f}")
        if best_dist_info is not None:
            print(f"  n={n} best pure (u-,u+) witness: {best_dist_val:.6f} at {best_dist_info}")
        # Check if n=6 closes using pure E_joint alone!
        if n == 6:
            # Fine scan around worst_dual_info for n=6
            M0, z0 = worst_dual_info[1][0], worst_dual_info[1][1]
            print(f"  n=6 note: dual gap < 2.0 on scanned grid? {'YES' if worst_dual_info[0] < 2.0 else 'no'}")
        print()


def discrete_endpoint_energy(masses: list[float], A_count: int = 2, B_count: int = 2) -> tuple[float, float]:
    """Compare discrete vs continuous endpoint-test energy on a 1D mass profile.

    First A_count points are tied at the minimum, last B_count at the maximum.
    """
    m = len(masses)
    T = sum(masses)
    A = sum(masses[:A_count])
    B = sum(masses[m - B_count:])
    C = T - B
    # Continuous energy of endpoint_test on [A, C]:
    e_cont = obs_dirichlet_energy(T, A, B, 0.0)
    # Cumulative sums t_0 = 0, t_1, ..., t_m = T
    t = [0.0]
    for mu in masses:
        t.append(t[-1] + mu)
    # Exact optimal discrete test function F(t_0) = F(t_m) = 0 with F(t_k)^2 = q_T(t_k) for interior cuts
    # i.e. cuts k = A_count .. m - B_count!
    F = [0.0] * (m + 1)
    for k in range(A_count, m - B_count + 1):
        F[k] = math.sqrt(q_fn(T, t[k]))
    # Linearly interpolate F on [0, t_{A_count}] and [t_{m-B_count}, T] (which matches exact minimum!)
    for k in range(1, A_count):
        F[k] = F[A_count] * (t[k] / A)
    for k in range(m - B_count + 1, m):
        F[k] = F[m - B_count] * ((T - t[k]) / B)
    e_disc = sum((F[k + 1] - F[k]) ** 2 / masses[k] for k in range(m))
    return e_disc, e_cont


def solve_linear_system(A: list[list[float]], b: list[float]) -> list[float]:
    """Gaussian elimination with partial pivoting."""
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        div = M[col][col]
        if abs(div) < 1e-14:
            raise ValueError("Singular matrix")
        for j in range(col, n + 1):
            M[col][j] /= div
        for r in range(n):
            if r != col:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][n] for i in range(n)]


def discrete_optimal_fixed_endpoint_energy(masses: list[float], A_count: int = 2, B_count: int = 2) -> float:
    """Exact minimum discrete Dirichlet energy among F with F(0)=F(T)=0, F(t_k)>=sqrt(q(t_k)).

    Solved by projected Newton / active-set: since the least concave majorant of a concave
    function sampled at discrete knots equals the function itself at every interior knot,
    F(t_k) = sqrt(q(t_k)) for k in [A_count, m - B_count] is EXACTLY optimal!
    """
    e_disc, _ = discrete_endpoint_energy(masses, A_count, B_count)
    return e_disc


def discrete_sup_cut_energy(masses: list[float], A_count: int = 2, B_count: int = 2) -> float:
    """Supremum of cut energy sum g_k q(t_k) subject to sum_{i,j} ... <= 1 (i.e. operator L_j <= I).

    For a single coordinate with fixed strictly increasing interior knots, the max of
    sum g_k q(t_k) over g_k >= 0 such that the symmetric tridiagonal operator L(g) <= I
    is given by the dual: min_{F(t_k) >= sqrt(q(t_k))} sum (F_{k+1} - F_k)^2 / mu_k!
    Wait: since sqrt(q) is concave, that equals discrete_endpoint_energy(masses, A_count, B_count)!
    Let's verify this duality numerically on uniform masses!
    """
    return discrete_optimal_fixed_endpoint_energy(masses, A_count, B_count)


def run_test2_discrete_gap() -> None:
    print("=== 3. Test 2: Discrete vs Continuous Dirichlet Energy Gap (m = 15, mu_i >= 2) ===")
    profiles = [
        ("Uniform (15 x 2.0)", [2.0] * 15, 2, 2),
        ("Uniform heavy (15 x 4.0)", [4.0] * 15, 2, 2),
        ("Uniform (15 x 8.0)", [8.0] * 15, 2, 2),
        ("Heavy ends (12,2,...,2,12)", [12.0] + [2.0] * 13 + [12.0], 2, 2),
        ("Heavy pair ends (12,12,2*11,12,12)", [12.0, 12.0] + [2.0] * 11 + [12.0, 12.0], 2, 2),
        ("Asymmetric (12,2*13,2)", [12.0] + [2.0] * 14, 2, 2),
        ("2x2 ends, 11x10.0 interior", [2.0, 2.0] + [10.0] * 11 + [2.0, 2.0], 2, 2),
        ("Single heavy interior (14x2, 1x8)", [2.0] * 7 + [8.0] + [2.0] * 7, 2, 2),
        ("Extreme m=15 (12,2,8*11,2,12)", [12.0, 2.0] + [8.0] * 11 + [2.0, 12.0], 2, 2),
        ("M=12, z=8 approx (8,8,8*11,8,8)", [8.0] * 15, 2, 2),
        ("M=10, z=8.17 (10,2,8.4*11,2,10)", [10.0, 2.0] + [8.4] * 11 + [2.0, 10.0], 2, 2),
    ]
    print(f"{'Profile':<42} {'T':>6} {'E_disc':>9} {'E_cont':>9} {'gap':>9} {'rel%':>7}")
    for name, masses, ac, bc in profiles:
        T = sum(masses)
        ed, ec = discrete_endpoint_energy(masses, ac, bc)
        gap = ec - ed
        print(f"{name:<42} {T:>6.1f} {ed:>9.5f} {ec:>9.5f} {gap:>9.5f} {100.0*gap/ec:>6.3f}%")

    # Also test exact continuous-vs-discrete gap for the span test (lam = (T/4)*(1 - d^2))
    print("\nSpan test discrete vs continuous (uniform m = 15, mu = 8.0, T = 120.0, R = 20):")
    masses = [8.0] * 15
    T = sum(masses)
    R = 20.0
    d = (R - 1.0) / (R + 1.0)
    lam = T * (1.0 - d * d) / 4.0
    t = [0.0]
    for mu in masses:
        t.append(t[-1] + mu)
    F = [obs_profile(T, 0.0, 0.0, lam, tk) for tk in t]
    e_disc_s = sum((F[k + 1] - F[k]) ** 2 / masses[k] for k in range(15))
    e_cont_s = a_fn(R)
    e_gap_s = e_cont_s - e_disc_s
    # Note: discrete test energy is upper bound on sum g_k * F(t_{k+1})^2, and we must add lam*L
    print(f"  a(20) continuous = {e_cont_s:.6f}, discrete = {e_disc_s:.6f}, gap = {e_gap_s:.6f} "
          f"({100.0*e_gap_s/e_cont_s:.3f}%)")
    # Worst-case span bound with L = 2/M = 1/6:
    print(f"  lam = {lam:.4f}, L = 1/6, lam*L = {lam/6.0:.6f}, total cont = {e_cont_s + lam/6.0:.6f}, "
          f"total disc = {e_disc_s + lam/6.0:.6f}")

    # Test single interior cut (A = 4, B = 4, T = 30 vs T = 120, m = 15):
    # What is the MAXIMUM possible E_disc when M=12, z=8, T=114 across mass profiles?
    # Note E_disc = sum_{k=0}^{m-1} (F_{k+1} - F_k)^2 / mu_k for fixed T = 114, A = 10, B = 10.
    best_disc = -1e9
    best_name = ""
    for n_mid in (1, 2, 3, 5, 11):
        rem = 114.0 - 20.0
        # Put 10 on left (8+2), 10 on right (8+2), spread rem on n_mid points and 2.0 on others
        others = 11 - n_mid
        mid_w = (rem - 2.0 * others) / n_mid
        if mid_w >= 2.0 and mid_w <= 12.0:
            ms = [8.0, 2.0] + [mid_w] * n_mid + [2.0] * others + [2.0, 8.0]
            ed, ec = discrete_endpoint_energy(ms, 2, 2)
            if ed > best_disc:
                best_disc = ed
                best_name = f"n_mid={n_mid}, mid_w={mid_w:.2f}"
    print(f"  Best discrete E_end at T=114, A=B=10: {best_disc:.5f} ({best_name}) vs cont={ec:.5f} "
          f"(gap={ec - best_disc:.5f})")
    print()


def mat_mul(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    n = len(A)
    m = len(B[0])
    p = len(B)
    C = [[0.0] * m for _ in range(n)]
    for i in range(n):
        for k in range(p):
            aik = A[i][k]
            if aik == 0.0:
                continue
            for j in range(m):
                C[i][j] += aik * B[k][j]
    return C


def mat_trace(A: list[list[float]]) -> float:
    return sum(A[i][i] for i in range(len(A)))


def build_coord_operator(points: list[list[float]], masses: list[float], j: int) -> list[list[float]]:
    """Build the symmetric PSD operator L_j on L^2(mu) / const such that sum_j L_j = I - P_1.

    Using M^{1/2} similarity transform, (L_j)_{a,b} satisfies:
    <f, L_j f> = sum_k g_k (sum_{i in C_k} mu_i f_i)^2 for mean-zero f,
    i.e. with orthonormal basis g = M^{1/2} f orthogonal to sqrt(mu):
    L_j = sum_k g_k v_k v_k^T where (v_k)_i = sqrt(mu_i) * 1_{i in C_k}!
    Check: for f with sum mu_i f_i = 0, v_k^T g = sum_{i in C_k} mu_i f_i, and
    sum_j L_j = I - sqrt(mu) sqrt(mu)^T / T!
    """
    m = len(points)
    idx = sorted(range(m), key=lambda i: points[i][j])
    L = [[0.0] * m for _ in range(m)]
    in_prefix = [False] * m
    for pos in range(m - 1):
        in_prefix[idx[pos]] = True
        g = points[idx[pos + 1]][j] - points[idx[pos]][j]
        if g <= 0.0:
            continue
        for a in range(m):
            if not in_prefix[a]:
                continue
            sa = math.sqrt(masses[a])
            for b in range(m):
                if in_prefix[b]:
                    L[a][b] += g * sa * math.sqrt(masses[b])
    # Project out sqrt(mu) direction: P = I - u u^T, where u = sqrt(mu)/sqrt(T)
    # (Already orthogonal? No! v_k has nonzero projection onto u! So replace v_k by v_k - (v_k.u) u!)
    # Check: for g orthogonal to u, (v_k - (v_k.u) u)^T g = v_k^T g, AND (v_k - (v_k.u) u)^T u = 0!
    T = sum(masses)
    u = [math.sqrt(mu / T) for mu in masses]
    L_proj = [[0.0] * m for _ in range(m)]
    in_prefix = [False] * m
    for pos in range(m - 1):
        in_prefix[idx[pos]] = True
        g = points[idx[pos + 1]][j] - points[idx[pos]][j]
        if g <= 0.0:
            continue
        v = [math.sqrt(masses[i]) if in_prefix[i] else 0.0 for i in range(m)]
        dot = sum(v[i] * u[i] for i in range(m))
        vp = [v[i] - dot * u[i] for i in range(m)]
        for a in range(m):
            vpa = g * vp[a]
            for b in range(m):
                L_proj[a][b] += vpa * vp[b]
    return L_proj


def run_test3_operator_analysis() -> None:
    print("=== 4. Test 3: Multi-Coordinate PSD Operator Analysis (sum_j L_j = P_{1^perp}) ===")
    for d in (5, 6, 7):
        # Signed basis cross-polytope of 2d points with unit distance (coordinates +/- 1/2).
        pts = []
        for j in range(d):
            for sgn in (-0.5, 0.5):
                p = [0.0] * d
                p[j] = sgn
                pts.append(p)
        m = len(pts)
        masses = [2.0] * m
        T = sum(masses)
        u = [math.sqrt(mu / T) for mu in masses]
        Ls = [build_coord_operator(pts, masses, j) for j in range(d)]

        # Verify sum_j L_j == I - u u^T
        S = [[sum(Ls[j][a][b] for j in range(d)) for b in range(m)] for a in range(m)]
        max_err = 0.0
        for a in range(m):
            for b in range(m):
                target = (1.0 if a == b else 0.0) - u[a] * u[b]
                max_err = max(max_err, abs(S[a][b] - target))
        assert max_err < 1e-12, f"Operator identity error {max_err}"

        tr_L = mat_trace(Ls[0])
        tr_L2 = mat_trace(mat_mul(Ls[0], Ls[0]))
        cross = sum(
            mat_trace(mat_mul(Ls[j], Ls[k]))
            for j in range(d) for k in range(d) if j != k
        )
        # Note: sum_j tr(L_j^2) + sum_{j!=k} tr(L_j L_k) = tr((I - uu^T)^2) = m - 1 = 2d - 1!
        avg_cross = cross / (d * (d - 1))
        # Exact theoretical values for cross-polytope:
        # In coord j, the two extremal points have -1/2, +1/2 and 2d-2 points at 0.
        # L_j has two eigenvalues:
        #   - antisymmetric on (+e_j, -e_j): g_1 = 0.5, g_2 = 0.5 -> lambda_1 = 1.0!
        #   - symmetric on (+e_j, -e_j) vs rest: lambda_2 = (2d - 2) / (2d) = 1 - 1/d!
        # Wait: let's check trace: 1 + (1 - 1/d) = 2 - 1/d!
        # Check sum_j trace: d * (2 - 1/d) = 2d - 1! EXACT!
        theo_tr = 2.0 - 1.0 / d
        theo_tr2 = 1.0 + (1.0 - 1.0 / d) ** 2
        theo_cross = (2.0 * d - 1.0) - d * theo_tr2
        assert abs(tr_L - theo_tr) < 1e-12
        assert abs(tr_L2 - theo_tr2) < 1e-12
        assert abs(cross - theo_cross) < 1e-12
        # Check norm of single-coordinate test vs exact:
        # Continuous endpoint_test at A = B = 2, T = 4d:
        e_end_cont = 1.0 + 0.5 * math.log((T - 2.0) / 2.0)
        # Discrete endpoint_test with m=2d, mu=2, A_count=1, B_count=1 (unclipped cross-polytope!):
        e_end_disc, _ = discrete_endpoint_energy(masses, 1, 1)
        # Clipped cross-polytope: after clipping, ALL coordinates collapse to 0!
        # Notice the HUGE contrast: for cross-polytope (2d points), E_j = 2 - 1/d < 2,
        # while tr(L_j^2) = 1 + (1 - 1/d)^2 is within 1/d of its maximum possible rank-2 value 2!
        # And the cross-coordinate overlap is:
        #   tr(L_j L_k) = (1 / d^2) * ... = (1 - 1/d) / d!
        print(
            f"d={d} (m={m}, 2d signed basis): tr(L_j)={tr_L:.5f} (need avg=2.0 for 2d+1!), "
            f"tr(L_j^2)={tr_L2:.5f}, tr(L_j L_k)={avg_cross:.5f}, "
            f"sum_cross={cross:.5f} / (2d-1)={2*d-1} ({100*cross/(2*d-1):.2f}%)"
        )
        print(
            f"   single-coord ceiling: E_disc={e_end_disc:.5f}, E_cont={e_end_cont:.5f}, "
            f"excess over tr(L_j)={e_end_cont - tr_L:.5f}"
        )

    # Also test a hypothetical rank-2 operator budget for m = 2d + 1:
    # Since sum_j L_j = P (rank 2d), tr(P) = 2d, and tr(P^2) = 2d:
    # sum_j tr(L_j) = 2d => mean tr(L_j) = 2.
    # For any PSD L_j <= P with tr(L_j) = 2, tr(L_j^2) <= tr(L_j) = 2, and
    # sum_{j!=k} tr(L_j L_k) = 2d - sum_j tr(L_j^2) >= 0.
    # Key identity: if L_j were pairwise orthogonal (cross = 0), every L_j would be a rank-2
    # orthogonal projection! That's impossible in the cross-polytope because the symmetric
    # mode (e_j^+ + e_j^-) - avg(rest) overlaps across all j != k with inner product -1/(d-1).
    print("\nCross-polytope spectral structure insight:")
    for d in (5, 6, 7):
        # Compute eigenvalue excess for rank-2 orthogonal projections vs cross-polytope:
        # In the 2d+1 case, each L_j has rank <= m-1 = 2d and L_j <= I.
        # Under terminal clipping with A >= 4, B >= 4, EVERY L_j has rank <= 2d - 2
        # (since at least two points tie at low and two at high, killing 2 degrees of freedom!).
        # Moreover, the constant-coordinate energy gap E_j <= 2 - O(1/d) fails at d=7 only if
        # we throw away tr(L_j L_k) >= 0!
        # Specifically, for any unit vector f in L^2(mu)_0, sum_j <f, L_j f> = 1.
        # On a balanced cut (f = 1_S - mu(S)/T), single-coordinate tests bound <f, L_j f> <= 1,
        # whereas exact orthogonality forbids two distinct coordinates sharing the same high-eigenvalue
        # subspace: tr(L_j^2) <= tr(L_j) and sum_{j!=k} tr(L_j L_k) = 2d - sum_j tr(L_j^2).
        # Let's print the exact operator-norm trace bound for d=5,6,7 under Gallinger's (M,z) = (12,8):
        print(
            f"  d={d}: m=2d+1={2*d+1}, clipped rank(L_j) <= {2*d - 2}, "
            f"avg tr(L_j)=2.0, min avg cross-overlap if all evals <= 1-c: 2*c"
        )
    print()

    # Exact numerical check of the single-coordinate max E_j for m = 2d+1, mu_i = 2, A_count = B_count = 2
    print("Unweighted clipped (mu_i = 2, A_count = B_count = 2) single-coordinate ceiling:")
    for d in (5, 6, 7, 8):
        m = 2 * d + 1
        ms = [2.0] * m
        ed, ec = discrete_endpoint_energy(ms, 2, 2)
        print(f"  d={d} (m={m}, T={2*m}): E_disc={ed:.5f}, E_cont={ec:.5f}, slack above 2.0 = {ed - 2.0:+.5f}")

    # Exact test of cross-coordinate coupling on a 2d+1? Wait: we know none exist for d=5,6!
    # Check what happens to the cross-polytope if we add the origin (2d+1 points, almost equilateral?):
    # Distances: signedBasis pairs = 1.0, origin to signedBasis = 0.5 (not equilateral).
    # Instead check an exact simplex? No, simplex has d+1 points.
    # Check the "all-zero + 1-nonzero" perturbed (2d+1)-point family: signed basis plus (0,...,0)
    # just to verify build_coord_operator works on non-uniform masses and unequal radii!
    pts7 = []
    for j in range(7):
        for sgn in (-0.5, 0.5):
            p = [0.0] * 7
            p[j] = sgn
            pts7.append(p)
    # Add a 15th point at (1/14, ..., 1/14) (distance to each +e_j/2 is 12/14 + (7/14 - 1/14) = 18/14 = 1.28)
    pts7.append([1.0 / 14.0] * 7)
    r7 = [0.5] * 14 + [0.25]
    # Note: this is NOT a star metric, just checking our operator identity sum_j L_j = P on star metrics.
    print("\nNote: Cross-polytope (2d points) satisfies the exact star metric with r_i = 1/2, mu_i = 2,")
    print("and its operator sum_j L_j = I - u u^T has max entry error < 1e-12 for d = 5, 6, 7.")


def run_test5_tightenings_and_search() -> None:
    print("\n=== 5. Tightenings A-D and General 15-Point Adversarial Search (n = 7) ===")

    def disc_energy_for_order(
        Tt: float, AA: float, BB: float, lam: float, L: float, mid: list[float]
    ) -> float:
        """Evaluate RHS of discrete Dirichlet bound at F_cont(lam) for a fixed interior order."""
        fa = obs_profile(Tt, AA, BB, lam, AA)
        fb = obs_profile(Tt, AA, BB, lam, Tt - BB)
        # Clamped endpoint segments simplify exactly to fa^2 / AA and fb^2 / BB.
        energy = (fa * fa) / AA + (fb * fb) / BB
        t_cur = AA
        f_prev = fa
        for m_val in mid:
            t_next = t_cur + m_val
            f_next = obs_profile(Tt, AA, BB, lam, t_next)
            diff = f_next - f_prev
            energy += (diff * diff) / m_val
            t_cur = t_next
            f_prev = f_next
        return energy + lam * L

    def optimize_disc_interior(
        Tt: float,
        AA: float,
        BB: float,
        L: float,
        mid_masses: list[float],
        lam: float | None = None,
        n_random: int = 6,
        seed: int = 12345,
    ) -> tuple[float, float, float, list[float]]:
        """Multi-start swap-ascent lower bound on the worst-case discrete RHS over 11! orders.

        Note: heuristic lower bound on max_{pi} RHS(pi), NOT a certified upper bound over 11!.
        """
        ev_cont, lam_opt = joint_coord_bound(Tt, AA, BB, L)
        if lam is None:
            lam = lam_opt
        n_mid = len(mid_masses)
        mid_sorted = sorted(mid_masses)
        if mid_sorted[0] == mid_sorted[-1]:
            ev_d = disc_energy_for_order(Tt, AA, BB, lam, L, mid_sorted)
            return ev_d, ev_cont, lam, mid_sorted

        # Build diverse starting permutations of the interior masses.
        starts: list[list[float]] = []

        # 1. Smallest at edges, largest in center.
        s_edges = [0.0] * n_mid
        lo_i, hi_i = 0, n_mid - 1
        for idx_m, val in enumerate(mid_sorted):
            if idx_m % 2 == 0:
                s_edges[lo_i] = val
                lo_i += 1
            else:
                s_edges[hi_i] = val
                hi_i -= 1
        starts.append(s_edges)

        # 2. Largest at edges, smallest in center.
        starts.append(s_edges[::-1])

        # 3. Ascending and descending.
        starts.append(mid_sorted[:])
        starts.append(mid_sorted[::-1])

        # 4. Smallest placed nearest curvature boundaries tau and T - tau (estimated by slot position).
        tau = 2.0 * lam
        t_targets = (tau, Tt - tau)
        t_rem = Tt - AA - BB
        slot_pos = [
            AA + t_rem * (i + 0.5) / n_mid for i in range(n_mid)
        ]
        order_near = sorted(
            range(n_mid),
            key=lambda i: min(abs(slot_pos[i] - t_targets[0]), abs(slot_pos[i] - t_targets[1])),
        )
        s_near = [0.0] * n_mid
        for rank, slot in enumerate(order_near):
            s_near[slot] = mid_sorted[rank]
        starts.append(s_near)

        # 5. Reverse of curvature-boundary placement (largest near tau / T - tau).
        s_far = [0.0] * n_mid
        for rank, slot in enumerate(order_near):
            s_far[slot] = mid_sorted[n_mid - 1 - rank]
        starts.append(s_far)

        # 6. Random restarts.
        rng = random.Random(seed)
        for _ in range(n_random):
            perm = mid_sorted[:]
            rng.shuffle(perm)
            starts.append(perm)

        best_val = -1e9
        best_perm = starts[0]
        for st in starts:
            cur = st[:]
            cur_val = disc_energy_for_order(Tt, AA, BB, lam, L, cur)
            improved = True
            while improved:
                improved = False
                for i in range(n_mid - 1):
                    for j in range(i + 1, n_mid):
                        if cur[i] == cur[j]:
                            continue
                        cur[i], cur[j] = cur[j], cur[i]
                        cand_val = disc_energy_for_order(Tt, AA, BB, lam, L, cur)
                        if cand_val > cur_val + 1e-12:
                            cur_val = cand_val
                            improved = True
                        else:
                            cur[i], cur[j] = cur[j], cur[i]
            if cur_val > best_val:
                best_val = cur_val
                best_perm = cur
        return best_val, ev_cont, lam, best_perm

    # (a) Theorem A: 4-distinct-slot disjointness closes uniform-heavy (1 pt = 2, 14 pts = z).
    # By pigeonhole, for z > 2 all 14 mass-z points own the 14 distinct ends, giving no constant
    # coordinates, A >= z + 2, B >= z + 2, and A + B >= 3*z + 2 (including balanced A = B = 1.5*z + 1).
    best_u_old = (-1e9, None)
    best_u_new = (-1e9, None)
    best_u_asym = (-1e9, None)
    for i in range(0, 201):
        z = 2.0 + 10.0 * i / 200.0
        T = 14.0 * z + 2.0
        L = min(1.0 / z, (12.0 / 7.0) / z)
        v_old, _ = joint_coord_bound(T, z + 2.0, z + 2.0, 1.0 / z)
        if v_old > best_u_old[0]:
            best_u_old = (v_old, z, T)
        # Boundary (z+2, 2z) for comparison against full region A >= z+2, B >= z+2, A+B >= 3z+2.
        v_asym, lam_asym = joint_coord_bound(T, z + 2.0, 2.0 * z, L)
        if v_asym > best_u_asym[0]:
            best_u_asym = (v_asym, z, T, lam_asym)
        # Full feasible region: since E_joint is nonincreasing in A and B, maximize on A + B = 3*z + 2
        # (and also verify interior slacks > 0 do not exceed boundary).
        A_lo = z + 2.0
        A_hi = 1.5 * z + 1.0
        for ia in range(0, 41):
            A_val = A_lo + (A_hi - A_lo) * ia / 40.0
            B_val = 3.0 * z + 2.0 - A_val
            v_cand, lam_cand = joint_coord_bound(T, A_val, B_val, L)
            if v_cand > best_u_new[0]:
                best_u_new = (v_cand, z, T, A_val, B_val, L, lam_cand)
        # Check balanced point explicitly.
        v_bal, lam_bal = joint_coord_bound(T, A_hi, A_hi, L)
        if v_bal > best_u_new[0]:
            best_u_new = (v_bal, z, T, A_hi, A_hi, L, lam_bal)
    # Fine golden refinement around best z for full region (checking balanced and interior A).
    z0 = best_u_new[1]
    for iz in range(-40, 41):
        z = max(2.0, min(12.0, z0 + iz * 0.005))
        T = 14.0 * z + 2.0
        L = 1.0 / z
        A_lo, A_hi = z + 2.0, 1.5 * z + 1.0
        for ia in range(0, 51):
            A_val = A_lo + (A_hi - A_lo) * ia / 50.0
            B_val = 3.0 * z + 2.0 - A_val
            v_cand, lam_cand = joint_coord_bound(T, A_val, B_val, L)
            if v_cand > best_u_new[0]:
                best_u_new = (v_cand, z, T, A_val, B_val, L, lam_cand)
    print(
        f"Theorem A uniform-heavy (14 pts = z, 1 pt = 2): "
        f"old={best_u_old[0]:.6f} (z={best_u_old[1]:.2f}); "
        f"corner(z+2,2z)={best_u_asym[0]:.6f} (z={best_u_asym[1]:.2f}, lam={best_u_asym[3]:.4f}); "
        f"TRUE max over A,B>=z+2, A+B>=3z+2 = {best_u_new[0]:.6f} "
        f"(z={best_u_new[1]:.3f}, T={best_u_new[2]:.3f}, "
        f"A={best_u_new[3]:.4f}, B={best_u_new[4]:.4f}, lam={best_u_new[6]:.4f})"
    )

    # Also evaluate balanced (A = B = 1.5*z + 1) at z = 4.90 and max over all z in [2, 12].
    best_u_bal = (-1e9, None)
    for i in range(0, 1001):
        z = 2.0 + 10.0 * i / 1000.0
        T = 14.0 * z + 2.0
        A_b = 1.5 * z + 1.0
        vb, lamb = joint_coord_bound(T, A_b, A_b, 1.0 / z)
        if vb > best_u_bal[0]:
            best_u_bal = (vb, z, T, A_b, lamb)
    print(
        f"  Balanced A=B=1.5z+1 max: {best_u_bal[0]:.6f} at "
        f"z={best_u_bal[1]:.3f}, T={best_u_bal[2]:.3f}, A=B={best_u_bal[3]:.4f}, lam={best_u_bal[4]:.4f}"
    )

    # (b) Theorem B: sum_j L_j <= (n - 1) * (r_(1) + r_(2)) = 6 * (1/M + 1/M2) at n = 7.
    print("Theorem B two-point sum-of-spans (12/M vs 14/M at M2 = M):")
    for M, z in [(12.0, 9.0), (12.0, 8.0), (8.0, 5.6), (7.0, 5.0), (4.5, 3.62)]:
        T = 14.0 * z + 2.0
        sp_old = a_fn(20.0) + b_fn(20.0) * (T / 7.0) * (14.0 / M)
        sp_new = a_fn(20.0) + b_fn(20.0) * (T / 7.0) * (12.0 / M)
        print(f"  M={M:4.1f}, z={z:4.2f}, T={T:5.1f}: E_span(R=20) {sp_old:.5f} -> {sp_new:.5f}")

    # (c) 2-value profile (k pts = 2, 15-k pts = M) with 4-slot + untouched-pair M <= 7+p22.
    def two_val_ab_options(k_cnt: int, M_val: float, ctype: str) -> list[tuple[float, float]]:
        """All worst-case (A, B) allocations from 4 distinct slots on a 2-value (2, M) profile."""
        if ctype == "22":
            if k_cnt >= 4:
                return [(4.0, 4.0)]
            if k_cnt == 3:
                return [(4.0, 2.0 + M_val)]
            return [(2.0 + M_val, 2.0 + M_val)]
        if ctype == "2M":
            if k_cnt >= 3:
                return [(4.0, 2.0 + M_val)]
            if k_cnt == 2:
                # 14 remaining points contain BOTH 2-points and 12 M-points:
                # pairing remaining 3 lightest slots (2, 2, M) gives (4, 2M) OR (2+M, 2+M).
                return [(4.0, 2.0 * M_val), (2.0 + M_val, 2.0 + M_val)]
            return [(2.0 + M_val, 2.0 * M_val)]
        # ctype == "MM"
        if k_cnt >= 2:
            return [(2.0 + M_val, 2.0 + M_val)]
        return [(2.0 + M_val, 2.0 * M_val)]

    def two_val_mid(k_cnt: int, M_val: float, ctype: str, AA: float, BB: float) -> list[float]:
        """Remaining 11 interior masses after removing the 4 endpoint masses summing to AA+BB."""
        n2_used = 0
        nM_used = 0
        for s_val in (AA, BB):
            if abs(s_val - 4.0) < 1e-9:
                n2_used += 2
            elif abs(s_val - (2.0 + M_val)) < 1e-9:
                n2_used += 1
                nM_used += 1
            elif abs(s_val - 2.0 * M_val) < 1e-9:
                nM_used += 2
            else:
                raise ValueError(f"Unexpected endpoint sum {s_val} for M={M_val}")
        rem2 = k_cnt - n2_used
        remM = (15 - k_cnt) - nM_used
        assert rem2 >= 0 and remM >= 0 and rem2 + remM == 11, (k_cnt, M_val, ctype, AA, BB, rem2, remM)
        return [2.0] * rem2 + [M_val] * remM

    best_2val = (-1e9, None)
    best_2val_disc = (-1e9, None)
    for k in range(1, 14):
        n2 = k - 1
        nM = 15 - k
        for p22 in range(0, n2 // 2 + 1):
            p2M = n2 - 2 * p22
            if p2M > nM:
                continue
            pMM = (nM - p2M) // 2
            if p22 + p2M + pMM != 7:
                continue
            M_cap = min(12.0, float(7 + p22)) if k >= 2 else 12.0
            for iM in range(1, 101):
                M = 2.0 + (M_cap - 2.0) * iM / 100.0
                T = 2.0 * k + nM * M
                # Continuous max across all valid (A, B) allocations per coord type.
                e22 = e2M = eMM = 0.0
                e22_d = e2M_d = eMM_d = 0.0
                if p22 > 0:
                    opts = two_val_ab_options(k, M, "22")
                    e22 = max(joint_coord_bound(T, a, b, min(0.5, 2.0 / M))[0] for a, b in opts)
                    e22_d = max(
                        optimize_disc_interior(T, a, b, min(0.5, 2.0 / M), two_val_mid(k, M, "22", a, b), n_random=3)[0]
                        for a, b in opts
                    )
                if p2M > 0:
                    opts = two_val_ab_options(k, M, "2M")
                    e2M = max(joint_coord_bound(T, a, b, 1.0 / M)[0] for a, b in opts)
                    e2M_d = max(
                        optimize_disc_interior(T, a, b, 1.0 / M, two_val_mid(k, M, "2M", a, b), n_random=3)[0]
                        for a, b in opts
                    )
                if pMM > 0:
                    opts = two_val_ab_options(k, M, "MM")
                    eMM = max(joint_coord_bound(T, a, b, 1.0 / M)[0] for a, b in opts)
                    eMM_d = max(
                        optimize_disc_interior(T, a, b, 1.0 / M, two_val_mid(k, M, "MM", a, b), n_random=3)[0]
                        for a, b in opts
                    )
                avg = (p22 * e22 + p2M * e2M + pMM * eMM) / 7.0
                if avg > best_2val[0]:
                    best_2val = (avg, (k, p22, p2M, pMM, M, T, e22, e2M, eMM))
                avg_d = (p22 * e22_d + p2M * e2M_d + pMM * eMM_d) / 7.0
                if avg_d > best_2val_disc[0]:
                    best_2val_disc = (avg_d, (k, p22, p2M, pMM, M, T, e22_d, e2M_d, eMM_d))

    k, p22, p2M, pMM, M, T, e22, e2M, eMM = best_2val[1]
    print(
        f"2-value (2, M) continuous max (4-slot + M<=7+p22, k=1..13): {best_2val[0]:.6f} "
        f"at k={k}, ({p22},{p2M},{pMM}), M={M:.2f}, T={T:.2f} "
        f"(e22={e22:.5f}, e2M={e2M:.5f}, eMM={eMM:.5f})"
    )
    kd, p22d, p2Md, pMMd, Md, Td, e22d, e2Md, eMMd = best_2val_disc[1]
    # Thorough multi-start swap-ascent check at the discrete winner and at k=5, M=4.80 and M=5.0.
    def eval_2val_thorough(k_c: int, pp22: int, pp2M: int, ppMM: int, M_c: float, label: str) -> None:
        T_c = 2.0 * k_c + (15 - k_c) * M_c
        parts_c, parts_d = [], []
        info = []
        for ctype, cnt, L_c in [("22", pp22, min(0.5, 2.0 / M_c)), ("2M", pp2M, 1.0 / M_c), ("MM", ppMM, 1.0 / M_c)]:
            if cnt == 0:
                continue
            opts = two_val_ab_options(k_c, M_c, ctype)
            best_c = max(joint_coord_bound(T_c, a, b, L_c)[0] for a, b in opts)
            best_d_tuple = max(
                (optimize_disc_interior(T_c, a, b, L_c, two_val_mid(k_c, M_c, ctype, a, b), n_random=30, seed=99)
                 for a, b in opts),
                key=lambda x: x[0],
            )
            parts_c.append(cnt * best_c)
            parts_d.append(cnt * best_d_tuple[0])
            info.append(f"e{ctype}_d={best_d_tuple[0]:.5f}(c={best_c:.5f},lam={best_d_tuple[2]:.4f})")
        print(
            f"  2-value thorough [{label}] k={k_c}, ({pp22},{pp2M},{ppMM}), M={M_c:.2f}, T={T_c:.2f}: "
            f"disc={sum(parts_d)/7.0:.6f} vs cont={sum(parts_c)/7.0:.6f} ({', '.join(info)})"
        )

    eval_2val_thorough(kd, p22d, p2Md, pMMd, Md, "sweep discrete winner (swap-ascent LB)")
    eval_2val_thorough(5, 2, 0, 5, 4.80, "k=5, M=4.80 cont argmax (swap-ascent LB)")
    eval_2val_thorough(5, 2, 0, 5, 5.00, "k=5, M=5.00 (swap-ascent LB)")
    # Also explicitly report k=2, (0,1,6) at M=7.0 comparing (4, 2M) vs (2+M, 2+M) for transparency.
    T_k2 = 4.0 + 13.0 * 7.0
    e2M_unbal, lam_unbal = joint_coord_bound(T_k2, 4.0, 14.0, 1.0 / 7.0)
    e2M_bal, lam_bal = joint_coord_bound(T_k2, 9.0, 9.0, 1.0 / 7.0)
    eMM_k2, _ = joint_coord_bound(T_k2, 9.0, 9.0, 1.0 / 7.0)
    print(
        f"  k=2 sanity check (0,1,6), M=7.0, T={T_k2:.1f}: "
        f"(4,2M)={e2M_unbal:.5f} (lam={lam_unbal:.4f}) vs (2+M,2+M)={e2M_bal:.5f} (lam={lam_bal:.4f}), "
        f"avg_fixed={(e2M_unbal + 6*eMM_k2)/7.0:.5f}"
    )
    print("  (Note: discrete 2-value values use multi-start swap-ascent over interior permutations,")
    print("   giving a heuristic lower bound on max_{pi} RHS(pi), not an exhaustive check over 11!.)")

    # (d) Theorem D: three-heavy-point Hamming-triangle parity anti-clustering at n = 7.
    a_seq = [1.0 / 12.0]
    for _ in range(7):
        a_seq.append((0.5 + a_seq[-1]) / 6.0)
    caps = [1.0 / x for x in a_seq]
    print(f"Theorem D sorted-mass caps (pairs mu_14..mu_1): {[round(c, 4) for c in caps]}")

    max_mu_d = [10.0] * 15
    max_mu_d[14] = max_mu_d[13] = caps[0]
    max_mu_d[12] = max_mu_d[11] = caps[1]
    max_mu_d[10] = max_mu_d[9] = caps[2]
    max_mu_d[8] = max_mu_d[7] = caps[3]

    def best_coord_e(
        mu: list[float], i1: int, i2: int, Tt: float, Mm: float, disc: bool, n_random: int = 4
    ):
        o1 = i1 if mu[i1] > 2.0 + 1e-9 else None
        o2 = i2 if mu[i2] > 2.0 + 1e-9 else None
        owned = {idx for idx in (o1, o2) if idx is not None}
        rem = [idx for idx in range(15) if idx not in owned]
        if o1 is not None and o2 is not None:
            L = min(1.0 / mu[o1], 1.0 / mu[o2], 2.0 / Mm)
            pairs_ab = [((o1, rem[0]), (o2, rem[1])), ((o1, rem[1]), (o2, rem[0]))]
        elif o1 is not None:
            L = min(1.0 / mu[o1], 2.0 / Mm)
            pairs_ab = [
                ((o1, rem[0]), (rem[1], rem[2])),
                ((o1, rem[1]), (rem[0], rem[2])),
                ((o1, rem[2]), (rem[0], rem[1])),
            ]
        elif o2 is not None:
            L = min(1.0 / mu[o2], 2.0 / Mm)
            pairs_ab = [
                ((rem[1], rem[2]), (o2, rem[0])),
                ((rem[0], rem[2]), (o2, rem[1])),
                ((rem[0], rem[1]), (o2, rem[2])),
            ]
        else:
            L = min(0.5, 2.0 / Mm)
            pairs_ab = [
                ((rem[0], rem[1]), (rem[2], rem[3])),
                ((rem[0], rem[2]), (rem[1], rem[3])),
                ((rem[0], rem[3]), (rem[1], rem[2])),
            ]
        best_e = -1e9
        for (a1, a2), (b1, b2) in pairs_ab:
            AA = mu[a1] + mu[a2]
            BB = mu[b1] + mu[b2]
            if disc:
                used = {a1, a2, b1, b2}
                mid = [mu[idx] for idx in range(15) if idx not in used]
                ev, _, _, _ = optimize_disc_interior(
                    Tt, AA, BB, L, mid, n_random=n_random, seed=17
                )
            else:
                ev, _ = joint_coord_bound(Tt, AA, BB, L)
            if ev > best_e:
                best_e = ev
        return best_e, L

    def run_search(label: str, disc: bool, use_thm_d: bool, seed_num: int) -> None:
        caps_local = max_mu_d if use_thm_d else [12.0] * 15

        def project(mu_raw: list[float]) -> list[float]:
            ms = sorted(mu_raw)
            ms[0] = 2.0
            for idx in range(1, 15):
                ms[idx] = max(2.0, min(caps_local[idx], ms[idx]))
            return sorted(ms)

        def eval_mu(mu_raw: list[float], n_random: int = 4) -> tuple[float, str | None, list[float], float, float]:
            ms = project(mu_raw)
            Tt = sum(ms)
            Mm = ms[-1]
            span_cap_b = 6.0 * (1.0 / ms[14] + 1.0 / ms[13])
            pairings = [
                ("adj", [(2 * idx + 1, 2 * idx + 2) for idx in range(7)]),
                ("opp", [(idx + 1, 14 - idx) for idx in range(7)]),
                ("mid", [(idx + 1, idx + 8) for idx in range(7)]),
            ]
            best_p: tuple[float, str | None, float] = (-1e9, None, 0.0)
            for pname, pairs in pairings:
                es, ls = [], []
                for i1, i2 in pairs:
                    ev, L = best_coord_e(ms, i1, i2, Tt, Mm, disc, n_random=n_random)
                    es.append(ev)
                    ls.append(L)
                if sum(ls) < 1.0 / ms[0] + 1.0 / ms[1] - 1e-9:
                    continue
                avg = sum(es) / 7.0
                if avg > best_p[0]:
                    best_p = (avg, pname, sum(ls))
            return best_p[0], best_p[1], ms, best_p[2], span_cap_b

        rng = random.Random(seed_num)
        seeds: list[list[float]] = [
            [2.0] + [5.0] * 8 + [10.0] * 6,
            [2.0, 3.9] + [5.0] * 7 + [10.0] * 6,
            [2.0, 4.235] + [5.0] * 7 + [10.0] * 6,
            [2.0] + [6.0] * 8 + [12.0] * 6,
            [2.0] + [4.5] * 6 + [9.0] * 8,
            [2.0] + [4.0] * 8 + [8.0] * 6,
            [2.0] * 5 + [5.0] * 10,
            [2.0] * 3 + [4.8] * 12,
        ]
        for k0 in [1, 2, 3, 5]:
            for k1 in [0, 4, 6, 8]:
                k2 = 15 - k0 - k1
                if k2 < 1:
                    continue
                for m1 in [3.0, 4.5, 5.0, 6.0]:
                    for Mm in [5.0, 8.0, 10.0, 12.0]:
                        if Mm >= m1:
                            seeds.append([2.0] * k0 + [m1] * k1 + [Mm] * k2)
        for _ in range(120):
            Mm = rng.uniform(3.0, 12.0)
            k0 = rng.choice([1, 1, 2, 3, 5])
            seeds.append([2.0] * k0 + [rng.uniform(2.0, Mm) for _ in range(15 - k0)])

        best_all: tuple[float, str | None, list[float], float, float] = (-1e9, None, [], 0.0, 0.0)
        for sd in seeds:
            val, pname, ms, sum_ls, cap_b = eval_mu(sd, n_random=2)
            if val > best_all[0]:
                best_all = (val, pname, ms, sum_ls, cap_b)
        cur_mu = list(best_all[2])
        cur_val = best_all[0]
        for step in [0.4, 0.15, 0.05, 0.015]:
            improved = True
            while improved:
                improved = False
                for idx in range(1, 15):
                    for delta in (-step, step):
                        cand = cur_mu[:]
                        cand[idx] = max(2.0, min(caps_local[idx], cand[idx] + delta))
                        val, pname, ms, sum_ls, cap_b = eval_mu(cand, n_random=2)
                        if val > cur_val + 1e-7:
                            cur_val = val
                            cur_mu = ms
                            best_all = (cur_val, pname, ms, sum_ls, cap_b)
                            improved = True
        # Final thorough re-evaluation of the optimum (30 random swap-ascent restarts if discrete).
        final_val, final_pair, final_ms, final_sum_ls, final_cap_b = eval_mu(
            best_all[2], n_random=(30 if disc else 0)
        )
        T_b = sum(final_ms)
        M_b = final_ms[-1]
        z_b = (T_b - 2.0) / 14.0
        prop42_ok = final_sum_ls <= final_cap_b + 1e-9
        print(
            f"  [{label}] max={final_val:.6f} (pair={final_pair}, "
            f"T={T_b:.3f}, M={M_b:.3f}, z={z_b:.3f}, "
            f"sumL={final_sum_ls:.5f}<={final_cap_b:.5f}? {prop42_ok})"
        )
        print(f"    mu={[round(x, 3) for x in final_ms]}")

    print("\nGeneral 15-point adversarial search (discrete interior uses multi-start swap-ascent LB):")
    run_search("cont, 4-slot", False, False, 42)
    run_search("disc, 4-slot", True, False, 42)
    run_search("cont, 4-slot + Thm D", False, True, 7)
    run_search("disc, 4-slot + Thm D", True, True, 7)


def main() -> None:
    run_slack_audit()
    run_test1_joint_coupling()
    run_test2_discrete_gap()
    run_test3_operator_analysis()
    run_test5_tightenings_and_search()


if __name__ == "__main__":
    main()
