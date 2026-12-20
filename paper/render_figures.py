#!/usr/bin/env python3
"""Render standalone SVG figures for kusner-taxicab-barrier (pure Python stdlib).

Outputs:
  - fig1-joint-obstacle.svg
  - fig2-dim7-barrier-ladder.svg

All numbers match analysis/analyze_dim7_barrier.py and kusner-taxicab-barrier.tex.
"""

from __future__ import annotations

import html
import math
from pathlib import Path
import xml.etree.ElementTree as ET


HERE = Path(__file__).resolve().parent


def q_fn(T: float, t: float) -> float:
    return t * (T - t) / T


def render_fig1_obstacle(out_path: Path) -> None:
    T = 30.0
    lam = 2.0
    tau = 2.0 * lam
    A = 7.0
    B = 3.2
    C = T - B
    t_l = max(A, tau)
    t_r = min(C, T - tau)
    d = math.sqrt(1.0 - 4.0 * lam / T)
    t_minus = 0.5 * T * (1.0 - d)
    t_plus = 0.5 * T * (1.0 + d)

    def obstacle(t: float) -> float:
        return math.sqrt(max(0.0, q_fn(T, t) - lam))

    def profile(t: float) -> float:
        if t <= t_l:
            return obstacle(t_l) * (t / t_l)
        if t >= t_r:
            return obstacle(t_r) * ((T - t) / (T - t_r))
        return obstacle(t)

    w, h = 840, 420
    pad_l, pad_r, pad_t, pad_b = 70, 56, 72, 82
    plot_w = w - pad_l - pad_r
    plot_h = h - pad_t - pad_b
    x_min, x_max = -0.6, 31.2
    y_min, y_max = 0.0, 2.85

    def sx(t: float) -> float:
        return pad_l + (t - x_min) / (x_max - x_min) * plot_w

    def sy(y: float) -> float:
        return pad_t + plot_h - (y - y_min) / (y_max - y_min) * plot_h

    def poly_points(ts: list[float], fn) -> str:
        return " ".join(f"{sx(t):.2f},{sy(fn(t)):.2f}" for t in ts)

    obs_ts = [t_minus + (t_plus - t_minus) * i / 180.0 for i in range(181)]
    mid_ts = [t_l + (t_r - t_l) * i / 140.0 for i in range(141)]
    prof_pts = (
        f"{sx(0.0):.2f},{sy(0.0):.2f} "
        + poly_points(mid_ts, profile)
        + f" {sx(T):.2f},{sy(0.0):.2f}"
    )

    lines: list[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
        'font-family="system-ui, -apple-system, Segoe UI, Helvetica, Arial, sans-serif">',
        f'<rect x="0" y="0" width="{w}" height="{h}" fill="#ffffff"/>',
        '<defs>',
        '  <marker id="arrow" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse">',
        '    <path d="M 0 1 L 10 5 L 0 9 z" fill="#555c66"/>',
        '  </marker>',
        '  <marker id="calloutArrow" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="5.5" markerHeight="5.5" orient="auto">',
        '    <path d="M 0 1.2 L 10 5 L 0 8.8 z" fill="#3b424d"/>',
        '  </marker>',
        '</defs>',
        # Title & subtitle
        '<text x="70" y="30" font-size="16" font-weight="700" fill="#1a202c">'
        'Figure 1. Optimal Unified Obstacle Profile F(t) (Proposition 3.1, Case 4)'
        '</text>',
        '<text x="70" y="50" font-size="12" fill="#4a5568">'
        'Parameters: T = 30, &#955; = 2, &#964; = 2&#955; = 4, A = 7, B = 3.2, C = T &#8722; B = 26.8 '
        '(active gap interval t &#8712; [A, C])'
        '</text>',
        # Subtle horizontal gridlines
    ]

    for ytick in (0.5, 1.0, 1.5, 2.0, 2.5):
        yy = sy(ytick)
        lines.append(
            f'<line x1="{sx(0):.2f}" y1="{yy:.2f}" x2="{sx(30.5):.2f}" y2="{yy:.2f}" '
            'stroke="#e6eaf0" stroke-width="1"/>'
        )
        lines.append(
            f'<text x="{sx(0) - 10:.2f}" y="{yy + 4:.2f}" text-anchor="end" font-size="11" fill="#64748b">'
            f'{ytick:.1f}</text>'
        )

    # Shaded active region [A, C]
    rx = sx(A)
    rw = sx(C) - sx(A)
    ry = sy(2.62)
    rh = sy(0.0) - ry
    lines.append(f'<rect x="{rx:.2f}" y="{ry:.2f}" width="{rw:.2f}" height="{rh:.2f}" fill="#e9f1fc" opacity="0.85"/>')
    lines.append(
        f'<line x1="{sx(A):.2f}" y1="{sy(0):.2f}" x2="{sx(A):.2f}" y2="{ry:.2f}" '
        'stroke="#2f5fa3" stroke-width="1.2" stroke-dasharray="5,4"/>'
    )
    lines.append(
        f'<line x1="{sx(C):.2f}" y1="{sy(0):.2f}" x2="{sx(C):.2f}" y2="{ry:.2f}" '
        'stroke="#2f5fa3" stroke-width="1.2" stroke-dasharray="5,4"/>'
    )
    lines.append(
        f'<text x="{sx(0.5 * (A + C)):.2f}" y="{ry - 7:.2f}" text-anchor="middle" '
        'font-size="11.5" font-weight="600" fill="#234a82">positive gaps: t &#8712; [A, C]</text>'
    )

    # Axes
    lines.append(
        f'<line x1="{sx(x_min):.2f}" y1="{sy(0):.2f}" x2="{sx(31.0):.2f}" y2="{sy(0):.2f}" '
        'stroke="#555c66" stroke-width="1.3" marker-end="url(#arrow)"/>'
    )
    lines.append(
        f'<line x1="{sx(0):.2f}" y1="{sy(0) + 12:.2f}" x2="{sx(0):.2f}" y2="{sy(2.82):.2f}" '
        'stroke="#555c66" stroke-width="1.3" marker-end="url(#arrow)"/>'
    )
    lines.append(
        f'<text x="{sx(31.0) + 8:.2f}" y="{sy(0) + 4:.2f}" font-size="12.5" font-style="italic" fill="#1a202c">t</text>'
    )
    lines.append(
        f'<text x="{sx(0) - 4:.2f}" y="{sy(2.82) - 8:.2f}" text-anchor="middle" '
        'font-size="12.5" font-style="italic" fill="#1a202c">F(t)</text>'
    )

    # Unclamped obstacle curve
    lines.append(
        f'<polyline points="{poly_points(obs_ts, obstacle)}" fill="none" stroke="#64748b" '
        'stroke-width="2" stroke-dasharray="4,4"/>'
    )

    # Optimal profile F(t)
    lines.append(
        f'<polyline points="{prof_pts}" fill="none" stroke="#b91c1c" stroke-width="3" '
        'stroke-linejoin="round" stroke-linecap="round"/>'
    )

    # Vertical dashed drop-lines at tau and t_R
    lines.append(
        f'<line x1="{sx(tau):.2f}" y1="{sy(0):.2f}" x2="{sx(tau):.2f}" y2="{sy(obstacle(tau)):.2f}" '
        'stroke="#718096" stroke-width="1.1" stroke-dasharray="4,3"/>'
    )
    lines.append(
        f'<line x1="{sx(t_r):.2f}" y1="{sy(0):.2f}" x2="{sx(t_r):.2f}" y2="{sy(obstacle(t_r)):.2f}" '
        'stroke="#718096" stroke-width="1.1" stroke-dasharray="4,3"/>'
    )

    # Markers
    lines.append(f'<circle cx="{sx(t_l):.2f}" cy="{sy(obstacle(t_l)):.2f}" r="4.5" fill="#b91c1c" stroke="#ffffff" stroke-width="1.2"/>')
    lines.append(f'<circle cx="{sx(t_r):.2f}" cy="{sy(obstacle(t_r)):.2f}" r="4.5" fill="#b91c1c" stroke="#ffffff" stroke-width="1.2"/>')
    lines.append(f'<circle cx="{sx(tau):.2f}" cy="{sy(obstacle(tau)):.2f}" r="3.5" fill="#475569"/>')

    # Non-overlapping x-axis ticks and labels
    axis_y = sy(0)
    tick_specs = [
        (0.0, "0", 19, False),
        (t_minus, "t&#8722;", 35, True),
        (tau, "&#964;", 19, False),
        (t_l, "A = tL", 19, False),
        (15.0, "T/2", 19, False),
        (t_r, "tR", 19, False),
        (C, "C", 38, True),
        (t_plus, "t+", 21, True),
        (T, "T", 19, False),
    ]
    for xval, label, dy, long_tick in tick_specs:
        xx = sx(xval)
        tlen = dy - 13 if long_tick else 5
        lines.append(f'<line x1="{xx:.2f}" y1="{axis_y:.2f}" x2="{xx:.2f}" y2="{axis_y + tlen:.2f}" stroke="#64748b" stroke-width="1"/>')
        if label == "tR":
            xx_lbl = xx - 7
        elif label == "t+":
            xx_lbl = xx + 6
        elif label == "&#964;":
            xx_lbl = xx + 2
        else:
            xx_lbl = xx
        lines.append(
            f'<text x="{xx_lbl:.2f}" y="{axis_y + dy:.2f}" text-anchor="middle" font-size="11.5" fill="#1e293b">'
            f'{label}</text>'
        )

    # Clean callouts well away from y-axis and C = 26.8
    # 1. Left clamped secant ramp
    lx_start, ly_start = sx(3.8), sy(2.13)
    lx_end, ly_end = sx(3.5), sy(0.49 * obstacle(t_l)) + 0
    lines.append(
        f'<line x1="{lx_start:.2f}" y1="{ly_start + 4:.2f}" x2="{lx_end:.2f}" y2="{ly_end - 6:.2f}" '
        'stroke="#3b424d" stroke-width="1.2" marker-end="url(#calloutArrow)"/>'
    )
    lines.append(
        f'<text x="{lx_start:.2f}" y="{ly_start - 14:.2f}" text-anchor="middle" font-size="11" fill="#1e293b">clamped</text>'
    )
    lines.append(
        f'<text x="{lx_start:.2f}" y="{ly_start - 1:.2f}" text-anchor="middle" font-size="11" fill="#1e293b">secant ramp</text>'
    )

    # 2. Right tangent ramp (positioned strictly right of C = 26.8)
    rx_start, ry_start = sx(28.9), sy(1.88)
    rx_end, ry_end = sx(28.15), sy(0.46 * obstacle(t_r))
    lines.append(
        f'<line x1="{rx_start:.2f}" y1="{ry_start + 5:.2f}" x2="{rx_end:.2f}" y2="{ry_end - 6:.2f}" '
        'stroke="#3b424d" stroke-width="1.2" marker-end="url(#calloutArrow)"/>'
    )
    lines.append(
        f'<text x="{rx_start:.2f}" y="{ry_start - 14:.2f}" text-anchor="middle" font-size="11" fill="#1e293b">tangent ramp</text>'
    )
    lines.append(
        f'<text x="{rx_start:.2f}" y="{ry_start - 1:.2f}" text-anchor="middle" font-size="11" fill="#1e293b">at tR = T &#8722; 2&#955;</text>'
    )

    # 3. Dotted obstacle label inside arch
    lines.append(
        f'<text x="{sx(15.0):.2f}" y="{sy(2.02):.2f}" text-anchor="middle" font-size="12" fill="#475569">'
        '&#8730;((qT(t) &#8722; &#955;)+)</text>'
    )
    # 4. Crimson curve label
    lines.append(
        f'<text x="{sx(15.0):.2f}" y="{sy(2.43):.2f}" text-anchor="middle" font-size="11.5" font-weight="600" fill="#991b1b">'
        'optimal profile F(t)</text>'
    )

    # Footer legend
    fy = h - 22
    lines.append(f'<line x1="70" y1="{fy - 4}" x2="96" y2="{fy - 4}" stroke="#b91c1c" stroke-width="3"/>')
    lines.append(f'<text x="103" y="{fy}" font-size="11" fill="#334155">Optimal F(t) (linear on [0, tL] and [tR, T])</text>')
    lines.append(f'<line x1="365" y1="{fy - 4}" x2="391" y2="{fy - 4}" stroke="#64748b" stroke-width="2" stroke-dasharray="4,4"/>')
    lines.append(f'<text x="398" y="{fy}" font-size="11" fill="#334155">Unclamped obstacle &#8730;((qT(t) &#8722; &#955;)+)</text>')
    lines.append(f'<rect x="615" y="{fy - 11}" width="16" height="12" fill="#e9f1fc" stroke="#2f5fa3" stroke-width="0.9" stroke-dasharray="3,2"/>')
    lines.append(f'<text x="638" y="{fy}" font-size="11" fill="#334155">Active gap interval [A, C]</text>')

    lines.append('</svg>')
    svg = "\n".join(lines) + "\n"
    ET.fromstring(svg)
    out_path.write_text(svg, encoding="utf-8")


def render_fig2_ladder(out_path: Path) -> None:
    # Bars ordered bottom to top (index 0 bottom, 6 top)
    bars = [
        ("Uniform-heavy + Prop. 4.1", 1.99400, "#2e7d4f"),
        ("Two-value (2, M), disc. LB (k = 5, M = 4.73)", 2.00092, "#f2b866"),
        ("Unified E_joint (symmetric)", 2.01154, "#3b72bf"),
        ("General 15-pt, 4-slot, disc. LB + Prop. 4.3", 2.01188, "#cc6d0a"),
        ("Unified E_joint (dual)", 2.03389, "#3066b3"),
        ("Gallinger span (R = 20, M = 12, z = 8)", 2.07328, "#5688cc"),
        ("Gallinger endpoint (1 + G/2, max-G pt)", 2.25322, "#7aa7e0"),
    ]

    w, h = 900, 445
    pad_l, pad_r, pad_t, pad_b = 305, 86, 78, 108
    plot_w = w - pad_l - pad_r
    plot_h = h - pad_t - pad_b
    v_min, v_max = 1.95, 2.275

    def sx(v: float) -> float:
        return pad_l + (v - v_min) / (v_max - v_min) * plot_w

    n_bars = len(bars)
    row_h = plot_h / n_bars
    bar_h = row_h * 0.58

    def sy_center(idx_bottom: int) -> float:
        return pad_t + plot_h - (idx_bottom + 0.5) * row_h

    lines: list[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
        'font-family="system-ui, -apple-system, Segoe UI, Helvetica, Arial, sans-serif">',
        f'<rect x="0" y="0" width="{w}" height="{h}" fill="#ffffff"/>',
        '<defs>',
        '  <marker id="arrow2" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto">',
        '    <path d="M 0 1 L 10 5 L 0 9 z" fill="#555c66"/>',
        '  </marker>',
        '</defs>',
        # Title & subtitle
        '<text x="36" y="30" font-size="16" font-weight="700" fill="#1a202c">'
        'Figure 2. Dimension-Seven Single-Coordinate Energy Bounds (n = 7, m = 15)'
        '</text>',
        '<text x="36" y="50" font-size="12" fill="#4a5568">'
        'Comparison relative to the critical threshold 2.000 (truncated horizontal axis starting at 1.95)'
        '</text>',
    ]

    # Gridlines and x-axis ticks
    ticks = [1.95, 2.00, 2.05, 2.10, 2.15, 2.20, 2.25]
    axis_y = pad_t + plot_h
    for tv in ticks:
        xx = sx(tv)
        lines.append(
            f'<line x1="{xx:.2f}" y1="{pad_t:.2f}" x2="{xx:.2f}" y2="{axis_y:.2f}" '
            'stroke="#e6eaf0" stroke-width="1"/>'
        )
        lines.append(
            f'<line x1="{xx:.2f}" y1="{axis_y:.2f}" x2="{xx:.2f}" y2="{axis_y + 6:.2f}" '
            'stroke="#64748b" stroke-width="1.1"/>'
        )
        lines.append(
            f'<text x="{xx:.2f}" y="{axis_y + 21:.2f}" text-anchor="middle" font-size="11.5" fill="#1e293b">'
            f'{tv:.2f}</text>'
        )

    # Axes
    lines.append(
        f'<line x1="{pad_l:.2f}" y1="{pad_t:.2f}" x2="{pad_l:.2f}" y2="{axis_y:.2f}" '
        'stroke="#555c66" stroke-width="1.2"/>'
    )
    lines.append(
        f'<line x1="{pad_l:.2f}" y1="{axis_y:.2f}" x2="{sx(2.272):.2f}" y2="{axis_y:.2f}" '
        'stroke="#555c66" stroke-width="1.2" marker-end="url(#arrow2)"/>'
    )
    lines.append(
        f'<text x="{sx(0.5 * (1.95 + 2.27)):.2f}" y="{axis_y + 40:.2f}" text-anchor="middle" '
        'font-size="12" fill="#334155">average per-coordinate energy E_j</text>'
    )

    # Bars
    for idx, (label, val, color) in enumerate(bars):
        yc = sy_center(idx)
        y0 = yc - 0.5 * bar_h
        bw = sx(val) - sx(v_min)
        lines.append(
            f'<rect x="{sx(v_min):.2f}" y="{y0:.2f}" width="{bw:.2f}" height="{bar_h:.2f}" '
            f'fill="{color}" rx="2"/>'
        )
        safe_label = html.escape(label)
        lines.append(
            f'<text x="{pad_l - 10:.2f}" y="{yc + 4:.2f}" text-anchor="end" font-size="11.8" fill="#1e293b">'
            f'{safe_label}</text>'
        )
        lines.append(
            f'<text x="{sx(val) + 7:.2f}" y="{yc + 4:.2f}" text-anchor="start" '
            f'font-size="11.5" font-weight="600" fill="#1e293b">{val:.5f}</text>'
        )

    # Threshold line at 2.000 drawn above bars for clarity
    tx = sx(2.00)
    lines.append(
        f'<line x1="{tx:.2f}" y1="{pad_t - 4:.2f}" x2="{tx:.2f}" y2="{axis_y:.2f}" '
        'stroke="#b91c1c" stroke-width="2" stroke-dasharray="6,4"/>'
    )
    lines.append(
        f'<text x="{tx:.2f}" y="{pad_t - 10:.2f}" text-anchor="middle" font-size="11.5" '
        'font-weight="700" fill="#b91c1c">threshold 2.000</text>'
    )

    # Legend and non-nested comparison note
    ly = h - 42
    items = [
        (36, "#4a7ec7", "Global / symmetric grid bounds (decoupled / unified)"),
        (365, "#e08724", "Discrete swap-ascent lower bounds"),
        (648, "#2e7d4f", "Subfamily grid max &lt; 2.000"),
    ]
    for lx, lcolor, ltext in items:
        lines.append(f'<rect x="{lx}" y="{ly - 10}" width="14" height="12" fill="{lcolor}" rx="2"/>')
        lines.append(f'<text x="{lx + 20}" y="{ly}" font-size="11" fill="#334155">{ltext}</text>')

    lines.append(
        f'<text x="36" y="{h - 16}" font-size="10.8" fill="#64748b">'
        'Note: Bars compare distinct, non-nested quantities (uncertified floating-point scans and heuristic '
        'discrete lower bounds). No upper bound is claimed for dimension seven.'
        '</text>'
    )
    lines.append('</svg>')
    svg = "\n".join(lines) + "\n"
    ET.fromstring(svg)
    out_path.write_text(svg, encoding="utf-8")


def main() -> None:
    fig1 = HERE / "fig1-joint-obstacle.svg"
    fig2 = HERE / "fig2-dim7-barrier-ladder.svg"
    render_fig1_obstacle(fig1)
    render_fig2_ladder(fig2)
    print(f"Wrote {fig1.name} ({fig1.stat().st_size} bytes) and {fig2.name} ({fig2.stat().st_size} bytes).")


if __name__ == "__main__":
    main()
