#!/usr/bin/env python3
"""Render publication-grade PNG figures for the Kusner n-dim barrier study."""
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.abspath(__file__))
RESULTS_PATH = os.path.join(ROOT, "results.json")
BUILD_DIR = os.path.join(ROOT, "build")
os.makedirs(BUILD_DIR, exist_ok=True)


def find_chrome() -> str:
    env_chrome = os.environ.get("CHROME")
    if env_chrome:
        return env_chrome
    for name in ("chromium", "chromium-browser", "google-chrome"):
        found = shutil.which(name)
        if found:
            return found
    pw_root = Path.home() / ".cache" / "ms-playwright"
    if pw_root.is_dir():
        matches = sorted(pw_root.glob("chromium-*/chrome-linux*/chrome"), reverse=True)
        if matches:
            return str(matches[0])
    raise SystemExit("Install Chromium/Chrome or set CHROME to its executable.")


def render_html_to_png(html_path: str, png_path: str, width: int, height: int) -> None:
    chrome = find_chrome()
    cmd = [
        chrome,
        "--headless",
        "--disable-gpu",
        "--no-sandbox",
        "--hide-scrollbars",
        f"--window-size={width},{height}",
        "--force-device-scale-factor=2",
        f"--screenshot={png_path}",
        f"file://{html_path}",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0 or not os.path.exists(png_path):
        print(res.stdout, res.stderr, file=sys.stderr)
        raise RuntimeError(f"Chromium failed rendering {png_path}")
    print(f"Rendered {png_path} ({os.path.getsize(png_path) // 1024} KB)")


def fmt_svg_poly(pts):
    return " ".join(f"{x:.2f},{y:.2f}" for x, y in pts)


def build_fig1_svg(data: dict) -> str:
    rows = data["module2_ndim_bounds"]
    phase = data["module3_phase_diagram"]
    kmax_rows = data["module3_kmax_summary"]

    # ---------------- Left panel: e(l_1^n) upper bounds (n = 5..100) ----------------
    lp_x0, lp_y0, lp_w, lp_h = 68, 42, 488, 496
    x_min, x_max = 0.0, 102.0
    y_min, y_max = 0.0, 410.0

    def lx(n):
        return lp_x0 + (n - x_min) / (x_max - x_min) * lp_w

    def ly(v):
        return lp_y0 + lp_h - (v - y_min) / (y_max - y_min) * lp_h

    left_grid = []
    for yv in [0, 50, 100, 150, 200, 250, 300, 350, 400]:
        yy = ly(yv)
        left_grid.append(f'<line x1="{lp_x0}" y1="{yy:.1f}" x2="{lp_x0 + lp_w}" y2="{yy:.1f}" stroke="#e3dcd0" stroke-width="1"/>')
        left_grid.append(f'<text x="{lp_x0 - 8}" y="{yy + 4:.1f}" text-anchor="end" font-size="11" fill="#525d6c" font-family="Liberation Mono, monospace">{yv}</text>')
    for xv in [0, 20, 40, 60, 80, 100]:
        xx = lx(xv)
        left_grid.append(f'<line x1="{xx:.1f}" y1="{lp_y0}" x2="{xx:.1f}" y2="{lp_y0 + lp_h}" stroke="#ebe5da" stroke-width="1"/>')
        left_grid.append(f'<text x="{xx:.1f}" y="{lp_y0 + lp_h + 17}" text-anchor="middle" font-size="11" fill="#525d6c" font-family="Liberation Mono, monospace">{xv}</text>')

    pts_gal = [(lx(r["n"]), ly(r["m_gallinger"])) for r in rows]
    pts_ej = [(lx(r["n"]), ly(r["m_ejoint"])) for r in rows]
    pts_kus = [(lx(n), ly(2 * n)) for n in range(5, 101)]
    pts_asymp = [(lx(n), ly(0.5 * n * math.log(n))) for n in range(5, 101)]

    # Dots on E_joint and Gallinger
    dots_ej = [f'<circle cx="{lx(r["n"]):.2f}" cy="{ly(r["m_ejoint"]):.2f}" r="3.0" fill="#0d5c78" stroke="#fcfaf6" stroke-width="0.9"/>' for r in rows]
    dots_gal = [f'<circle cx="{lx(r["n"]):.2f}" cy="{ly(r["m_gallinger"]):.2f}" r="2.6" fill="#b83b2a" stroke="#fcfaf6" stroke-width="0.8"/>' for r in rows]

    # Callout at n = 100 (cleanly offset off lines with halo)
    r100 = rows[-1]
    callouts_left = (
        f'<text x="{lx(100) - 6:.1f}" y="{ly(r100["m_gallinger"]) - 10:.1f}" text-anchor="end" font-size="10.5" fill="#8f291c" font-weight="700" font-family="Liberation Mono, monospace">Gallinger: {r100["m_gallinger"]}</text>'
        f'<text x="{lx(100) - 10:.1f}" y="{ly(r100["m_ejoint"]) + 20:.1f}" text-anchor="end" font-size="10.5" fill="#0a4b63" font-weight="700" font-family="Liberation Mono, monospace" paint-order="stroke" stroke="#fcfaf6" stroke-width="3">E_joint: {r100["m_ejoint"]}</text>'
        f'<text x="{lx(100) - 10:.1f}" y="{ly(0.5 * 100 * math.log(100)) - 10:.1f}" text-anchor="end" font-size="10.2" fill="#8a5e0d" font-weight="600" font-family="Liberation Mono, monospace" paint-order="stroke" stroke="#fcfaf6" stroke-width="3">0.5 n ln n = 230.3</text>'
        f'<text x="{lx(100) - 4:.1f}" y="{ly(200) + 20:.1f}" text-anchor="end" font-size="10.2" fill="#2c3540" font-weight="600" font-family="Liberation Mono, monospace" paint-order="stroke" stroke="#fcfaf6" stroke-width="3">Kusner 2n = 200</text>'
    )

    # Inset zoom: n = 5..14 inside top-left of left panel
    ix0, iy0, iw, ih = lp_x0 + 18, lp_y0 + 18, 224, 178
    in_rows = [r for r in rows if 5 <= r["n"] <= 14]
    def inx(n):
        return ix0 + 28 + (n - 4.6) / (14.5 - 4.6) * (iw - 40)
    def iny(v):
        return iy0 + ih - 24 - (v - 8.0) / (39.0 - 8.0) * (ih - 48)

    inset_parts = [
        f'<rect x="{ix0}" y="{iy0}" width="{iw}" height="{ih}" rx="6" fill="#fcfaf6" stroke="#b9b0a1" stroke-width="1.2"/>',
        f'<text x="{ix0 + 10}" y="{iy0 + 16}" font-size="10.2" font-weight="700" fill="#171e27">Zoom: n = 5..14 (integer bounds)</text>',
    ]
    for yv in [10, 20, 30]:
        yy = iny(yv)
        inset_parts.append(f'<line x1="{ix0 + 28}" y1="{yy:.1f}" x2="{ix0 + iw - 12}" y2="{yy:.1f}" stroke="#eae4d8" stroke-width="0.9"/>')
        inset_parts.append(f'<text x="{ix0 + 24}" y="{yy + 3.5:.1f}" text-anchor="end" font-size="9" fill="#525d6c" font-family="Liberation Mono, monospace">{yv}</text>')
    for nv in [5, 6, 7, 8, 9, 10, 12, 14]:
        xx = inx(nv)
        inset_parts.append(f'<text x="{xx:.1f}" y="{iy0 + ih - 9}" text-anchor="middle" font-size="9" fill="#525d6c" font-family="Liberation Mono, monospace">{nv}</text>')

    inset_parts.append(f'<polyline points="{fmt_svg_poly([(inx(r["n"]), iny(2 * r["n"])) for r in in_rows])}" fill="none" stroke="#374151" stroke-width="1.4" stroke-dasharray="4,3"/>')
    inset_parts.append(f'<polyline points="{fmt_svg_poly([(inx(r["n"]), iny(r["m_gallinger"])) for r in in_rows])}" fill="none" stroke="#b83b2a" stroke-width="1.5"/>')
    inset_parts.append(f'<polyline points="{fmt_svg_poly([(inx(r["n"]), iny(r["m_ejoint"])) for r in in_rows])}" fill="none" stroke="#0d5c78" stroke-width="2.0"/>')
    for r in in_rows:
        inset_parts.append(f'<circle cx="{inx(r["n"]):.2f}" cy="{iny(r["m_ejoint"]):.2f}" r="2.8" fill="#0d5c78" stroke="#fcfaf6" stroke-width="0.8"/>')
        inset_parts.append(f'<circle cx="{inx(r["n"]):.2f}" cy="{iny(r["m_gallinger"]):.2f}" r="2.0" fill="#b83b2a"/>')
    # Highlight exact n=6->12 and n=7->15
    inset_parts.append(f'<text x="{inx(6) + 2:.1f}" y="{iny(12) + 13:.1f}" text-anchor="middle" font-size="8.6" font-weight="700" fill="#0a4b63" font-family="Liberation Mono, monospace">12</text>')
    inset_parts.append(f'<text x="{inx(7) - 5:.1f}" y="{iny(15) - 7:.1f}" text-anchor="end" font-size="8.6" font-weight="700" fill="#0a4b63" font-family="Liberation Mono, monospace">7&rarr;15</text>')
    inset_parts.append(f'<text x="{inx(9) + 6:.1f}" y="{iny(20) + 15:.1f}" text-anchor="middle" font-size="8.3" fill="#0a4b63" font-family="Liberation Mono, monospace" paint-order="stroke" stroke="#fcfaf6" stroke-width="2.5">20</text>')
    inset_parts.append(f'<text x="{inx(14):.1f}" y="{iny(35) - 7:.1f}" text-anchor="end" font-size="8.5" font-weight="700" fill="#0a4b63" font-family="Liberation Mono, monospace">35</text>')

    # ---------------- Right panel: k-coordinate coupling phase diagram ----------------
    rp_x0, rp_y0, rp_w, rp_h = 640, 42, 512, 496
    rx_min, rx_max = math.log10(0.0018), math.log10(0.56)
    ry_min, ry_max = 1.48, 4.18

    def rx(val):
        return rp_x0 + (math.log10(val) - rx_min) / (rx_max - rx_min) * rp_w

    def ry(val):
        return rp_y0 + rp_h - (val - ry_min) / (ry_max - ry_min) * rp_h

    right_grid = []
    for yv in [1.5, 2.0, 2.5, 3.0, 3.5, 4.0]:
        yy = ry(yv)
        right_grid.append(f'<line x1="{rp_x0}" y1="{yy:.1f}" x2="{rp_x0 + rp_w}" y2="{yy:.1f}" stroke="#e3dcd0" stroke-width="1"/>')
        right_grid.append(f'<text x="{rp_x0 - 8}" y="{yy + 4:.1f}" text-anchor="end" font-size="11" fill="#525d6c" font-family="Liberation Mono, monospace">{yv:.1f}</text>')
    for xv, lbl in [(0.002, "0.002"), (0.005, "0.005"), (0.01, "0.01"), (0.02, "0.02"), (0.05, "0.05"), (0.1, "0.1"), (0.2, "0.2"), (1.0 / 3.0, "1/3"), (0.5, "0.5")]:
        xx = rx(xv)
        col = "#8a5e0d" if abs(xv - 1.0 / 3.0) < 1e-4 else "#ebe5da"
        dash = ' stroke-dasharray="5,4"' if abs(xv - 1.0 / 3.0) < 1e-4 else ""
        right_grid.append(f'<line x1="{xx:.1f}" y1="{rp_y0}" x2="{xx:.1f}" y2="{rp_y0 + rp_h}" stroke="{col}" stroke-width="{1.6 if dash else 1}"{dash}/>')
        txt_col = "#8a5e0d" if dash else "#525d6c"
        fw = "700" if dash else "400"
        right_grid.append(f'<text x="{xx:.1f}" y="{rp_y0 + rp_h + 17}" text-anchor="middle" font-size="10.8" font-weight="{fw}" fill="{txt_col}" font-family="Liberation Mono, monospace">{lbl}</text>')

    # Shaded "barrier region" (tr > 2.0) and Kusner threshold line
    right_grid.append(f'<rect x="{rp_x0}" y="{rp_y0}" width="{rx(1.0 / 3.0) - rp_x0:.1f}" height="{ry(2.0) - rp_y0:.1f}" fill="#faeae7" opacity="0.45"/>')
    right_grid.append(f'<line x1="{rp_x0}" y1="{ry(2.0):.1f}" x2="{rp_x0 + rp_w}" y2="{ry(2.0):.1f}" stroke="#171e27" stroke-width="1.8" stroke-dasharray="6,4"/>')
    right_grid.append(f'<text x="{rp_x0 + 10}" y="{ry(2.0) - 7:.1f}" font-size="10.4" font-weight="700" fill="#171e27">Kusner target: avg tr(L_j) = 2.0</text>')
    right_grid.append(f'<text x="{rx(1.0 / 3.0) - 8:.1f}" y="{rp_y0 + 20}" text-anchor="end" font-size="10.4" font-weight="700" fill="#8a5e0d">k / n &rarr; 1/3</text>')
    right_grid.append(f'<text x="{rx(1.0 / 3.0) - 8:.1f}" y="{rp_y0 + 34}" text-anchor="end" font-size="9.6" fill="#7c5206">(h = 3 blocks, tr &rarr; 2.20)</text>')

    curve_specs = [
        (7, "#9ca3af", 1.8, "n = 7 (m=15)"),
        (15, "#a9781f", 2.0, "n = 15 (m=31)"),
        (30, "#2f855a", 2.1, "n = 30 (m=61)"),
        (100, "#0d5c78", 2.3, "n = 100 (m=201)"),
        (500, "#b83b2a", 2.5, "n = 500 (m=1001)"),
    ]
    curves_svg = []
    for n_val, color, sw, _lbl in curve_specs:
        pts = [(rx(r["k_over_n"]), ry(r["tr_opt"])) for r in phase if r["n"] == n_val]
        pts.sort(key=lambda t: t[0])
        if not pts:
            continue
        curves_svg.append(f'<polyline points="{fmt_svg_poly(pts)}" fill="none" stroke="{color}" stroke-width="{sw}" stroke-linejoin="round"/>')
        for px, py in pts:
            curves_svg.append(f'<circle cx="{px:.2f}" cy="{py:.2f}" r="2.6" fill="{color}" stroke="#fcfaf6" stroke-width="0.6"/>')

    # Label k_max for n = 500 right at cliff
    r500 = [r for r in kmax_rows if r["n"] == 500][0]
    curves_svg.append(
        f'<text x="{rp_x0 + rp_w - 6:.1f}" y="{ry(r500["tr_kmax"]) - 11:.1f}" text-anchor="end" font-size="9.6" font-weight="700" fill="#8f291c" font-family="Liberation Mono, monospace" paint-order="stroke" stroke="#fcfaf6" stroke-width="2.5">166/500</text>'
    )
    # Legend in spacious empty bottom-left quadrant of right panel (below n=15/30/100 curves)
    leg_x, leg_y = rp_x0 + 18, ry(3.16)
    leg_items = [f'<rect x="{leg_x}" y="{leg_y}" width="166" height="106" rx="6" fill="#fcfaf6" stroke="#c8bfb0" stroke-width="1"/>']
    for i, (_n, color, sw, lbl) in enumerate(curve_specs):
        yy = leg_y + 19 + i * 19
        leg_items.append(f'<line x1="{leg_x + 10}" y1="{yy - 4}" x2="{leg_x + 32}" y2="{yy - 4}" stroke="{color}" stroke-width="{sw}"/>')
        leg_items.append(f'<circle cx="{leg_x + 21}" cy="{yy - 4}" r="2.6" fill="{color}"/>')
        leg_items.append(f'<text x="{leg_x + 40}" y="{yy}" font-size="10.4" fill="#171e27">{lbl}</text>')

    return f"""<svg width="1164" height="584" viewBox="0 0 1164 584" xmlns="http://www.w3.org/2000/svg">
  <rect x="0" y="0" width="1164" height="584" fill="#f6f3ed"/>

  <!-- Left panel card -->
  <rect x="14" y="10" width="560" height="564" rx="9" fill="#fcfaf6" stroke="#d4cdc0" stroke-width="1.2"/>
  <text x="68" y="30" font-size="12.6" font-weight="700" fill="#171e27" font-family="Bitstream Charter, Georgia, serif">A. Single-Coord Upper Bounds on e(&#x2113;&#x2081;&#x207F;) (uncertified grid scan)</text>
  {"".join(left_grid)}
  <polyline points="{fmt_svg_poly(pts_kus)}" fill="none" stroke="#374151" stroke-width="1.8" stroke-dasharray="6,4"/>
  <polyline points="{fmt_svg_poly(pts_asymp)}" fill="none" stroke="#a9781f" stroke-width="1.8" stroke-dasharray="2,3"/>
  <polyline points="{fmt_svg_poly(pts_gal)}" fill="none" stroke="#b83b2a" stroke-width="2.2"/>
  <polyline points="{fmt_svg_poly(pts_ej)}" fill="none" stroke="#0d5c78" stroke-width="2.6"/>
  {"".join(dots_gal)}
  {"".join(dots_ej)}
  {callouts_left}
  {"".join(inset_parts)}
  <rect x="{lp_x0}" y="{lp_y0}" width="{lp_w}" height="{lp_h}" fill="none" stroke="#2b3440" stroke-width="1.2"/>
  <text x="{lp_x0 + lp_w / 2:.1f}" y="{lp_y0 + lp_h + 36}" text-anchor="middle" font-size="11.5" font-weight="600" fill="#2b3440">Dimension n</text>
  <text x="29" y="{lp_y0 + lp_h / 2:.1f}" text-anchor="middle" font-size="11.5" font-weight="600" fill="#2b3440" transform="rotate(-90 29 {lp_y0 + lp_h / 2:.1f})">Upper bound U(n) on e(&#x2113;&#x2081;&#x207F;)</text>

  <!-- Right panel card -->
  <rect x="588" y="10" width="568" height="564" rx="9" fill="#fcfaf6" stroke="#d4cdc0" stroke-width="1.2"/>
  <text x="640" y="30" font-size="14" font-weight="700" fill="#171e27" font-family="Bitstream Charter, Georgia, serif">B. Disjoint-Block k-Coordinate Coupling Barrier (&#x03BC;&#x1D62; = 2)</text>
  {"".join(right_grid)}
  {"".join(curves_svg)}
  {"".join(leg_items)}
  <rect x="{rp_x0}" y="{rp_y0}" width="{rp_w}" height="{rp_h}" fill="none" stroke="#2b3440" stroke-width="1.2"/>
  <text x="{rp_x0 + rp_w / 2:.1f}" y="{rp_y0 + rp_h + 36}" text-anchor="middle" font-size="11.5" font-weight="600" fill="#2b3440">Coupled coordinate fraction k / n (log scale)</text>
  <text x="602" y="{rp_y0 + rp_h / 2:.1f}" text-anchor="middle" font-size="11.2" font-weight="600" fill="#2b3440" transform="rotate(-90 602 {rp_y0 + rp_h / 2:.1f})">Block operator trace tr(L&#x2C7C;) (n &#x2264; 30 matrix-checked)</text>
</svg>"""


def build_fig2_svg(data: dict) -> str:
    f2 = data["module1_fig2_case"]
    mu = f2["mu"]
    m = len(mu)
    t = [0.0]
    for mv in mu:
        t.append(t[-1] + mv)
    t_tot = t[-1]
    lam = f2["lam_star"]
    f_hull = f2["f_hull"]
    g_star = f2["g_star"]

    # ---------------- Left panel: Discrete Picone strong duality ----------------
    lp_x0, lp_y0, lp_w, lp_h = 66, 46, 492, 434
    y_max = 6.15

    def lx(tv):
        return lp_x0 + tv / t_tot * lp_w

    def ly(fv):
        return lp_y0 + lp_h - fv / y_max * lp_h

    left_grid = []
    for yv in [0, 1, 2, 3, 4, 5, 6]:
        yy = ly(yv)
        left_grid.append(f'<line x1="{lp_x0}" y1="{yy:.1f}" x2="{lp_x0 + lp_w}" y2="{yy:.1f}" stroke="#e3dcd0" stroke-width="1"/>')
        left_grid.append(f'<text x="{lp_x0 - 8}" y="{yy + 4:.1f}" text-anchor="end" font-size="11" fill="#525d6c" font-family="Liberation Mono, monospace">{yv}</text>')
    for tv in [0, 20, 40, 60, 80, 93.235]:
        xx = lx(tv)
        lbl = f"{tv:.0f}" if tv < 90 else f"{t_tot:.1f}"
        left_grid.append(f'<line x1="{xx:.1f}" y1="{lp_y0}" x2="{xx:.1f}" y2="{lp_y0 + lp_h}" stroke="#ebe5da" stroke-width="1"/>')
        left_grid.append(f'<text x="{xx:.1f}" y="{lp_y0 + lp_h + 16}" text-anchor="middle" font-size="10.5" fill="#525d6c" font-family="Liberation Mono, monospace">{lbl}</text>')

    # Continuous sqrt((q_T(t) - lam*)_+) curve
    obs_pts = []
    for i in range(241):
        tv = t_tot * i / 240.0
        qv = tv * (t_tot - tv) / t_tot
        fv = math.sqrt(max(0.0, qv - lam))
        obs_pts.append((lx(tv), ly(fv)))

    # Shaded obstacle area? Soft wash under concave hull
    hull_pts = [(lx(t[k]), ly(f_hull[k])) for k in range(m + 1)]
    area_pts = [(lx(0.0), ly(0.0))] + hull_pts + [(lx(t_tot), ly(0.0))]

    # Bar impulses for g_k^* scaled by an exact 30x factor so max g_k (~0.0456 -> 1.37) sits cleanly below the curve
    g_scale = 30.0
    g_bars = []
    for k in range(2, m - 1):
        gk = g_star[k]
        if gk <= 0:
            continue
        xx = lx(t[k])
        bh = gk * g_scale / y_max * lp_h
        g_bars.append(f'<rect x="{xx - 4.0:.2f}" y="{lp_y0 + lp_h - bh:.2f}" width="8.0" height="{bh:.2f}" fill="#a9781f" opacity="0.72" rx="1"/>')
        if gk > 0.02:
            dx = 16.0 if k == 2 else (-16.0 if k == m - 2 else 0.0)
            dy = -5.0 if (k != 2 and k != m - 2) else 10.0
            anchor = "start" if k == 2 else ("end" if k == m - 2 else "middle")
            g_bars.append(f'<text x="{xx + (7.0 if k == 2 else (-7.0 if k == m - 2 else 0.0)):.1f}" y="{lp_y0 + lp_h - bh + dy:.1f}" text-anchor="{anchor}" font-size="8.4" font-weight="700" fill="#7c5206" font-family="Liberation Mono, monospace" paint-order="stroke" stroke="#fcfaf6" stroke-width="2.5">{gk:.3f}</text>')
            _ = dx

    # Knots on concave hull
    knots = []
    for k in range(m + 1):
        if 2 <= k <= m - 2:
            knots.append(f'<circle cx="{lx(t[k]):.2f}" cy="{ly(f_hull[k]):.2f}" r="3.4" fill="#0d5c78" stroke="#fcfaf6" stroke-width="1.0"/>')
        else:
            knots.append(f'<circle cx="{lx(t[k]):.2f}" cy="{ly(f_hull[k]):.2f}" r="2.6" fill="#6b7280"/>')

    # Clean callout card inside top of left panel (well above arch peak ~4.5)
    cx_box, cy_box = lp_x0 + 82, lp_y0 + 10
    callout = f"""
    <rect x="{cx_box}" y="{cy_box}" width="328" height="78" rx="6" fill="#fcfaf6" stroke="#b9b0a1" stroke-width="1.1"/>
    <text x="{cx_box + 12}" y="{cy_box + 17}" font-size="10.2" font-weight="700" fill="#171e27">Exact Discrete Picone Strong Duality (m = 15, L = 0.2)</text>
    <text x="{cx_box + 12}" y="{cy_box + 34}" font-size="10.0" fill="#0a4b63" font-family="Liberation Mono, monospace">SDP Primal   = {f2["sdp_primal"]:.11f}</text>
    <text x="{cx_box + 12}" y="{cy_box + 49}" font-size="10.0" fill="#8f291c" font-family="Liberation Mono, monospace">SDP Dual     = {f2["sdp_dual"]:.11f}  (gap {f2["gap"]:.2e})</text>
    <text x="{cx_box + 12}" y="{cy_box + 64}" font-size="10.0" fill="#7c5206" font-family="Liberation Mono, monospace">Concave Hull = {f2["e_disc_hull"]:.11f}  (&#x03BB;* = {lam:.4f})</text>
    """

    # Legend below x-axis of left panel
    l_leg = f"""
    <line x1="{lp_x0 + 8}" y1="{lp_y0 + lp_h + 46}" x2="{lp_x0 + 30}" y2="{lp_y0 + lp_h + 46}" stroke="#0d5c78" stroke-width="2.4"/>
    <circle cx="{lp_x0 + 19}" cy="{lp_y0 + lp_h + 46}" r="3" fill="#0d5c78"/>
    <text x="{lp_x0 + 36}" y="{lp_y0 + lp_h + 50}" font-size="10.0" fill="#171e27">Optimal hull F*(t&#x2096;)</text>

    <line x1="{lp_x0 + 156}" y1="{lp_y0 + lp_h + 46}" x2="{lp_x0 + 178}" y2="{lp_y0 + lp_h + 46}" stroke="#b83b2a" stroke-width="1.8" stroke-dasharray="5,3"/>
    <text x="{lp_x0 + 184}" y="{lp_y0 + lp_h + 50}" font-size="10.0" fill="#171e27">&#x221A;(q<tspan font-size="7.4" dy="2.2">T</tspan><tspan dy="-2.2">(t) &#x2212; &#x03BB;*)</tspan><tspan font-size="7.4" dy="2.2">+</tspan></text>

    <rect x="{lp_x0 + 292}" y="{lp_y0 + lp_h + 40}" width="12" height="10" fill="#a9781f" opacity="0.72" rx="1"/>
    <text x="{lp_x0 + 310}" y="{lp_y0 + lp_h + 50}" font-size="10.0" fill="#171e27">g&#x2096;* (&#x00D7;30; &#x03A3;g&#x2096;* = 0.200)</text>

    <text x="{lp_x0 + lp_w / 2:.1f}" y="{lp_y0 + lp_h + 67}" text-anchor="middle" font-size="8.9" fill="#525d6c">Relaxed 2.0 outer slots (T = {t_tot:.3f}); Panel B uses distinct points [2, 4.235, 5&#x2077;, 10&#x2076;] (T = 101.235)</text>
    """

    # ---------------- Right panel: Breaking the n=7 wall via k-coord joint SDP ----------------
    k1_avg = data["module4_n7_k1_avg"]["e_disc_hull"]
    multi = {r["label"]: r for r in data["module4_n7_multi"]}
    # Compute k=2 best 7-coord pairing average:
    # (10,10)+(5,5) [x2], (10,10)+(4.235,5) [x1], plus unpaired (5,5) [x1]
    k1_types = {r["type"]: r["e_disc_hull"] for r in data["module4_n7_k1_types"]}
    k2_7coord_pair = (
        4.0 * multi["k2_(10,10)+(5,5)"]["best_avg_tr"]
        + 2.0 * multi["k2_(10,10)+(4.235,5)"]["best_avg_tr"]
        + 1.0 * k1_types["(5,5)"]
    ) / 7.0
    k2_7coord_rand = (
        4.0 * multi["k2_(10,10)+(5,5)"]["rand_avg_tr"]
        + 2.0 * multi["k2_(10,10)+(4.235,5)"]["rand_avg_tr"]
        + 1.0 * k1_types["(5,5)"]
    ) / 7.0

    bars = [
        ("k = 1\n(7-coord avg)", k1_avg, None, 0.0, "#b83b2a", "Exact hull"),
        ("k = 2\n(10,10)+(5,5)", multi["k2_(10,10)+(5,5)"]["best_avg_tr"], multi["k2_(10,10)+(5,5)"]["rand_avg_tr"], multi["k2_(10,10)+(5,5)"]["frob_cross_per_coord"], "#0d5c78", "Pair SDP"),
        ("k = 2\n(7-coord paired)", k2_7coord_pair, k2_7coord_rand, None, "#2a7f9c", "3 pairs + 1"),
        ("k = 3\ntwo 10, one 5", multi["k3_two10_one5"]["best_avg_tr"], multi["k3_two10_one5"]["rand_avg_tr"], multi["k3_two10_one5"]["frob_cross_per_coord"], "#2f855a", "Joint SDP"),
        ("k = 4\ntwo 10, two 5", multi["k4_two10_two5"]["best_avg_tr"], multi["k4_two10_two5"]["rand_avg_tr"], multi["k4_two10_two5"]["frob_cross_per_coord"], "#1e6b52", "Joint SDP"),
        ("k = 7\nall 7 coords", multi["k7_all_coords"]["best_avg_tr"], multi["k7_all_coords"]["rand_avg_tr"], multi["k7_all_coords"]["frob_cross_per_coord"], "#174238", "Full SDP"),
    ]

    rp_x0, rp_y0, rp_w, rp_h = 640, 46, 512, 434
    by_min, by_max = 1.0, 2.22

    def ry(val):
        return rp_y0 + rp_h - (val - by_min) / (by_max - by_min) * rp_h

    right_grid = []
    for yv in [1.0, 1.2, 1.4, 1.6, 1.8, 2.0, 2.2]:
        yy = ry(yv)
        right_grid.append(f'<line x1="{rp_x0}" y1="{yy:.1f}" x2="{rp_x0 + rp_w}" y2="{yy:.1f}" stroke="#e3dcd0" stroke-width="1"/>')
        right_grid.append(f'<text x="{rp_x0 - 8}" y="{yy + 4:.1f}" text-anchor="end" font-size="11" fill="#525d6c" font-family="Liberation Mono, monospace">{yv:.1f}</text>')

    # Shaded safe zone below 2.0
    right_grid.append(f'<rect x="{rp_x0}" y="{ry(2.0):.1f}" width="{rp_w}" height="{rp_y0 + rp_h - ry(2.0):.1f}" fill="#e6f4ea" opacity="0.35"/>')
    right_grid.append(f'<line x1="{rp_x0}" y1="{ry(2.0):.1f}" x2="{rp_x0 + rp_w}" y2="{ry(2.0):.1f}" stroke="#171e27" stroke-width="1.9" stroke-dasharray="6,4"/>')
    right_grid.append(f'<text x="{rp_x0 + rp_w - 6}" y="{ry(2.0) - 7:.1f}" text-anchor="end" font-size="10.2" font-weight="700" fill="#171e27">Kusner target = 2.000</text>')

    slot_w = rp_w / len(bars)
    bar_w = 36.0
    bars_svg = []
    for i, (lbl, best_v, rand_v, ov, color, _tag) in enumerate(bars):
        cx = rp_x0 + (i + 0.5) * slot_w
        if rand_v is None:
            bh = ry(by_min) - ry(best_v)
            bars_svg.append(f'<rect x="{cx - bar_w / 2:.1f}" y="{ry(best_v):.1f}" width="{bar_w:.1f}" height="{bh:.1f}" fill="{color}" rx="3"/>')
            bars_svg.append(f'<text x="{cx:.1f}" y="{ry(best_v) - 6:.1f}" text-anchor="middle" font-size="10.0" font-weight="700" fill="{color}" font-family="Liberation Mono, monospace" paint-order="stroke" stroke="#fcfaf6" stroke-width="3">{best_v:.3f}</text>')
        else:
            bw2 = 28.0
            cx_dark = cx - bw2 * 0.5 - 2.0
            cx_light = cx + bw2 * 0.5 + 2.0
            bh1 = ry(by_min) - ry(best_v)
            bh2 = ry(by_min) - ry(rand_v)
            bars_svg.append(f'<rect x="{cx - bw2 - 2:.1f}" y="{ry(best_v):.1f}" width="{bw2:.1f}" height="{bh1:.1f}" fill="{color}" rx="2.5"/>')
            bars_svg.append(f'<rect x="{cx + 2:.1f}" y="{ry(rand_v):.1f}" width="{bw2:.1f}" height="{bh2:.1f}" fill="{color}" opacity="0.38" stroke="{color}" stroke-width="1" rx="2.5"/>')
            # Place 1.966 cleanly below the 2.0 line inside the bar top if near 2.0
            if 1.94 <= best_v < 2.0:
                bars_svg.append(f'<text x="{cx_dark:.1f}" y="{ry(best_v) + 15:.1f}" text-anchor="middle" font-size="8.0" font-weight="700" fill="#fcfaf6" font-family="Liberation Mono, monospace">{best_v:.3f}</text>')
            else:
                bars_svg.append(f'<text x="{cx_dark:.1f}" y="{ry(best_v) - 6:.1f}" text-anchor="middle" font-size="9.2" font-weight="700" fill="{color}" font-family="Liberation Mono, monospace" paint-order="stroke" stroke="#fcfaf6" stroke-width="3">{best_v:.3f}</text>')
            bars_svg.append(f'<text x="{cx_light:.1f}" y="{ry(rand_v) - 5:.1f}" text-anchor="middle" font-size="8.6" fill="#475569" font-family="Liberation Mono, monospace">{rand_v:.2f}</text>')
            if ov is not None and ov > 0:
                bars_svg.append(f'<text x="{cx_dark:.1f}" y="{rp_y0 + rp_h - 17:.1f}" text-anchor="middle" font-size="7.4" fill="#e2e8f0" font-family="Liberation Mono, monospace">ov</text>')
                bars_svg.append(f'<text x="{cx_dark:.1f}" y="{rp_y0 + rp_h - 7:.1f}" text-anchor="middle" font-size="8.0" font-weight="700" fill="#f8fafc" font-family="Liberation Mono, monospace">{ov:.2f}</text>')
        lines = lbl.split("\n")
        bars_svg.append(f'<text x="{cx:.1f}" y="{rp_y0 + rp_h + 15}" text-anchor="middle" font-size="9.6" font-weight="700" fill="#171e27">{lines[0]}</text>')
        bars_svg.append(f'<text x="{cx:.1f}" y="{rp_y0 + rp_h + 28}" text-anchor="middle" font-size="8.9" fill="#525d6c">{lines[1]}</text>')

    r_leg = f"""
    <rect x="{rp_x0 + 14}" y="{rp_y0 + rp_h + 40}" width="12" height="10" fill="#1e6b52" rx="1.5"/>
    <text x="{rp_x0 + 32}" y="{rp_y0 + rp_h + 49}" font-size="9.8" fill="#171e27">Multi-start swap-ascent best (heuristic LB)</text>
    <rect x="{rp_x0 + 278}" y="{rp_y0 + rp_h + 40}" width="12" height="10" fill="#1e6b52" opacity="0.38" stroke="#1e6b52" stroke-width="1" rx="1.5"/>
    <text x="{rp_x0 + 296}" y="{rp_y0 + rp_h + 49}" font-size="9.8" fill="#171e27">Typical random perms (mean)</text>
    <text x="{rp_x0 + rp_w / 2:.1f}" y="{rp_y0 + rp_h + 67}" text-anchor="middle" font-size="8.9" fill="#525d6c">ov = (1/k) &#x03A3;<tspan font-size="6.8" dy="2.0">j&#x2260;l</tspan><tspan dy="-2.0"> tr(L&#x2C7C;L&#x2097;)  &#x00B7;  7-coord paired mixes 3 pairs + 1 unpaired (ov omitted)</tspan></text>
    """

    return f"""<svg width="1164" height="568" viewBox="0 0 1164 568" xmlns="http://www.w3.org/2000/svg">
  <rect x="0" y="0" width="1164" height="568" fill="#f6f3ed"/>

  <!-- Left panel card -->
  <rect x="14" y="10" width="560" height="548" rx="9" fill="#fcfaf6" stroke="#d4cdc0" stroke-width="1.2"/>
  <text x="66" y="30" font-size="13.0" font-weight="700" fill="#171e27" font-family="Bitstream Charter, Georgia, serif">A. Picone Duality: [2, 4.235, 5&#xB3;, 10&#x2075;, 5&#x2074;, 2] (T = {t_tot:.3f})</text>
  {"".join(left_grid)}
  <polygon points="{fmt_svg_poly(area_pts)}" fill="#0d5c78" opacity="0.09"/>
  {"".join(g_bars)}
  <polyline points="{fmt_svg_poly(obs_pts)}" fill="none" stroke="#b83b2a" stroke-width="1.8" stroke-dasharray="5,3"/>
  <polyline points="{fmt_svg_poly(hull_pts)}" fill="none" stroke="#0d5c78" stroke-width="2.4"/>
  {"".join(knots)}
  {callout}
  {l_leg}
  <rect x="{lp_x0}" y="{lp_y0}" width="{lp_w}" height="{lp_h}" fill="none" stroke="#2b3440" stroke-width="1.2"/>
  <text x="{lp_x0 + lp_w / 2:.1f}" y="{lp_y0 + lp_h + 31}" text-anchor="middle" font-size="11.0" font-weight="600" fill="#2b3440">Cumulative reciprocal mass t (T = {t_tot:.3f})</text>
  <text x="27" y="{lp_y0 + lp_h / 2:.1f}" text-anchor="middle" font-size="11.0" font-weight="600" fill="#2b3440" transform="rotate(-90 27 {lp_y0 + lp_h / 2:.1f})">Profile height F*(t)  (g&#x2096;* bars scaled 30&#x00D7;)</text>

  <!-- Right panel card -->
  <rect x="588" y="10" width="568" height="548" rx="9" fill="#fcfaf6" stroke="#d4cdc0" stroke-width="1.2"/>
  <text x="640" y="30" font-size="12.8" font-weight="700" fill="#171e27" font-family="Bitstream Charter, Georgia, serif">B. Heuristic k-Coord SDP Probing at n = 7 (swap-ascent LB)</text>
  {"".join(right_grid)}
  {"".join(bars_svg)}
  {r_leg}
  <rect x="{rp_x0}" y="{rp_y0}" width="{rp_w}" height="{rp_h}" fill="none" stroke="#2b3440" stroke-width="1.2"/>
  <text x="602" y="{rp_y0 + rp_h / 2:.1f}" text-anchor="middle" font-size="11.2" font-weight="600" fill="#2b3440" transform="rotate(-90 602 {rp_y0 + rp_h / 2:.1f})">Average operator trace (1/k) &#x03A3; tr(L&#x2C7C;)</text>
</svg>"""


def wrap_html(title: str, subtitle: str, footer: str, svg: str, width: int, height: int) -> str:
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<style>
  * {{ box-sizing: border-box; margin: 0; padding: 0; }}
  html, body {{
    width: {width}px;
    height: {height}px;
    background: #f6f3ed;
    color: #171e27;
    font-family: "Noto Sans", "Liberation Sans", sans-serif;
    overflow: hidden;
  }}
  .page {{
    width: {width}px;
    height: {height}px;
    padding: 20px 18px 14px 18px;
    display: flex;
    flex-direction: column;
    justify-content: space-between;
  }}
  header {{
    border-bottom: 1.5px solid #2b3440;
    padding: 0 14px 8px 14px;
    display: flex;
    justify-content: space-between;
    align-items: flex-end;
  }}
  h1 {{
    font-family: "Bitstream Charter", Georgia, serif;
    font-size: 22px;
    font-weight: 700;
    letter-spacing: -0.01em;
  }}
  .sub {{
    font-size: 12.2px;
    color: #525d6c;
    margin-top: 2px;
  }}
  .badge {{
    font-family: "Liberation Mono", monospace;
    font-size: 10.6px;
    color: #0a4b63;
    text-align: right;
    line-height: 1.4;
  }}
  .fig {{
    display: flex;
    justify-content: center;
    align-items: center;
  }}
  footer {{
    border-top: 1px solid #d4cdc0;
    padding: 6px 14px 0 14px;
    font-size: 10.4px;
    color: #525d6c;
    font-family: "Liberation Mono", monospace;
    display: flex;
    justify-content: space-between;
  }}
</style>
</head>
<body>
<div class="page">
  <header>
    <div>
      <h1>{title}</h1>
      <div class="sub">{subtitle}</div>
    </div>
    <div class="badge">{footer}</div>
  </header>
  <div class="fig">{svg}</div>
  <footer>
    <span>Kusner n-Dim Barrier Study &middot; pure-Rust zero-dependency SDP + Picone engine</span>
    <span>taxicab-equilateral / analysis/ndim_barrier</span>
  </footer>
</div>
</body>
</html>"""


def main():
    with open(RESULTS_PATH) as f:
        data = json.load(f)

    # Figure 1: 1200 x 720 @ 2x -> 2400 x 1440
    fig1_svg = build_fig1_svg(data)
    fig1_html = os.path.join(BUILD_DIR, "fig1.html")
    fig1_png = os.path.join(ROOT, "ndim-barrier-landscape.png")
    margin_n7 = data["module2_n7_m16_fine"]["margin"]
    with open(fig1_html, "w") as f:
        f.write(wrap_html(
            "n-Dimensional Single-Coordinate &amp; k-Block Coupling Barriers",
            "Upper bounds on e(&#x2113;&#x2081;&#x207F;) via E_joint vs. Gallinger (uncertified grid scan, left), and disjoint-block k-coord phase boundary k/n &rarr; 1/3 (right).",
            f"n = 5..100 &middot; k/n up to 0.5<br>n = 7, m = 16 margin: {margin_n7:.5f}",
            fig1_svg, 1200, 720,
        ))
    render_html_to_png(fig1_html, fig1_png, 1200, 720)

    # Figure 2: 1200 x 702 @ 2x -> 2400 x 1404
    fig2_svg = build_fig2_svg(data)
    fig2_html = os.path.join(BUILD_DIR, "fig2.html")
    fig2_png = os.path.join(ROOT, "picone-duality-and-n7-coupling.png")
    max_gap = max(
        max(r["gap"] for r in data["module1_discrete"]),
        data["module1_fig2_case"]["gap"],
    )
    k7_best = next(r["best_avg_tr"] for r in data["module4_n7_multi"] if r["label"] == "k7_all_coords")
    with open(fig2_html, "w") as f:
        f.write(wrap_html(
            "Discrete Picone Strong Duality &amp; Breaking the n = 7 Wall",
            "Zero duality gap between general-rank SDP and rank-1 concave hull (left), and heuristic multi-coord SDP probing on [2, 4.235, 5&#x2077;, 10&#x2076;] (right).",
            f"max |dual - primal| = {max_gap:.2e}<br>k = 7 best: {k7_best:.3f} &lt; 2.000",
            fig2_svg, 1200, 702,
        ))
    render_html_to_png(fig2_html, fig2_png, 1200, 702)


if __name__ == "__main__":
    main()
