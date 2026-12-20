/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

public import TaxicabEquilateral.Basic
public import TaxicabEquilateral.Midset
public import TaxicabEquilateral.LowDimensional
public import TaxicabEquilateral.HigherDimensional

/-!
# Taxicab equilateral dimension through dimension six

Standalone Lean 4 library proving the exact equilateral dimension of
finite-dimensional taxicab (`ℓ₁`) space `PiLp 1 (fun _ : Fin d => ℝ)` for
`1 ≤ d ≤ 6`:

```
ExistsConfiguration d m ↔ m ≤ 2 * d      (1 ≤ d ≤ 6),
equilateralDimension d = 2 * d           (1 ≤ d ≤ 6).
```

In particular, `equilateralDimension 5 = 10` and `equilateralDimension 6 = 12`.

- `TaxicabEquilateral.Midset` provides generic `Metric.midset` lemmas
  (extracted from `FitzhughFarnsworth`:
  `https://github.com/speadskater/FitzhughFarnsworth`).
- `TaxicabEquilateral.LowDimensional` proves the sharp bounds for `1 ≤ d ≤ 4`
  via kernel-reconstructed finite order certificates (`Certificates.*`,
  extracted from `FitzhughFarnsworth`).
- `TaxicabEquilateral.HigherDimensional` bridges the analytic proof in
  `TaxicabEquilateral.Analytic.*` (adapted from Drew Gallinger's Apache-2.0
  formalization `kusnerl1-lean`) to `ExistsConfiguration`, `finset_card_le_six`,
  `equilateral_encard_le_six`, `equilateral_finite_six`, and
  `equilateralDimension_eq_six`.
-/
