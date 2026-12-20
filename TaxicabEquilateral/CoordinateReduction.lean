/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

public import TaxicabEquilateral.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! # Removing a constant coordinate from an actual taxicab configuration -/

@[expose] public section

namespace TaxicabEquilateral

/-- Delete the specified coordinate, keeping all other coordinates in order. -/
def dropCoordinate {d : ℕ} (k : Fin (d + 1)) (x : Space (d + 1)) : Space d :=
  WithLp.toLp 1 (fun j => x (k.succAbove j))

theorem dist_dropCoordinate {d : ℕ} (k : Fin (d + 1)) (x y : Space (d + 1))
    (h : x k = y k) : dist (dropCoordinate k x) (dropCoordinate k y) = dist x y := by
  rw [dist_eq_sum, dist_eq_sum, Fin.sum_univ_succAbove _ k]
  simp [dropCoordinate, h]

theorem IsEquilateral.dropCoordinate {d m : ℕ} {x : Fin m → Space (d + 1)} {r c : ℝ}
    (h : IsEquilateral x r) (k : Fin (d + 1)) (hc : ∀ i, x i k = c) :
    IsEquilateral (fun i => dropCoordinate k (x i)) r := by
  refine ⟨h.1, fun i j hij => ?_⟩
  rw [dist_dropCoordinate k (x i) (x j) ((hc i).trans (hc j).symm)]
  exact h.2 i j hij

end TaxicabEquilateral
