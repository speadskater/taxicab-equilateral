/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

public import TaxicabEquilateral.Basic
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Exact linear constraints for coordinate orderings

Every real configuration is covered, including coordinate ties. Once the
coordinate permutations are chosen, all constraints are linear over the reals.
The permutations order point labels; they do not rotate the ambient geometry.
-/

@[expose] public section

namespace TaxicabEquilateral

/-- One ordering of the point labels for each coordinate. -/
abbrev CoordinateOrders (d m : ℕ) := Fin d → Equiv.Perm (Fin m)

/-- Coordinates are nondecreasing in their specified order. -/
def Ordered {d m : ℕ} (σ : CoordinateOrders d m) (x : Fin m → Space d) : Prop :=
  ∀ k, Monotone (fun i => x (σ k i) k)

/-- The signed coordinate difference selected by an ordering. -/
def orderedDifference {d m : ℕ} (σ : CoordinateOrders d m)
    (x : Fin m → Space d) (k : Fin d) (i j : Fin m) : ℝ :=
  if (σ k).symm i ≤ (σ k).symm j then x j k - x i k else x i k - x j k

theorem orderedDifference_eq_abs {d m : ℕ} {σ : CoordinateOrders d m}
    {x : Fin m → Space d} (h : Ordered σ x) (k : Fin d) (i j : Fin m) :
    orderedDifference σ x k i j = |x i k - x j k| := by
  unfold orderedDifference
  split_ifs with hij
  · have hx := h k hij
    simp only [Equiv.apply_symm_apply] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx)]
    ring
  · have hx := h k (le_of_not_ge hij)
    simp only [Equiv.apply_symm_apply] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]

/-- Feasibility of the linear system for fixed coordinate orderings. -/
def OrderFeasible {d m : ℕ} (σ : CoordinateOrders d m) : Prop :=
  ∃ x : Fin m → Space d, Ordered σ x ∧
    ∀ i j, i ≠ j → ∑ k, orderedDifference σ x k i j = 1

/-- Every configuration admits sorted coordinate orderings, with ties retained. -/
theorem exists_ordered {d m : ℕ} (x : Fin m → Space d) :
    ∃ σ : CoordinateOrders d m, Ordered σ x := by
  exact ⟨fun k => Tuple.sort (fun i => x i k),
    fun k => Tuple.monotone_sort (fun i => x i k)⟩

/-- Exact equivalence between metric configurations and the family of linear systems. -/
theorem existsConfiguration_iff_orderFeasible {d m : ℕ} :
    ExistsConfiguration d m ↔ ∃ σ : CoordinateOrders d m, OrderFeasible σ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨σ, hσ⟩ := exists_ordered x
    refine ⟨σ, x, hσ, fun i j hij => ?_⟩
    simp_rw [orderedDifference_eq_abs hσ]
    exact (isEquilateral_one_iff x).mp hx i j hij
  · rintro ⟨σ, x, hσ, hx⟩
    refine ⟨x, (isEquilateral_one_iff x).mpr ?_⟩
    intro i j hij
    simpa only [orderedDifference_eq_abs hσ] using hx i j hij

/-- A certificate covering every ordering rules out the actual metric configuration. -/
theorem not_existsConfiguration_of_orders {d m : ℕ}
    (h : ∀ σ : CoordinateOrders d m, ¬ OrderFeasible σ) : ¬ ExistsConfiguration d m := by
  rw [existsConfiguration_iff_orderFeasible]
  exact not_exists.mpr h

end TaxicabEquilateral
