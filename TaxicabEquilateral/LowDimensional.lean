/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

public import TaxicabEquilateral.OrderConstraints
public import TaxicabEquilateral.CoordinateReduction
public import TaxicabEquilateral.Certificates.Two
public import TaxicabEquilateral.Certificates.Three
public import TaxicabEquilateral.Certificates.Four

import Mathlib.Tactic.IntervalCases

/-!
# Sharp equilateral bounds below dimension five

These statements concern the actual taxicab metric on arbitrary real points.
The bounds in dimensions three and four correspond to the known results of
Bandelt–Chepoi–Laurent (1998) and Koolen–Laurent–Schrijver (2000).
Here finite order obstructions provide independently checked proofs.
-/

@[expose] public section

namespace TaxicabEquilateral

theorem ExistsConfiguration.restrict {d m n : ℕ} (h : ExistsConfiguration d n)
    (hmn : m ≤ n) : ExistsConfiguration d m := by
  obtain ⟨x, hx⟩ := h
  let f : Fin m ↪ Fin n :=
    ⟨Fin.castLE hmn, fun _ _ hij => Fin.ext (congrArg (fun k : Fin n => k.val) hij)⟩
  exact ⟨x ∘ f, hx.reindex f⟩

/-- Sorting only relabels points; all coordinates are carried along unchanged. -/
theorem not_existsConfiguration_of_orderConditions {d m : ℕ}
    (h : ∀ R : Comparisons (d + 1) m, OrderConditions R → False) :
    ¬ ExistsConfiguration (d + 1) m := by
  rintro ⟨x, hx⟩
  let σ := Tuple.sort (fun i => x i 0)
  have hs : Monotone (fun i => x (σ i) 0) := Tuple.monotone_sort (fun i => x i 0)
  exact h _ ((hx.reindex σ.toEmbedding).orderConditions hs)

theorem not_existsConfiguration_two_five : ¬ ExistsConfiguration 2 5 :=
  not_existsConfiguration_of_orderConditions Certificates.two

theorem not_existsConfiguration_three_seven : ¬ ExistsConfiguration 3 7 :=
  not_existsConfiguration_of_orderConditions Certificates.three

theorem not_existsConfiguration_four_nine : ¬ ExistsConfiguration 4 9 :=
  not_existsConfiguration_of_orderConditions Certificates.four

/-- The upper bound for every positive dimension below five. -/
theorem cardinality_le {d m : ℕ} (hd : 1 ≤ d) (hd4 : d ≤ 4)
    (h : ExistsConfiguration d m) : m ≤ 2 * d := by
  by_contra hn
  have hm : 2 * d + 1 ≤ m := by omega
  have hx := h.restrict hm
  interval_cases d
  · exact not_existsConfiguration_one_three hx
  · exact not_existsConfiguration_two_five hx
  · exact not_existsConfiguration_three_seven hx
  · exact not_existsConfiguration_four_nine hx

/-- Exact existence classification, with the dimension and point count explicit. -/
theorem existsConfiguration_iff_card_le {d m : ℕ} (hd : 1 ≤ d) (hd4 : d ≤ 4) :
    ExistsConfiguration d m ↔ m ≤ 2 * d :=
  ⟨cardinality_le hd hd4, fun hm => (existsConfiguration_two_mul d).restrict hm⟩

/-- The same sharp upper bound for arbitrary finite sets and positive common distances. -/
theorem finset_card_le {d : ℕ} (hd : 1 ≤ d) (hd4 : d ≤ 4) (s : Finset (Space d))
    {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = r) : s.card ≤ 2 * d := by
  classical
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by simp)).symm
  have hx : IsEquilateral (fun i => (e i : Space d)) r := by
    refine ⟨hr, fun i j hij => h _ (e i).property _ (e j).property ?_⟩
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  exact cardinality_le hd hd4 ⟨_, hx.normalize⟩

/-- The five-dimensional lower bound is already attained by the signed coordinate vectors. -/
theorem existsConfiguration_five_ten : ExistsConfiguration 5 10 :=
  existsConfiguration_two_mul 5

/-- Every constant-coordinate family in dimension five has at most eight points. -/
theorem five_cardinality_le_of_constant_coordinate {m : ℕ} {x : Fin m → Space 5}
    {r c : ℝ} (h : IsEquilateral x r) (k : Fin 5) (hc : ∀ i, x i k = c) : m ≤ 8 :=
  cardinality_le (d := 4) (by decide) (by decide)
    ⟨_, (h.dropCoordinate k hc).normalize⟩

/-- The next target is exactly the feasibility of one of the eleven-point order systems. -/
theorem five_eleven_iff_orderFeasible :
    ExistsConfiguration 5 11 ↔ ∃ σ : CoordinateOrders 5 11, OrderFeasible σ :=
  existsConfiguration_iff_orderFeasible

end TaxicabEquilateral
