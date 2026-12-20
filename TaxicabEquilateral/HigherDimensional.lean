/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

public import TaxicabEquilateral.LowDimensional
public import TaxicabEquilateral.Analytic.ScalarReduction
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.IntervalCases

/-!
# Sharp equilateral bounds through dimension six

Bridges the analytic clipping, weighted energy, and Dirichlet test-function
proof (adapted from Drew Gallinger's Apache-2.0 formalization `kusnerl1-lean`)
to `TaxicabEquilateral.Space` and `ExistsConfiguration`, proving
`e(ℓ₁ᵈ) = 2 * d` for all `1 ≤ d ≤ 6`, including `e(ℓ₁⁵) = 10` and `e(ℓ₁⁶) = 12`.
-/

@[expose] public section

namespace TaxicabEquilateral

/-- Analytic exclusion of `2 * d + 1` equilateral points for `2 ≤ d ≤ 6`. -/
theorem not_existsConfiguration_analytic {d : ℕ} (hd2 : 2 ≤ d) (hd6 : d ≤ 6) :
    ¬ ExistsConfiguration d (2 * d + 1) := by
  rintro ⟨x, hx⟩
  exact Analytic.no_scalar_solution hd2 hd6 _ _
    (Analytic.scalar_obstruction hd2 (Analytic.unitEquilateral_of_isEquilateral hx))

/-- No eleven equilateral points exist in five-dimensional taxicab space. -/
theorem not_existsConfiguration_five_eleven : ¬ ExistsConfiguration 5 11 :=
  not_existsConfiguration_analytic (by decide) (by decide)

/-- No thirteen equilateral points exist in six-dimensional taxicab space. -/
theorem not_existsConfiguration_six_thirteen : ¬ ExistsConfiguration 6 13 :=
  not_existsConfiguration_analytic (by decide) (by decide)

/-- Twelve equilateral points exist in six-dimensional taxicab space. -/
theorem existsConfiguration_six_twelve : ExistsConfiguration 6 12 :=
  existsConfiguration_two_mul 6

/-- Sharp cardinality upper bound for every positive dimension through six. -/
theorem cardinality_le_six {d m : ℕ} (hd : 1 ≤ d) (hd6 : d ≤ 6)
    (h : ExistsConfiguration d m) : m ≤ 2 * d := by
  by_contra hn
  have hm : 2 * d + 1 ≤ m := by omega
  have hx := h.restrict hm
  interval_cases d
  · exact not_existsConfiguration_one_three hx
  · exact not_existsConfiguration_analytic (by decide) (by decide) hx
  · exact not_existsConfiguration_analytic (by decide) (by decide) hx
  · exact not_existsConfiguration_analytic (by decide) (by decide) hx
  · exact not_existsConfiguration_five_eleven hx
  · exact not_existsConfiguration_six_thirteen hx

/-- Exact finite existence classification for `1 ≤ d ≤ 6`. -/
theorem existsConfiguration_iff_card_le_six {d m : ℕ} (hd : 1 ≤ d) (hd6 : d ≤ 6) :
    ExistsConfiguration d m ↔ m ≤ 2 * d :=
  ⟨cardinality_le_six hd hd6, fun hm => (existsConfiguration_two_mul d).restrict hm⟩

/-- Sharp upper bound for arbitrary finite subsets of `Space d` with `1 ≤ d ≤ 6`. -/
theorem finset_card_le_six {d : ℕ} (hd : 1 ≤ d) (hd6 : d ≤ 6) (s : Finset (Space d))
    {r : ℝ} (hr : 0 < r)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dist x y = r) : s.card ≤ 2 * d := by
  classical
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by simp)).symm
  have hx : IsEquilateral (fun i => (e i : Space d)) r := by
    refine ⟨hr, fun i j hij => h _ (e i).property _ (e j).property ?_⟩
    intro heq
    exact hij (e.injective (Subtype.ext heq))
  exact cardinality_le_six hd hd6 ⟨_, hx.normalize⟩

/-- An arbitrary (not necessarily finite) equilateral subset of `Space d`. -/
def IsEquilateralSet {d : ℕ} (S : Set (Space d)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = r

/-- Equilateral dimension of `Space d` as an extended natural number. -/
noncomputable def equilateralDimension (d : ℕ) : ℕ∞ :=
  sSup {k | ∃ S : Set (Space d), IsEquilateralSet S ∧ S.encard = k}

/-- Signed coordinate vectors establish the lower bound `2 * d ≤ equilateralDimension d`. -/
theorem equilateralDimension_lower (d : ℕ) : (2 * d : ℕ) ≤ equilateralDimension d := by
  classical
  obtain ⟨x, hx⟩ := existsConfiguration_two_mul d
  let S : Finset (Space d) := Finset.univ.image x
  apply le_sSup
  refine ⟨(S : Set (Space d)), ⟨1, hx.1, ?_⟩, ?_⟩
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact hx.2 i j (fun hij => hab (congrArg x hij))
  · have hcard : S.card = 2 * d := by
      rw [Finset.card_image_of_injective _ hx.injective, Finset.card_univ, Fintype.card_fin]
    exact (Set.encard_coe_eq_coe_finsetCard S).trans (by simp [hcard])

/-- Any finite exclusion lifts to an `encard` bound for arbitrary equilateral sets. -/
theorem equilateral_encard_le_of_exclusion {d N : ℕ}
    (hex : ¬ ExistsConfiguration d (N + 1))
    {S : Set (Space d)} (hS : IsEquilateralSet S) : S.encard ≤ N := by
  classical
  by_contra H
  have hlt : (N : ℕ∞) < S.encard := lt_of_not_ge H
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ S.encard := by
    simpa using ENat.natCast_add_one_le_iff.mpr hlt
  obtain ⟨t, htS, htc⟩ := Set.exists_subset_encard_eq hle
  have htfin := Set.finite_of_encard_eq_coe htc
  let : Fintype t := htfin.fintype
  have hcard : Fintype.card t = N + 1 := by
    have Hc : (Fintype.card t : ℕ∞) = N + 1 := by
      change ENat.card t = _ at htc
      rw [ENat.card_eq_coe_fintype_card] at htc
      exact htc
    exact_mod_cast Hc
  let e : t ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hcard
  let x : Fin (N + 1) → Space d := fun i => (e.symm i).val
  obtain ⟨r, hr, hdist⟩ := hS
  have hx : IsEquilateral x r := by
    refine ⟨hr, fun i j hij => hdist _ (htS (e.symm i).property) _ (htS (e.symm j).property) ?_⟩
    intro heq
    exact hij (e.symm.injective (Subtype.ext heq))
  exact hex ⟨_, hx.normalize⟩

/-- Any finite exclusion implies every equilateral set is finite of cardinality at most `N`. -/
theorem equilateral_finite_of_exclusion {d N : ℕ}
    (hex : ¬ ExistsConfiguration d (N + 1))
    {S : Set (Space d)} (hS : IsEquilateralSet S) : S.Finite ∧ S.ncard ≤ N :=
  Set.encard_le_coe_iff_finite_ncard_le.mp (equilateral_encard_le_of_exclusion hex hS)

/-- Extended-cardinality upper bound for arbitrary equilateral sets in dimensions `1 ≤ d ≤ 6`. -/
theorem equilateral_encard_le_six {d : ℕ} (hd : 1 ≤ d) (hd6 : d ≤ 6)
    {S : Set (Space d)} (hS : IsEquilateralSet S) : S.encard ≤ 2 * d := by
  have hex : ¬ ExistsConfiguration d (2 * d + 1) := fun h => by
    have := cardinality_le_six hd hd6 h
    omega
  exact equilateral_encard_le_of_exclusion hex hS

/-- Every equilateral set in dimensions `1 ≤ d ≤ 6` is finite with at most `2 * d` points. -/
theorem equilateral_finite_six {d : ℕ} (hd : 1 ≤ d) (hd6 : d ≤ 6)
    {S : Set (Space d)} (hS : IsEquilateralSet S) : S.Finite ∧ S.ncard ≤ 2 * d :=
  Set.encard_le_coe_iff_finite_ncard_le.mp (equilateral_encard_le_six hd hd6 hS)

/-- Exact equilateral dimension `e(ℓ₁ᵈ) = 2 * d` for every `1 ≤ d ≤ 6`. -/
theorem equilateralDimension_eq_six {d : ℕ} (hd : 1 ≤ d) (hd6 : d ≤ 6) :
    equilateralDimension d = (2 * d : ℕ) := by
  apply le_antisymm _ (equilateralDimension_lower d)
  apply sSup_le
  rintro k ⟨S, hS, rfl⟩
  exact equilateral_encard_le_six hd hd6 hS

/-- The equilateral dimension of five-dimensional taxicab space is ten. -/
theorem equilateralDimension_five : equilateralDimension 5 = 10 :=
  equilateralDimension_eq_six (by decide) (by decide)

/-- The equilateral dimension of six-dimensional taxicab space is twelve. -/
theorem equilateralDimension_six : equilateralDimension 6 = 12 :=
  equilateralDimension_eq_six (by decide) (by decide)

end TaxicabEquilateral
