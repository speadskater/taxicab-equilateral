/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TaxicabEquilateral.Midset

import Mathlib.Tactic

/-!
# Finite equilateral configurations in taxicab space

The dimension is independent of the norm exponent, which is always one.
Configurations need not be affinely independent. The common distance is strictly
positive, so distinct labels represent distinct points.
-/

@[expose] public section

namespace TaxicabEquilateral

/-- The standard finite-dimensional taxicab normed space. -/
abbrev Space (d : ℕ) := PiLp 1 (fun _ : Fin d => ℝ)

/-- Coordinate form of the actual metric. -/
theorem dist_eq_sum {d : ℕ} (x y : Space d) :
    dist x y = ∑ k, |x k - y k| := by
  simpa only [Real.dist_eq] using PiLp.dist_eq_of_L1 x y

/-- A labelled equilateral configuration with a specified positive common distance. -/
def IsEquilateral {ι : Type*} {d : ℕ} (x : ι → Space d) (r : ℝ) : Prop :=
  0 < r ∧ ∀ i j, i ≠ j → dist (x i) (x j) = r

theorem IsEquilateral.injective {ι : Type*} {d : ℕ} {x : ι → Space d} {r : ℝ}
    (h : IsEquilateral x r) : Function.Injective x := by
  intro i j hij
  by_contra hne
  have hd := h.2 i j hne
  rw [hij, dist_self] at hd
  exact (ne_of_gt h.1) hd.symm

theorem IsEquilateral.reindex {ι κ : Type*} {d : ℕ} {x : ι → Space d} {r : ℝ}
    (h : IsEquilateral x r) (f : κ ↪ ι) : IsEquilateral (x ∘ f) r :=
  ⟨h.1, fun i j hij => h.2 (f i) (f j) (f.injective.ne hij)⟩

/-- Scaling by the reciprocal common distance gives a unit configuration. -/
theorem IsEquilateral.normalize {ι : Type*} {d : ℕ} {x : ι → Space d} {r : ℝ}
    (h : IsEquilateral x r) : IsEquilateral (fun i => r⁻¹ • x i) 1 := by
  refine ⟨zero_lt_one, fun i j hij => ?_⟩
  rw [dist_smul₀, h.2 i j hij, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h.1)]
  exact inv_mul_cancel₀ h.1.ne'

/-- A unit configuration is exactly a solution of the coordinate distance equations. -/
theorem isEquilateral_one_iff {ι : Type*} {d : ℕ} (x : ι → Space d) :
    IsEquilateral x 1 ↔ ∀ i j, i ≠ j → ∑ k, |x i k - x j k| = 1 := by
  simp only [IsEquilateral, zero_lt_one, true_and, dist_eq_sum]

/-- Equilateral configurations exist with this dimension and number of labels. -/
def ExistsConfiguration (d m : ℕ) : Prop :=
  ∃ x : Fin m → Space d, IsEquilateral x 1

theorem existsConfiguration_iff {d m : ℕ} :
    ExistsConfiguration d m ↔ ∃ x : Fin m → Space d, ∃ r, IsEquilateral x r := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, 1, hx⟩
  · rintro ⟨x, r, hx⟩
    exact ⟨_, hx.normalize⟩

/-- The remaining points lie in genuine metric midsets of any two selected points. -/
theorem IsEquilateral.mem_midset {ι : Type*} {d : ℕ} {x : ι → Space d} {r : ℝ}
    (h : IsEquilateral x r) {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j) :
    x k ∈ Metric.midset {x i} {x j} := by
  rw [Metric.midset_singleton_singleton]
  exact (h.2 k i hki).trans (h.2 k j hkj).symm

/-- The signed coordinate vectors give the conjectured lower bound. -/
def signedBasis (d : ℕ) (i : Fin d × Bool) : Space d :=
  PiLp.single 1 i.1 (if i.2 then 1 else -1)

theorem signedBasis_equilateral (d : ℕ) : IsEquilateral (signedBasis d) 2 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨i, s⟩ ⟨j, t⟩ hij
  by_cases he : i = j
  · subst j
    cases s <;> cases t <;> norm_num [signedBasis, PiLp.dist_single_same, Real.dist_eq] at *
  · rw [dist_eq_sum]
    have hterm (k : Fin d) :
        |signedBasis d (i, s) k - signedBasis d (j, t) k| =
          (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
      by_cases hki : k = i <;> by_cases hkj : k = j <;>
        cases s <;> cases t <;> simp_all [signedBasis, PiLp.single_apply]
    simp_rw [hterm, Finset.sum_add_distrib]
    norm_num

theorem existsConfiguration_two_mul (d : ℕ) : ExistsConfiguration d (2 * d) := by
  let e : Fin (2 * d) ≃ Fin d × Bool :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  exact ⟨_, ((signedBasis_equilateral d).reindex e.toEmbedding).normalize⟩

/-- Three distinct labels cannot have a common positive distance on the real line. -/
theorem not_existsConfiguration_one_three : ¬ ExistsConfiguration 1 3 := by
  rintro ⟨x, hx⟩
  have h01 := hx.2 0 1 (by decide)
  have h02 := hx.2 0 2 (by decide)
  have h12 := hx.2 1 2 (by decide)
  simp only [dist_eq_sum, Fin.sum_univ_one] at h01 h02 h12
  simp only [abs_eq_max_neg] at h01 h02 h12
  grind

end TaxicabEquilateral
