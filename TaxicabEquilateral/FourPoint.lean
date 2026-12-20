/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

public import TaxicabEquilateral.Basic

/-!
# Necessary four-point separation conditions

A coordinate contributes a nonnegative gap to each singleton split or pair
split of four labels. Equidistance forces equal total gaps for the four
singleton splits, and separately for the three pair splits. Consequently their
strict separation predicates have equal truth values. This retains ties.
-/

@[expose] public section

namespace TaxicabEquilateral

/-- Gap isolating the first of four real coordinates, on either side. -/
def starGap (a b c d : ℝ) : ℝ :=
  max 0 (min b (min c d) - a) + max 0 (a - max b (max c d))

/-- Gap separating the first pair of real coordinates from the second pair. -/
def pairGap (a b c d : ℝ) : ℝ :=
  max 0 (min c d - max a b) + max 0 (min a b - max c d)

theorem starGap_nonneg (a b c d : ℝ) : 0 ≤ starGap a b c d :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

theorem pairGap_nonneg (a b c d : ℝ) : 0 ≤ pairGap a b c d :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

private theorem add_pos_iff_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a + b ↔ 0 < a ∨ 0 < b := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    linarith
  · rintro (h | h) <;> linarith

theorem starGap_pos_iff (a b c d : ℝ) :
    0 < starGap a b c d ↔
      (a < b ∧ a < c ∧ a < d) ∨ (b < a ∧ c < a ∧ d < a) := by
  unfold starGap
  rw [add_pos_iff_of_nonneg (le_max_left _ _) (le_max_left _ _)]
  simp only [lt_max_iff, lt_self_iff_false, false_or, sub_pos, lt_min_iff, max_lt_iff]

theorem pairGap_pos_iff (a b c d : ℝ) :
    0 < pairGap a b c d ↔
      ((a < c ∧ a < d) ∧ (b < c ∧ b < d)) ∨
        ((c < a ∧ c < b) ∧ (d < a ∧ d < b)) := by
  unfold pairGap
  rw [add_pos_iff_of_nonneg (le_max_left _ _) (le_max_left _ _)]
  simp only [lt_max_iff, lt_self_iff_false, false_or, sub_pos, lt_min_iff, max_lt_iff]
  tauto

theorem starGap_difference (a b c d : ℝ) :
    2 * (starGap a b c d - starGap b a c d) =
      |a - c| + |a - d| - |b - c| - |b - d| := by
  unfold starGap
  simp only [abs_eq_max_neg]
  grind (splits := 16)

theorem pairGap_difference (a b c d : ℝ) :
    2 * (pairGap a b c d - pairGap a c b d) =
      |a - c| + |b - d| - |a - b| - |c - d| := by
  unfold pairGap
  simp only [abs_eq_max_neg]
  grind (splits := 16)

/-- Strict coordinate comparisons; equality is represented by neither direction. -/
abbrev Comparisons (d m : ℕ) := Fin d → Fin m → Fin m → Prop

/-- Some coordinate strictly isolates the first point from the other three. -/
def Star {d m : ℕ} (R : Comparisons d m) (a b c e : Fin m) : Prop :=
  ∃ k, (R k a b ∧ R k a c ∧ R k a e) ∨ (R k b a ∧ R k c a ∧ R k e a)

/-- Some coordinate strictly separates two pairs of points. -/
def Pair {d m : ℕ} (R : Comparisons d m) (a b c e : Fin m) : Prop :=
  ∃ k, ((R k a c ∧ R k a e) ∧ (R k b c ∧ R k b e)) ∨
    ((R k c a ∧ R k c b) ∧ (R k e a ∧ R k e b))

/-- The strict comparison relation of actual coordinates. -/
def comparisons {d m : ℕ} (x : Fin m → Space d) : Comparisons d m :=
  fun k i j => x i k < x j k

theorem star_iff_sum_pos {d m : ℕ} (x : Fin m → Space d) (a b c e : Fin m) :
    Star (comparisons x) a b c e ↔ 0 < ∑ k, starGap (x a k) (x b k) (x c k) (x e k) := by
  rw [Finset.sum_pos_iff_of_nonneg (fun k _ => starGap_nonneg _ _ _ _)]
  simp only [Finset.mem_univ, true_and, Star, comparisons, starGap_pos_iff]

theorem pair_iff_sum_pos {d m : ℕ} (x : Fin m → Space d) (a b c e : Fin m) :
    Pair (comparisons x) a b c e ↔ 0 < ∑ k, pairGap (x a k) (x b k) (x c k) (x e k) := by
  rw [Finset.sum_pos_iff_of_nonneg (fun k _ => pairGap_nonneg _ _ _ _)]
  simp only [Finset.mem_univ, true_and, Pair, comparisons, pairGap_pos_iff]

theorem IsEquilateral.star_swap {d m : ℕ} {x : Fin m → Space d} {r : ℝ}
    (h : IsEquilateral x r) {a b c e : Fin m}
    (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) :
    Star (comparisons x) a b c e ↔ Star (comparisons x) b a c e := by
  have hid :
      2 * ((∑ k, starGap (x a k) (x b k) (x c k) (x e k)) -
        ∑ k, starGap (x b k) (x a k) (x c k) (x e k)) =
      dist (x a) (x c) + dist (x a) (x e) - dist (x b) (x c) - dist (x b) (x e) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [starGap_difference]
    simp only [dist_eq_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h.2 a c hac, h.2 a e hae, h.2 b c hbc, h.2 b e hbe] at hid
  rw [star_iff_sum_pos, star_iff_sum_pos]
  have heq : (∑ k, starGap (x a k) (x b k) (x c k) (x e k)) =
      ∑ k, starGap (x b k) (x a k) (x c k) (x e k) := by linarith
  rw [heq]

theorem IsEquilateral.pair_swap {d m : ℕ} {x : Fin m → Space d} {r : ℝ}
    (h : IsEquilateral x r) {a b c e : Fin m}
    (hac : a ≠ c) (hbe : b ≠ e) (hab : a ≠ b) (hce : c ≠ e) :
    Pair (comparisons x) a b c e ↔ Pair (comparisons x) a c b e := by
  have hid :
      2 * ((∑ k, pairGap (x a k) (x b k) (x c k) (x e k)) -
        ∑ k, pairGap (x a k) (x c k) (x b k) (x e k)) =
      dist (x a) (x c) + dist (x b) (x e) - dist (x a) (x b) - dist (x c) (x e) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [pairGap_difference]
    simp only [dist_eq_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h.2 a c hac, h.2 b e hbe, h.2 a b hab, h.2 c e hce] at hid
  rw [pair_iff_sum_pos, pair_iff_sum_pos]
  have heq : (∑ k, pairGap (x a k) (x b k) (x c k) (x e k)) =
      ∑ k, pairGap (x a k) (x c k) (x b k) (x e k) := by linarith
  rw [heq]

/-- Necessary finite order conditions, with the first coordinate sorted. -/
structure OrderConditions {d m : ℕ} (R : Comparisons (d + 1) m) : Prop where
  sorted : ∀ i j, i < j → ¬ R 0 j i
  asymm : ∀ k i j, R k i j → ¬ R k j i
  trans : ∀ k i j l, R k i j → R k j l → R k i l
  negTrans : ∀ k i j l, ¬ R k i j → ¬ R k j l → ¬ R k i l
  distinct : ∀ i j, i ≠ j → ∃ k, R k i j ∨ R k j i
  star : ∀ a b c e, a < b → b < c → c < e →
    (Star R a b c e ↔ Star R b a c e) ∧
    (Star R a b c e ↔ Star R c a b e) ∧
    (Star R a b c e ↔ Star R e a b c)
  pair : ∀ a b c e, a < b → b < c → c < e →
    (Pair R a b c e ↔ Pair R a c b e) ∧
    (Pair R a b c e ↔ Pair R a e b c)

theorem IsEquilateral.orderConditions {d m : ℕ} {x : Fin m → Space (d + 1)} {r : ℝ}
    (h : IsEquilateral x r) (hs : Monotone (fun i => x i 0)) :
    OrderConditions (comparisons x) where
  sorted i j hij := not_lt.mpr (hs hij.le)
  asymm _ _ _ := lt_asymm
  trans _ _ _ _ := lt_trans
  negTrans _ _ _ _ hij hjl := not_lt.mpr ((not_lt.mp hjl).trans (not_lt.mp hij))
  distinct i j hij := by
    by_contra hn
    push Not at hn
    have heq : x i = x j := by
      ext k
      exact le_antisymm (not_lt.mp (hn k).2) (not_lt.mp (hn k).1)
    exact hij (h.injective heq)
  star a b c e hab hbc hce := by
    have h₁ := h.star_swap (hab.trans hbc).ne ((hab.trans hbc).trans hce).ne
      hbc.ne (hbc.trans hce).ne
    have h₂ := h.star_swap hab.ne ((hab.trans hbc).trans hce).ne
      hbc.ne' hce.ne
    have h₃ := h.star_swap hab.ne (hab.trans hbc).ne (hbc.trans hce).ne' hce.ne'
    refine ⟨h₁, ?_, ?_⟩
    · simpa only [Star, and_left_comm, and_assoc] using h₂
    · simpa only [Star, and_left_comm, and_assoc, and_comm] using h₃
  pair a b c e hab hbc hce := by
    have h₁ := h.pair_swap (hab.trans hbc).ne (hbc.trans hce).ne hab.ne hce.ne
    have h₂ := h.pair_swap ((hab.trans hbc).trans hce).ne hbc.ne hab.ne hce.ne'
    refine ⟨h₁, ?_⟩
    simpa only [Pair, and_left_comm, and_assoc, and_comm] using h₂

end TaxicabEquilateral
