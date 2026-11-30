/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are copied or adapted from mizar/PseudoPrimeLean
(https://github.com/mizar/PseudoPrimeLean, commit c6794791eec24f296a3cead936ecf190d997565a),
Copyright (c) 2026 Mizar, Apache License 2.0; source files:
  PseudoPrime/LLS/PaperStatements/PrimePowerFiniteComparison.lean
  PseudoPrime/LLS/PaperStatements/LogLValueComparison.lean
(vendored in this repository). Changes made by Touko Ursin on 2026-11-30:
the lemmas are restated for a function `f : ℕ → ℂ` with `f (p^k) = (f p)^k` and `f p = 0` or
`‖f p‖ = 1` at primes, in place of a Dirichlet character.
-/
import LittlewoodZetaOne.Defs
import PseudoPrime.LLS.PaperStatements.LogLValueComparison

/-!
# Twisted sums versus untwisted sums (LLS Lemma 5.1 for a unimodular multiplicative twist)

No RH is used anywhere in this file.

Main results:
* `comparison_lower_of_primePow`: LLS Lemma 5.1 for any `f : ℕ → ℂ` with `f (p^k) = (f p)^k`
  and `f p = 0 ∨ ‖f p‖ = 1` at primes.
* `log_sum_ge_unsigned_of_primePow`: the analogue of `character_log_sum_ge_unsigned` for such `f`.
* `twistSumBounds`: the three inequalities of `TwistSumBounds t x` for `x ≥ 100`.

Parts of the proofs are adapted from `PseudoPrime/LLS/PaperStatements/PrimePowerFiniteComparison.lean`
and `PseudoPrime/LLS/PaperStatements/LogLValueComparison.lean` (mizar/PseudoPrimeLean, Apache-2.0).
-/

open Complex
open PseudoPrime.LLS.PaperStatements
open PseudoPrime.AnalyticNumberTheory.Arithmetic

namespace LittlewoodZetaOne.Parts.TwistSums

/-! ## The twist -/

theorem twist_norm (t : ℝ) {n : ℕ} (hn : 0 < n) : ‖twist t n‖ = 1 := by
  unfold twist
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

theorem twist_pow (t : ℝ) (p k : ℕ) : twist t (p ^ k) = twist t p ^ k := by
  unfold twist
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem twist_mul (t : ℝ) (m n : ℕ) : twist t (m * n) = twist t m * twist t n := by
  unfold twist
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]

theorem twist_one (t : ℝ) : twist t 1 = 1 := by
  unfold twist
  simp

theorem twist_re_le_one (t : ℝ) {n : ℕ} (hn : 0 < n) : (twist t n).re ≤ 1 :=
  (Complex.re_le_norm _).trans (twist_norm t hn).le

theorem twist_abs_re_le_one (t : ℝ) {n : ℕ} (hn : 0 < n) : |(twist t n).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (twist_norm t hn).le

/-! ## Nonnegativity of the weights -/

theorem logWeight_nonneg {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ Finset.Ioc 0 ⌊x⌋₊) :
    0 ≤ ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n) *
      (Real.log (x / n) / Real.log x) := by
  have h := Finset.mem_Ioc.mp hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h.1
  have hnx : (n : ℝ) ≤ x := (by exact_mod_cast h.2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
    (Nat.floor_le (zero_le_one.trans hx))
  have h1 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h2 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h3 : 0 ≤ Real.log (x / n) :=
    Real.log_nonneg ((one_le_div (lt_of_lt_of_le zero_lt_one hn1)).mpr hnx)
  have h4 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  positivity

theorem recWeight_nonneg {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ Finset.Ioc 0 ⌊x⌋₊) :
    0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) * (1 - (n : ℝ) / x) := by
  have h := Finset.mem_Ioc.mp hn
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hnx : (n : ℝ) ≤ x := (by exact_mod_cast h.2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
    (Nat.floor_le hx0.le)
  have h4 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have h5 : 0 ≤ 1 - (n : ℝ) / x := sub_nonneg.mpr ((div_le_one hx0).mpr hnx)
  positivity

/-! ## Inequalities (1) and (2) -/

/-- `Re Σ n^{-it} w(n) ≤ Σ w(n)` for the logarithmic weight. Needs only `x ≥ 1`. -/
theorem logSum_re_le (t : ℝ) {x : ℝ} (hx : 1 ≤ x) : (logSum t x).re ≤ logLValueSum x := by
  unfold logSum logLValueSum
  rw [Complex.re_sum]
  apply Finset.sum_le_sum
  intro n hn
  rw [Complex.re_mul_ofReal]
  have hw := logWeight_nonneg hx hn
  have hr := twist_re_le_one t (Finset.mem_Ioc.mp hn).1
  nlinarith only [hw, hr]

/-- `|Re Σ n^{-it} w(n)| ≤ Σ w(n)` for the reciprocal weight. Needs only `x ≥ 1`. -/
theorem abs_recSum_re_le (t : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    |(recSum t x).re| ≤ reciprocalWeightedMangoldtSum x := by
  unfold recSum reciprocalWeightedMangoldtSum reciprocalWeightedMangoldtTerm
  rw [Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro n hn
  rw [Complex.re_mul_ofReal, abs_mul, abs_of_nonneg (recWeight_nonneg hx hn)]
  have hw := recWeight_nonneg hx hn
  have hr := twist_abs_re_le_one t (Finset.mem_Ioc.mp hn).1
  nlinarith only [hw, hr]

/-! ## Lemma 5.1 for a function multiplicative on prime powers -/

/-- Per-prime comparison for a complex number `z` with `z = 0` or `‖z‖ = 1`
(adapted from `prime_character_interval_comparison`, PseudoPrime, Apache-2.0). -/
theorem prime_interval_comparison {x : ℝ} (hx : 100 ≤ x) {p : ℕ} (hp : p.Prime)
    (hpx : (p : ℝ) ≤ x) {z : ℂ} (hz : z = 0 ∨ ‖z‖ = 1) :
    (∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), primePowerComparisonWeight x p k * (-1 : ℝ) ^ k) ≤
      ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), primePowerComparisonWeight x p k * (z ^ k).re := by
  rcases hz with hc | hc
  · have hs :
      (∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), primePowerComparisonWeight x p k * (z ^ k).re) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [hc, zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1), Complex.zero_re, mul_zero]
    rw [hs]
    exact prime_alternating_sum_nonpos (le_trans (by norm_num only : (1 : ℝ) ≤ 100) hx) hp
  · have h := prime_unit_interval_comparison hx hp hpx hc
    simpa only [mul_sub, Finset.sum_sub_distrib, sub_nonneg] using h

/-- Prime-power reindexing of the `f`-weighted comparison sum
(adapted from `character_log_sum_eq_primePower`, PseudoPrime, Apache-2.0). No hypothesis on `f`. -/
theorem comparison_sum_re_eq_primePower (f : ℕ → ℂ) (x : ℝ) :
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          f n *
            (ArithmeticFunction.vonMangoldt n *
                (1 / ((n : ℝ) * Real.log n) - 1 / (x * Real.log x)) :
              ℝ)).re =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊,
        ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), primePowerComparisonWeight x p k * (f (p ^ k)).re := by
  classical
  rw [Complex.re_sum, ← Finset.Icc_add_one_left_eq_Ioc]
  simp only [Complex.re_mul_ofReal]
  let g : ℕ → ℝ := fun n ↦
    (f n).re *
      (ArithmeticFunction.vonMangoldt n * (1 / ((n : ℝ) * Real.log n) - 1 / (x * Real.log x)))
  have hg : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with IsPrimePow n, g n) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n := by
    apply Finset.sum_filter_of_ne
    intro n _ hn
    by_contra hp
    have hz := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp
    exact hn (by dsimp only [g]; rw [hz, zero_mul, mul_zero])
  change (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) = _
  rw [← hg, sum_primePow_eq_sum_primesLE]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro k _
  simp only [g, primePowerComparisonWeight, Nat.cast_pow]
  ring

/-- **LLS Lemma 5.1, general form.** For `f : ℕ → ℂ` with `f (p^k) = (f p)^k` and
`f p = 0 ∨ ‖f p‖ = 1` at primes, and `x ≥ 100`, the alternating prime-power sum is at most the real
part of the `f`-weighted comparison sum. -/
theorem comparison_lower_of_primePow (f : ℕ → ℂ)
    (hpow : ∀ p k : ℕ, p.Prime → f (p ^ k) = f p ^ k)
    (hnorm : ∀ p : ℕ, p.Prime → f p = 0 ∨ ‖f p‖ = 1) {x : ℝ} (hx : 100 ≤ x) :
    alternatingPrimePowerSum x ≤
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          f n *
            (ArithmeticFunction.vonMangoldt n *
                (1 / ((n : ℝ) * Real.log n) - 1 / (x * Real.log x)) :
              ℝ)).re := by
  rw [comparison_sum_re_eq_primePower]
  unfold alternatingPrimePowerSum
  apply Finset.sum_le_sum
  intro p hp
  have h := Nat.mem_primesLE.mp hp
  have hc :=
    prime_interval_comparison hx h.2
      ((by exact_mod_cast h.1 : (p : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
        (Nat.floor_le (le_trans (by norm_num only : (0 : ℝ) ≤ 100) hx))) (hnorm p h.2)
  have e1 : (∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊),
      ArithmeticFunction.vonMangoldt (p ^ k) * (-1 : ℝ) ^ k *
        (1 / ((p : ℝ) ^ k * Real.log ((p : ℝ) ^ k)) - 1 / (x * Real.log x))) =
      ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), primePowerComparisonWeight x p k * (-1 : ℝ) ^ k := by
    apply Finset.sum_congr rfl
    intro k _
    unfold primePowerComparisonWeight
    ring
  have e2 : (∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), primePowerComparisonWeight x p k * (f (p ^ k)).re) =
      ∑ k ∈ Finset.Icc 1 (p.log ⌊x⌋₊), primePowerComparisonWeight x p k * (f p ^ k).re := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hpow p k h.2]
  rw [e1, e2]
  exact hc

/-- Split of the `f`-weighted comparison sum into the logarithmic and reciprocal sums
(adapted from `character_comparison_sum_eq`, PseudoPrime, Apache-2.0). No hypothesis on `f`. -/
theorem comparison_sum_eq (f : ℕ → ℂ) {x : ℝ} (hx : 1 < x) :
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        f n *
          (ArithmeticFunction.vonMangoldt n * (1 / ((n : ℝ) * Real.log n) - 1 / (x * Real.log x)) :
            ℝ)) =
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          f n *
            ((ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n) *
              (Real.log (x / n) / Real.log x) : ℝ) : ℂ)) +
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          f n * ((ArithmeticFunction.vonMangoldt n / (n : ℝ) * (1 - (n : ℝ) / x) : ℝ) : ℂ)) /
          (Real.log x : ℂ) := by
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [comparison_weight_split hx (Finset.mem_Ioc.mp hn).1]
  unfold reciprocalWeightedMangoldtTerm
  simp only [Complex.ofReal_add, Complex.ofReal_div]
  ring

/-- **General analogue of `character_log_sum_ge_unsigned`** (LLS Lemma 5.1 + equation (5.3)) for
`f : ℕ → ℂ` with `f (p^k) = (f p)^k` and `f p = 0 ∨ ‖f p‖ = 1` at primes. -/
theorem log_sum_ge_unsigned_of_primePow (f : ℕ → ℂ)
    (hpow : ∀ p k : ℕ, p.Prime → f (p ^ k) = f p ^ k)
    (hnorm : ∀ p : ℕ, p.Prime → f p = 0 ∨ ‖f p‖ = 1) {x : ℝ} (hx : 100 ≤ x) :
    -logLValueSum x - reciprocalWeightedMangoldtSum x / Real.log x +
          2 *
            ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with m ^ 2 ≤ ⌊x⌋₊,
              ArithmeticFunction.vonMangoldt m *
                (1 / ((m : ℝ) ^ 2 * Real.log ((m : ℝ) ^ 2)) - 1 / (x * Real.log x)) -
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          f n * ((ArithmeticFunction.vonMangoldt n / (n : ℝ) * (1 - (n : ℝ) / x) : ℝ) : ℂ)).re /
          Real.log x ≤
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          f n *
            ((ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n) *
              (Real.log (x / n) / Real.log x) : ℝ) : ℂ)).re := by
  have hx1 : (1 : ℝ) < x := lt_of_lt_of_le (by norm_num only : (1 : ℝ) < 100) hx
  have h := comparison_lower_of_primePow f hpow hnorm hx
  rw [alternatingPrimePowerSum_eq_log_sums hx1, comparison_sum_eq f hx1] at h
  simp only [Complex.add_re, Complex.div_ofReal_re] at h
  linarith only [h]

/-! ## Inequality (3) and the main statement -/

/-- Inequality (3) of `TwistSumBounds`: the exact analogue of `character_log_sum_ge_unsigned`
for the twist `n ↦ n^{-it}`. -/
theorem logSum_re_ge_unsigned (t : ℝ) {x : ℝ} (hx : 100 ≤ x) :
    -logLValueSum x - reciprocalWeightedMangoldtSum x / Real.log x +
          2 *
            ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with m ^ 2 ≤ ⌊x⌋₊,
              ArithmeticFunction.vonMangoldt m *
                (1 / ((m : ℝ) ^ 2 * Real.log ((m : ℝ) ^ 2)) - 1 / (x * Real.log x)) -
        (recSum t x).re / Real.log x ≤
      (logSum t x).re :=
  log_sum_ge_unsigned_of_primePow (twist t) (fun p k _ ↦ twist_pow t p k)
    (fun _ hp ↦ Or.inr (twist_norm t hp.pos)) hx

/-- **Twisted-sum bounds.** The three comparisons of the twisted sums with the untwisted ones. -/
theorem twistSumBounds (t : ℝ) {x : ℝ} (hx : 100 ≤ x) : TwistSumBounds t x := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num only : (1 : ℝ) ≤ 100) hx
  exact ⟨logSum_re_le t hx1, abs_recSum_re_le t hx1, logSum_re_ge_unsigned t hx⟩

end LittlewoodZetaOne.Parts.TwistSums

#print axioms LittlewoodZetaOne.Parts.TwistSums.comparison_lower_of_primePow
#print axioms LittlewoodZetaOne.Parts.TwistSums.log_sum_ge_unsigned_of_primePow
#print axioms LittlewoodZetaOne.Parts.TwistSums.twistSumBounds
