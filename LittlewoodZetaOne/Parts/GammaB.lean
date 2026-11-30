/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are copied or adapted from mizar/PseudoPrimeLean
(https://github.com/mizar/PseudoPrimeLean, commit c6794791eec24f296a3cead936ecf190d997565a),
Copyright (c) 2026 Mizar, Apache License 2.0; source files:
  PseudoPrime/AnalyticNumberTheory/Gamma/UniformDigamma.lean
(vendored in this repository). Changes made by Touko Ursin on 2026-11-30:
the bound for the unit logarithmic increment is restated with `1/‖a‖²` (upstream: `1/r²` with
`r ≤ Re a`), so that it decays in the imaginary part.
-/
import LittlewoodZetaOne.Defs
import PseudoPrime.AnalyticNumberTheory.Gamma.UniformDigamma

/-!
# Archimedean bounds

`Re ψ(σ + it/2) = log(t/2) + O(1/t)` with explicit constants, hence
`gammaTerm t, gammaTerm₀ t = ½ log(t/π) − ½ log 2 + O(1/t)` and `GammaBounds t`.

Method: `ψ(s) − log s = Σ_n (log(s+n+1) − log(s+n) − 1/(s+n))`
(`PseudoPrime…Gamma.digamma_sub_log_eq_tsum_digammaLogError`), each term is at most
`1/|s+n|² ≤ 2(1/(n+τ) − 1/(n+1+τ))` for `Re s ≥ 1`, `|Im s| ≥ τ > 0`; telescoping gives `2/τ`.
-/

open Complex
open PseudoPrime.AnalyticNumberTheory.Gamma

namespace LittlewoodZetaOne.Parts.GammaB

/-- Unit logarithmic increment minus the initial reciprocal, bounded by `1/‖a‖²` (decays in `Im a`).
Adapted from PseudoPrime/AnalyticNumberTheory/Gamma/UniformDigamma.lean
(mizar/PseudoPrimeLean, Apache-2.0), where the bound is `1/r²` with `r ≤ Re a`. -/
theorem norm_log_add_one_sub_log_sub_reciprocal_le {a : ℂ} (ha : 0 < a.re) :
    ‖Complex.log (a + 1) - Complex.log a - 1 / a‖ ≤ 1 / ‖a‖ ^ 2 := by
  have hd :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ Complex.log (a + t) - (t : ℂ) / a) (1 / (a + t) - 1 / a)
        (Set.Icc 0 1) t := by
    intro t ht
    have hslit : a + t ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      apply Or.inl
      rw [Complex.add_re, Complex.ofReal_re]
      exact add_pos_of_pos_of_nonneg ha ht.1
    have hl :=
      (((hasDerivAt_id (t : ℂ)).const_add a).clog hslit).sub ((hasDerivAt_id (t : ℂ)).div_const a)
    simpa only [id_eq, Pi.sub_apply] using hl.comp_ofReal.hasDerivWithinAt
  have hpos : 0 < ‖a‖ := ha.trans_le (Complex.re_le_norm a)
  have hb : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖1 / (a + t) - 1 / a‖ ≤ 1 / ‖a‖ ^ 2 := by
    intro t ht
    have hnt : ‖a‖ ≤ ‖a + t‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
      nlinarith [ht.1, ha, mul_nonneg ht.1 ha.le, mul_self_nonneg t]
    have ha0 : a ≠ 0 := norm_pos_iff.mp hpos
    have hat0 : a + t ≠ 0 := norm_pos_iff.mp (hpos.trans_le hnt)
    have he : 1 / (a + t) - 1 / a = -(t : ℂ) / ((a + t) * a) := by
      rw [div_sub_div _ _ hat0 ha0]
      congr 1
      ring
    rw [he, norm_div, norm_neg, Complex.norm_of_nonneg ht.1, norm_mul]
    exact
      div_le_div₀ zero_le_one ht.2.le (sq_pos_of_pos hpos)
        (by simpa only [pow_two] using mul_le_mul hnt le_rfl hpos.le (norm_nonneg (a + t)))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hd hb
  simpa only [Complex.ofReal_one, Complex.ofReal_zero, add_zero, zero_div, sub_zero, sub_sub,
    add_comm (1 / a) (Complex.log a)] using h

/-- Telescoping majorant for the terms of the digamma–log error series. -/
theorem norm_digammaLogError_le_telescope {s : ℂ} (hs : 1 ≤ s.re) {τ : ℝ} (hτ : 0 < τ)
    (him : τ ≤ |s.im|) (n : ℕ) :
    ‖digammaLogError s n‖ ≤ 2 * (1 / ((n : ℝ) + τ) - 1 / ((n : ℝ) + 1 + τ)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hre : 0 < (s + n).re := by
    rw [Complex.add_re, Complex.natCast_re]; linarith
  have h := norm_log_add_one_sub_log_sub_reciprocal_le hre
  have h1 : (0 : ℝ) < n + τ := by linarith
  have h2 : (0 : ℝ) < n + 1 + τ := by linarith
  have hsq : ((n : ℝ) + τ) * ((n : ℝ) + 1 + τ) / 2 ≤ ‖s + n‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, add_zero]
    have h4 : τ * τ ≤ s.im * s.im := by
      have := mul_self_le_mul_self hτ.le him
      rwa [abs_mul_abs_self] at this
    have h3 : ((n : ℝ) + 1) * ((n : ℝ) + 1) ≤ (s.re + n) * (s.re + n) :=
      mul_self_le_mul_self (by linarith) (by linarith)
    nlinarith [sq_nonneg ((n : ℝ) + 1 - τ), h3, h4, hn, hτ]
  have hpos : 0 < ((n : ℝ) + τ) * ((n : ℝ) + 1 + τ) / 2 := by positivity
  unfold digammaLogError
  calc ‖Complex.log (s + n + 1) - Complex.log (s + n) - 1 / (s + n)‖ ≤ 1 / ‖s + n‖ ^ 2 := h
    _ ≤ 1 / (((n : ℝ) + τ) * ((n : ℝ) + 1 + τ) / 2) := one_div_le_one_div_of_le hpos hsq
    _ = 2 * (1 / ((n : ℝ) + τ) - 1 / ((n : ℝ) + 1 + τ)) := by
        field_simp
        ring

/-- **Decaying digamma–log bound**: `‖ψ(s) − log s‖ ≤ 2/τ` for `Re s ≥ 1`, `|Im s| ≥ τ > 0`. -/
theorem norm_digamma_sub_log_le_two_div {s : ℂ} (hs : 1 ≤ s.re) {τ : ℝ} (hτ : 0 < τ)
    (him : τ ≤ |s.im|) : ‖Complex.digamma s - Complex.log s‖ ≤ 2 / τ := by
  have hs' : 1 / 2 ≤ s.re := by linarith
  rw [digamma_sub_log_eq_tsum_digammaLogError hs']
  have ht := (summable_digammaLogError hs').hasSum.tendsto_sum_nat
  refine le_of_tendsto' ht.norm (fun N ↦ ?_)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc ‖∑ n ∈ Finset.range N, digammaLogError s n‖
      ≤ ∑ n ∈ Finset.range N, ‖digammaLogError s n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, 2 * (1 / ((n : ℝ) + τ) - 1 / ((n : ℝ) + 1 + τ)) :=
        Finset.sum_le_sum (fun n _ ↦ norm_digammaLogError_le_telescope hs hτ him n)
    _ = 2 * (1 / τ - 1 / ((N : ℝ) + τ)) := by
        rw [← Finset.mul_sum]
        congr 1
        have h := Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n : ℝ) + τ)) N
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] using h
    _ ≤ 2 / τ := by
        have h0 : 0 ≤ 1 / ((N : ℝ) + τ) := one_div_nonneg.mpr (by linarith)
        have h2 : 2 * (1 / τ) = 2 / τ := by ring
        linarith

/-- `log τ − 2/τ ≤ Re ψ(s) ≤ log τ + 2/τ + (Re s)²/(2τ²)` for `Re s ≥ 1`, `|Im s| = τ > 0`. -/
theorem re_digamma_bounds {s : ℂ} (hs : 1 ≤ s.re) {τ : ℝ} (hτ : 0 < τ) (him : |s.im| = τ) :
    Real.log τ - 2 / τ ≤ (Complex.digamma s).re ∧
      (Complex.digamma s).re ≤ Real.log τ + 2 / τ + s.re ^ 2 / (2 * τ ^ 2) := by
  have h := norm_digamma_sub_log_le_two_div hs hτ him.ge
  have hre : |(Complex.digamma s).re - Real.log ‖s‖| ≤ 2 / τ := by
    rw [← Complex.log_re, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h
  have hlow : τ ≤ ‖s‖ := him ▸ Complex.abs_im_le_norm s
  set x : ℝ := s.re ^ 2 / (2 * τ ^ 2) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxe : τ ^ 2 * x = s.re ^ 2 / 2 := by
    rw [hx]; field_simp
  have hup : ‖s‖ ≤ τ * (1 + x) := by
    have hnn : 0 ≤ τ * (1 + x) := by positivity
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hnn two_ne_zero).mp ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    have him2 : s.im * s.im = τ ^ 2 := by rw [← him, pow_two, abs_mul_abs_self]
    have he : (τ * (1 + x)) ^ 2 = τ ^ 2 + 2 * (τ ^ 2 * x) + (τ * x) ^ 2 := by ring
    rw [he, hxe, him2]
    nlinarith [sq_nonneg (τ * x)]
  have hlog1 : Real.log τ ≤ Real.log ‖s‖ := Real.log_le_log hτ hlow
  have hlog2 : Real.log ‖s‖ ≤ Real.log τ + x := by
    have h1 := Real.log_le_log (hτ.trans_le hlow) hup
    rw [Real.log_mul hτ.ne' (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by positivity)
    linarith
  obtain ⟨h1, h2⟩ := abs_le.mp hre
  constructor <;> linarith

/-- The same at `s = σ + i t/2`: `log(t/2) − 4/t ≤ Re ψ(s) ≤ log(t/2) + 4/t + 2σ²/t²`. -/
theorem re_digamma_half_bounds {s : ℂ} {σ t : ℝ} (hσ : 1 ≤ σ) (ht : 0 < t) (hre : s.re = σ)
    (him : s.im = t / 2) :
    Real.log (t / 2) - 4 / t ≤ (logDeriv Complex.Gamma s).re ∧
      (logDeriv Complex.Gamma s).re ≤ Real.log (t / 2) + 4 / t + 2 * σ ^ 2 / t ^ 2 := by
  have h := re_digamma_bounds (s := s) (hre ▸ hσ) (τ := t / 2) (by positivity)
    (by rw [him]; exact abs_of_pos (by positivity))
  rw [Complex.digamma_def, hre] at h
  have e1 : 2 / (t / 2) = 4 / t := by rw [div_div_eq_mul_div]; norm_num
  have e2 : σ ^ 2 / (2 * (t / 2) ^ 2) = 2 * σ ^ 2 / t ^ 2 := by
    field_simp
  rw [e1, e2] at h
  exact h

/-- The common main term `½ log(t/π) − ½ log 2` of `gammaTerm` and `gammaTerm₀`. -/
theorem main_eq {t : ℝ} (ht : 0 < t) :
    Real.log (t / Real.pi) / 2 - Real.log 2 / 2 = -Real.log Real.pi / 2 + Real.log (t / 2) / 2 := by
  rw [Real.log_div ht.ne' Real.pi_ne_zero, Real.log_div ht.ne' two_ne_zero]
  ring

/-- Two-sided explicit bounds for `gammaTerm t` (all `t > 0`). -/
theorem gammaTerm_sub_main_bounds {t : ℝ} (ht : 0 < t) :
    -(2 / t) ≤ gammaTerm t - (Real.log (t / Real.pi) / 2 - Real.log 2 / 2) ∧
      gammaTerm t - (Real.log (t / Real.pi) / 2 - Real.log 2 / 2) ≤ 2 / t + 9 / (4 * t ^ 2) := by
  have e : (3 + (t : ℂ) * I) / 2 = ((3 / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have hre : ((3 + (t : ℂ) * I) / 2).re = 3 / 2 := by rw [e]; simp
  have him : ((3 + (t : ℂ) * I) / 2).im = t / 2 := by rw [e]; simp
  obtain ⟨h1, h2⟩ := re_digamma_half_bounds (σ := 3 / 2) (by norm_num) ht hre him
  have e3 : 2 * (3 / 2 : ℝ) ^ 2 / t ^ 2 = 2 * (9 / (4 * t ^ 2)) := by
    field_simp
    ring
  have e4 : 4 / t = 2 * (2 / t) := by ring
  rw [e3] at h2
  rw [e4] at h1 h2
  rw [main_eq ht]
  unfold gammaTerm
  constructor <;> linarith

/-- Two-sided explicit bounds for `gammaTerm₀ t` (all `t > 0`). -/
theorem gammaTerm₀_sub_main_bounds {t : ℝ} (ht : 0 < t) :
    -(2 / t) ≤ gammaTerm₀ t - (Real.log (t / Real.pi) / 2 - Real.log 2 / 2) ∧
      gammaTerm₀ t - (Real.log (t / Real.pi) / 2 - Real.log 2 / 2) ≤ 2 / t + 1 / t ^ 2 := by
  have e : 1 + (t : ℂ) * I / 2 = ((1 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have hre : (1 + (t : ℂ) * I / 2).re = 1 := by rw [e]; simp
  have him : (1 + (t : ℂ) * I / 2).im = t / 2 := by rw [e]; simp
  obtain ⟨h1, h2⟩ := re_digamma_half_bounds (σ := 1) le_rfl ht hre him
  have e3 : 2 * (1 : ℝ) ^ 2 / t ^ 2 = 2 * (1 / t ^ 2) := by
    field_simp
  have e4 : 4 / t = 2 * (2 / t) := by ring
  rw [e3] at h2
  rw [e4] at h1 h2
  rw [main_eq ht]
  unfold gammaTerm₀
  constructor <;> linarith

/-- `gammaTerm t, gammaTerm₀ t = ½ log(t/π) − ½ log 2 + O*(3/t)` for `t ≥ 3`. -/
theorem gammaTerm_approx {t : ℝ} (ht : 3 ≤ t) :
    |gammaTerm t - (Real.log (t / Real.pi) / 2 - Real.log 2 / 2)| ≤ 3 / t ∧
      |gammaTerm₀ t - (Real.log (t / Real.pi) / 2 - Real.log 2 / 2)| ≤ 3 / t := by
  have ht0 : 0 < t := by linarith
  have hq1 : 9 / (4 * t ^ 2) ≤ 1 / t := by
    rw [div_le_div_iff₀ (by positivity) ht0]
    nlinarith
  have hq2 : 1 / t ^ 2 ≤ 1 / t := by
    rw [div_le_div_iff₀ (by positivity) ht0]
    nlinarith
  have e : 3 / t = 2 / t + 1 / t := by ring
  obtain ⟨a1, a2⟩ := gammaTerm_sub_main_bounds ht0
  obtain ⟨b1, b2⟩ := gammaTerm₀_sub_main_bounds ht0
  have hp : 0 ≤ 1 / t := by positivity
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Sharp form, all `t ≥ 300`. -/
theorem gammaTerm_sharp_of_ge {t : ℝ} (ht : 300 ≤ t) :
    |gammaTerm t - (Real.log (t / Real.pi) / 2 - Real.log 2 / 2)| ≤ 1 / 100 ∧
      |gammaTerm₀ t - (Real.log (t / Real.pi) / 2 - Real.log 2 / 2)| ≤ 1 / 100 := by
  obtain ⟨h1, h2⟩ := gammaTerm_approx (t := t) (by linarith)
  have h3 : 3 / t ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact ⟨h1.trans h3, h2.trans h3⟩

/-- Sharp form at the heights of the main theorem. -/
theorem gammaTerm_sharp {t : ℝ} (ht : 10 ^ 10 ≤ t) :
    |gammaTerm t - (Real.log (t / Real.pi) / 2 - Real.log 2 / 2)| ≤ 1 / 100 ∧
      |gammaTerm₀ t - (Real.log (t / Real.pi) / 2 - Real.log 2 / 2)| ≤ 1 / 100 :=
  gammaTerm_sharp_of_ge (le_trans (by norm_num) ht)

/-- `GammaBounds t` for all `t ≥ 100`. -/
theorem gammaBounds_of_ge {t : ℝ} (ht : 100 ≤ t) : GammaBounds t := by
  obtain ⟨h1, h2⟩ := gammaTerm_approx (t := t) (by linarith)
  have h3 : 3 / t ≤ 3 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  rw [abs_le] at h1 h2
  refine ⟨?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The archimedean bounds** at the heights of the main theorem. -/
theorem gammaBounds {t : ℝ} (ht : 10 ^ 10 ≤ t) : GammaBounds t :=
  gammaBounds_of_ge (le_trans (by norm_num) ht)

end LittlewoodZetaOne.Parts.GammaB

#print axioms LittlewoodZetaOne.Parts.GammaB.gammaBounds
#print axioms LittlewoodZetaOne.Parts.GammaB.gammaBounds_of_ge
#print axioms LittlewoodZetaOne.Parts.GammaB.gammaTerm_sharp
#print axioms LittlewoodZetaOne.Parts.GammaB.gammaTerm_sharp_of_ge
#print axioms LittlewoodZetaOne.Parts.GammaB.gammaTerm_approx
#print axioms LittlewoodZetaOne.Parts.GammaB.norm_digamma_sub_log_le_two_div
