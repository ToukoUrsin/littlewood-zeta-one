/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are copied or adapted from mizar/PseudoPrimeLean
(https://github.com/mizar/PseudoPrimeLean, commit c6794791eec24f296a3cead936ecf190d997565a),
Copyright (c) 2026 Mizar, Apache License 2.0; source files:
  PseudoPrime/LLS/PaperStatements/LValueNumerics.lean
(vendored in this repository). Changes made by Touko Ursin on 2026-11-30:
the lemmas, stated upstream for a natural modulus `q`, are restated for a real `q` (the height
`t`), and `‖χ.LFunction 1‖` is replaced by `‖riemannZeta (1 + t * I)‖`. The proofs are copied with
these substitutions; the private polynomial certificates are copied verbatim. Docstrings below
that speak of "L-values" and of "Theorem 1.5" are inherited from the source: here the value is
`ζ(1+it)` and the factors are those of LLS Theorem 1.5 with `q` replaced by `t`.
-/
import LittlewoodZetaOne.Defs
import PseudoPrime.LLS.PaperStatements.LValueNumerics
import PseudoPrime.AnalyticNumberTheory.RiemannXi.ZeroMassBounds

/-!
# Numerics for the explicit Littlewood bounds on the 1-line (LLS §5, end), with a real parameter
-/

namespace LittlewoodZetaOne.Parts.Numerics

/-- `upperFactor t + 14 log log t / log t`: the reciprocal factor of LLS Theorem 1.5 with `q ↦ t`
(real analogue of `PseudoPrime.LLS.PaperStatements.lValueReciprocalFactor`). -/
noncomputable def recFactor (q : ℝ) : ℝ :=
  upperFactor q + 14 * Real.log (Real.log q) / Real.log q

/-- For q >= 10^10, the logarithmic cutoff (log q)^2/4 is at least 128,
its square root is log q/2, and its logarithm is 2(log log q-log 2).
Use certified log 2 and log 5 bounds to obtain log q >= 23. These identities
justify substituting the paper's cutoff into the parity-free estimates. -/
theorem lValue_log_cutoff_bounds (q : ℝ) (hq : 10 ^ 10 ≤ q) :
    23 ≤ Real.log (q : ℝ) ∧
      128 ≤ (Real.log (q : ℝ)) ^ 2 / 4 ∧
      Real.sqrt ((Real.log (q : ℝ)) ^ 2 / 4) = Real.log (q : ℝ) / 2 ∧
      Real.log ((Real.log (q : ℝ)) ^ 2 / 4) = 2 * (Real.log (Real.log (q : ℝ)) - Real.log 2) := by
  have hqR : (10 : ℝ) ^ 10 ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q : ℝ) := lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 10 ^ 10) hqR
  have h := Real.log_le_log (by norm_num only : (0 : ℝ) < 10 ^ 10) hqR
  rw [Real.log_pow, Real.log_ten_eq] at h
  norm_num only [Nat.cast_ofNat] at h
  have hl : (23 : ℝ) ≤ Real.log (q : ℝ) := by
    linarith only [h, Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hl0 : 0 < Real.log (q : ℝ) := by linarith only [hl]
  have hs : Real.sqrt ((Real.log (q : ℝ)) ^ 2 / 4) = Real.log (q : ℝ) / 2 := by
    rw [show (Real.log (q : ℝ)) ^ 2 / 4 = (Real.log (q : ℝ) / 2) ^ 2 by ring,
      Real.sqrt_sq (div_nonneg hl0.le (by norm_num only))]
  have he :
    Real.log ((Real.log (q : ℝ)) ^ 2 / 4) = 2 * (Real.log (Real.log (q : ℝ)) - Real.log 2) := by
    rw [Real.log_div (pow_ne_zero 2 (ne_of_gt hl0)) (by norm_num only : (4 : ℝ) ≠ 0), Real.log_pow,
      Real.log_four_eq]
    norm_num only [Nat.cast_ofNat]
    ring
  exact ⟨hl, by nlinarith only [hl], hs, he⟩

/-- Certify log(23/2) ≥ 61/25 by a sixth-order exponential estimate at 11/25
and the certified value of exp(1). This avoids an unproved decimal logarithm
when establishing the cutoff required by the exponential L-value estimate. -/
private theorem logarithmic_cutoff_threshold : (61 / 25 : ℝ) ≤ Real.log (23 / 2) := by
  have he :=
    Real.exp_bound' (by norm_num only : (0 : ℝ) ≤ 11 / 25) (by norm_num only : (11 / 25 : ℝ) ≤ 1)
      (by norm_num only : 0 < (6 : ℕ))
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
    pow_zero, pow_one, div_one, zero_add] at he
  have h1 : Real.exp 1 ≤ (2719 / 1000 : ℝ) := by linarith only [Real.exp_one_lt_d9]
  have h2 := mul_le_mul h1 h1 (Real.exp_pos 1).le (by norm_num only : (0 : ℝ) ≤ 2719 / 1000)
  have h3 :=
    mul_le_mul h2 he (Real.exp_pos (11 / 25)).le
      (by norm_num only : (0 : ℝ) ≤ (2719 / 1000) * (2719 / 1000))
  apply (Real.le_log_iff_exp_le (by norm_num only : (0 : ℝ) < 23 / 2)).mpr
  rw [show (61 / 25 : ℝ) = (1 + 1) + 11 / 25 by norm_num only, Real.exp_add, Real.exp_add]
  norm_num only at h3
  linarith only [h3]

/-- For q ≥ 10^10, the logarithm of the paper's cutoff is at least 122/25.
Combine log q ≥ 23 with the certified logarithm threshold and log of a square.
This verifies the domain of the exponential L-value conversion. -/
theorem lValue_log_cutoff_log_lower (q : ℝ) (hq : 10 ^ 10 ≤ q) :
    (122 / 25 : ℝ) ≤ Real.log ((Real.log (q : ℝ)) ^ 2 / 4) := by
  have hb := lValue_log_cutoff_bounds q hq
  have hy : (23 / 2 : ℝ) ≤ Real.log (q : ℝ) / 2 := by linarith only [hb.1]
  have hm := Real.log_le_log (by norm_num only : (0 : ℝ) < 23 / 2) hy
  have ht := logarithmic_cutoff_threshold
  have hl : 0 < Real.log (q : ℝ) := by linarith only [hb.1]
  have he : Real.log ((Real.log (q : ℝ)) ^ 2 / 4) = 2 * Real.log (Real.log (q : ℝ) / 2) := by
    rw [show (Real.log (q : ℝ)) ^ 2 / 4 = (Real.log (q : ℝ) / 2) ^ 2 by ring, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
  rw [he]
  linarith only [hm, ht]

/-- For q ≥ 10^10 and l=log((log q)²/4), the exponential coefficient
l+1+3.1/l is at most twice the upper factor of Theorem 1.5. Use the cutoff
threshold and the certified bound log 2 ≤ 0.7 to compare the reciprocals.
This connects the numerical exponential estimate to the original statement. -/
theorem lValue_upper_factor_of_log_cutoff (q : ℝ) (hq : 10 ^ 10 ≤ q) :
    let l := Real.log ((Real.log (q : ℝ)) ^ 2 / 4)
    l + 1 + 31 / (10 * l) ≤ 2 * upperFactor q := by
  let l := Real.log ((Real.log (q : ℝ)) ^ 2 / 4)
  have hl := lValue_log_cutoff_log_lower q hq
  change 122 / 25 ≤ l at hl
  have hl0 : 0 < l := by linarith only [hl]
  have hk0 : 0 < Real.log 2 := Real.log_pos (by norm_num only)
  have hk : Real.log 2 ≤ 7 / 10 := by linarith only [Real.log_two_lt_d9]
  have hd : 0 < l + 2 * Real.log 2 := by linarith only [hl0, hk0]
  have hc : 31 / (10 * l) ≤ 4 / (l + 2 * Real.log 2) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 10 * l) hd).mpr
    nlinarith only [hl, hk]
  have he := (lValue_log_cutoff_bounds q hq).2.2.2
  change l = 2 * (Real.log (Real.log (q : ℝ)) - Real.log 2) at he
  change l + 1 + 31 / (10 * l) ≤ 2 * upperFactor q
  dsimp only [upperFactor]
  have ht : Real.log (Real.log (q : ℝ)) = (l + 2 * Real.log 2) / 2 := by linarith only [he]
  rw [ht]
  field_simp [ne_of_gt hl0, ne_of_gt hd] at hc ⊢
  nlinarith only [hc]

/-- For q ≥ 10^10 and a positive value v, the simplified logarithmic upper
bound implies v ≤ 2 exp(γ) times the original L-value upper factor.
Exponentiate the premise, use the certified 3.1 remainder, and compare the
cutoff expression with the paper's factor. This conversion applies to any positive
real v; the logarithmic estimate for ζ(1+iq) supplies its premise. -/
theorem lValue_upper_bound_of_log_bound (q : ℝ) (hq : 10 ^ 10 ≤ q) (v : ℝ) (hv : 0 < v)
    (hb :
      Real.log v ≤
        Real.log (Real.log ((Real.log (q : ℝ)) ^ 2 / 4)) + Real.eulerMascheroniConstant +
          1 / Real.log ((Real.log (q : ℝ)) ^ 2 / 4) +
          2 / (Real.log ((Real.log (q : ℝ)) ^ 2 / 4)) ^ 2) :
    v ≤ 2 * Real.exp Real.eulerMascheroniConstant * upperFactor q := by
  let l := Real.log ((Real.log (q : ℝ)) ^ 2 / 4)
  have hl := lValue_log_cutoff_log_lower q hq
  change 122 / 25 ≤ l at hl
  have hl0 : 0 < l := by linarith only [hl]
  have he := PseudoPrime.LLS.PaperStatements.exponential_lValue_log_correction l hl
  have hf := lValue_upper_factor_of_log_cutoff q hq
  change l + 1 + 31 / (10 * l) ≤ 2 * upperFactor q at hf
  have hm :=
    mul_le_mul_of_nonneg_left he (mul_nonneg hl0.le (Real.exp_pos Real.eulerMascheroniConstant).le)
  have hh := Real.exp_le_exp.mpr hb
  change
    Real.exp (Real.log v) ≤
      Real.exp (Real.log l + Real.eulerMascheroniConstant + 1 / l + 2 / l ^ 2) at hh
  rw [Real.exp_log hv] at hh
  rw [show
      Real.log l + Real.eulerMascheroniConstant + 1 / l + 2 / l ^ 2 =
        (Real.log l + Real.eulerMascheroniConstant) + (1 / l + 2 / l ^ 2)
      by ring,
    Real.exp_add, Real.exp_add, Real.exp_log hl0] at hh
  have hi := mul_le_mul_of_nonneg_left hf (Real.exp_pos Real.eulerMascheroniConstant).le
  have hr :
    l * Real.exp Real.eulerMascheroniConstant * (1 + 1 / l + 31 / (10 * l ^ 2)) =
      Real.exp Real.eulerMascheroniConstant * (l + 1 + 31 / (10 * l)) := by
    field_simp [ne_of_gt hl0]
  rw [hr] at hm
  nlinarith only [hh, hm, hi]

/-- For y ≥ 10 and l ≥ 2, the polynomial controlling the cleared upper-envelope
numerator is nonnegative. Bound y² by y⁵ and separate the remaining positive
terms; this is the rational certificate used in the logarithmic upper bound. -/
private theorem upper_envelope_polynomial_nonneg (y l : ℝ) (hy : 10 ≤ y) (hl : 2 ≤ l) :
    0 ≤
      48 * l ^ 2 * y ^ 7 + 24 * l ^ 2 * y ^ 6 + l * y ^ 6 * (37 * y - 16) + 37 * y ^ 7 +
          96 * y ^ 6 +
          69 * y ^ 5 -
        8 * (y + 1) ^ 2 := by
  have hy0 : 0 ≤ y := by linarith only [hy]
  have hl0 : 0 ≤ l := by linarith only [hl]
  have hpow : y ^ 2 ≤ y ^ 5 :=
    pow_le_pow_right₀ (by linarith only [hy] : 1 ≤ y) (by norm_num only : (2 : ℕ) ≤ 5)
  have ht : 0 ≤ 69 * y ^ 5 - 8 * (y + 1) ^ 2 := by nlinarith only [hpow, hy]
  have hm : 0 ≤ 37 * y - 16 := by linarith only [hy]
  have hs :
    0 ≤
      48 * l ^ 2 * y ^ 7 + 24 * l ^ 2 * y ^ 6 + l * y ^ 6 * (37 * y - 16) + 37 * y ^ 7 +
        96 * y ^ 6 := by
    positivity
  linarith only [hs, ht]

/-- For real y ≥ 10, l ≥ 2, g ≤ 2/3, b ≥ 1, k ≤ 1 and m ≤ 1/16,
the normalized upper envelope is at most 1/l+2/l². Clear the positive
denominator and bound each coefficient by its rational extremum; the remaining
polynomial is nonnegative. Substituting γ, log π, log 2 and the Riemann zero mass
for g,b,k,m simplifies the GRH logarithmic L-value estimate. -/
private theorem logarithmic_upper_envelope_bound (y l g b k m : ℝ) (hy : 10 ≤ y) (hl : 2 ≤ l)
    (hg : g ≤ 2 / 3) (hb : 1 ≤ b) (hk : k ≤ 1) (hm : m ≤ 1 / 16) :
    -1 + g / l + 2 * m / (y * l ^ 2) + 1 / (3 * y ^ 6 * l ^ 2) + (y - b / 2) / l -
        (1 / l - 2 / (y * l ^ 2)) *
          (((1 - 1 / y ^ 2) * (y - b / 2) - (l - 1 - g + (k + b) / y ^ 2 + 2 * m / y)) /
            (1 + 1 / y) ^ 2) ≤
      1 / l + 2 / l ^ 2 := by
  have hy0 : 0 < y := by linarith only [hy]
  have hl0 : 0 < l := by linarith only [hl]
  have hyp : 0 < y + 1 := by linarith only [hy]
  have hly : 2 ≤ l * y := by nlinarith only [hy, hl]
  let A := l * y ^ 2 + y ^ 2 + 1
  let G := 2 * l * y + l + 2 * y
  let K := l * y - 2
  have hA : 0 ≤ A := by
    dsimp only [A]; positivity
  have hG : 0 ≤ G := by
    dsimp only [G]; positivity
  have hK : 0 ≤ K := by
    dsimp only [K]; linarith only [hly]
  have hB :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [hb] : 1 - b ≤ 0)
      (mul_nonneg (by positivity : 0 ≤ 3 * y ^ 5) hA)
  have hGamma :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [hg] : g - 2 / 3 ≤ 0)
      (mul_nonneg (by positivity : 0 ≤ 3 * y ^ 6) hG)
  have hLog :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [hk] : k - 1 ≤ 0)
      (mul_nonneg (by positivity : 0 ≤ 3 * y ^ 5) hK)
  have hMass :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [hm] : m - 1 / 16 ≤ 0)
      (mul_nonneg (by positivity : 0 ≤ 6 * y ^ 5) hA)
  have hP := upper_envelope_polynomial_nonneg y l hy hl
  let N :=
    -3 * b * y ^ 5 * A + 3 * g * y ^ 6 * G + 3 * k * y ^ 5 * K + 6 * m * y ^ 5 * A -
        6 * l ^ 2 * y ^ 7 -
        3 * l ^ 2 * y ^ 6 -
        6 * l * y ^ 7 -
        3 * l * y ^ 6 -
        6 * y ^ 7 -
        12 * y ^ 6 +
      y ^ 2 +
      2 * y +
      1
  have hN : N ≤ 0 := by
    dsimp only [N, A, G, K] at hB hGamma hLog hMass ⊢
    nlinarith only [hB, hGamma, hLog, hMass, hP]
  have hId :
    (-1 + g / l + 2 * m / (y * l ^ 2) + 1 / (3 * y ^ 6 * l ^ 2) + (y - b / 2) / l -
          (1 / l - 2 / (y * l ^ 2)) *
            (((1 - 1 / y ^ 2) * (y - b / 2) - (l - 1 - g + (k + b) / y ^ 2 + 2 * m / y)) /
              (1 + 1 / y) ^ 2) -
          (1 / l + 2 / l ^ 2)) *
        (3 * y ^ 6 * l ^ 2 * (y + 1) ^ 2) =
      N := by
    dsimp only [N, A, G, K]
    field_simp [ne_of_gt hy0, ne_of_gt hl0, ne_of_gt hyp]
    ring
  have hD : 0 < 3 * y ^ 6 * l ^ 2 * (y + 1) ^ 2 := by positivity
  nlinarith only [hN, hId, hD]

/-- For real q ≥ 10^10 and under the hypothesis `ZetaLogShape` at the cutoff, log ‖ζ(1+iq)‖
is at most log log x+γ+1/log x+2/(log x)² at x=(log q)²/4.
Substitute the cutoff into the parity-free envelope and apply the rational
certificate using the certified zero-mass and elementary constant bounds.
This supplies the analytic premise for the upper half of Theorem 1.5. -/
theorem logLValue_upper_bound_at_log_cutoff (q : ℝ) (hq : 10 ^ 10 ≤ q)
    (h : ZetaLogShape q ((Real.log q) ^ 2 / 4)) :
    let x := (Real.log (q : ℝ)) ^ 2 / 4
    Real.log ‖riemannZeta (1 + (q : ℂ) * Complex.I)‖ ≤
      Real.log (Real.log x) + Real.eulerMascheroniConstant + 1 / Real.log x +
        2 / (Real.log x) ^ 2 := by
  let y := Real.log (q : ℝ) / 2
  let x := (Real.log (q : ℝ)) ^ 2 / 4
  let l := Real.log x
  have hb := lValue_log_cutoff_bounds q hq
  have hy : 10 ≤ y := by
    dsimp only [y]; linarith only [hb.1]
  have hy0 : 0 < y := by linarith only [hy]
  have hx : x = y ^ 2 := by
    dsimp only [x, y]; ring
  have hs : Real.sqrt x = y := hb.2.2.1
  have hl : 2 ≤ l := by
    have ht := lValue_log_cutoff_log_lower q hq
    change 122 / 25 ≤ l at ht
    linarith only [ht]
  have hl0 : 0 < l := by linarith only [hl]
  have hpi : 1 ≤ Real.log Real.pi := by
    have hm := Real.log_le_log (by norm_num only : (0 : ℝ) < 3) Real.pi_gt_three.le
    linarith only [hm, Real.log_three_gt_d9]
  have hk : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hq0 : 0 < (q : ℝ) := by
    have hqR : (10 : ℝ) ^ 10 ≤ q := by exact_mod_cast hq
    linarith only [hqR]
  have hlog : Real.log ((q : ℝ) / Real.pi) = 2 * y - Real.log Real.pi := by
    rw [Real.log_div (ne_of_gt hq0) (ne_of_gt Real.pi_pos)]
    dsimp only [y]
    ring
  have hlog2 : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num only : (2 : ℝ) ≠ 0) (ne_of_gt Real.pi_pos)
  have hr :=
    logarithmic_upper_envelope_bound y l Real.eulerMascheroniConstant (Real.log Real.pi)
      (Real.log 2) PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannZeroMass hy hl
      Real.eulerMascheroniConstant_lt_two_thirds.le hpi hk
      PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannZeroMass_le_one_sixteenth
  have hh := And.left h
  change Real.log ‖riemannZeta (1 + (q : ℂ) * Complex.I)‖ ≤ Real.log l + Real.eulerMascheroniConstant + 1 / l + 2 / l ^ 2
  change
    Real.log ‖riemannZeta (1 + (q : ℂ) * Complex.I)‖ ≤
      Real.log l + Real.eulerMascheroniConstant - 1 + Real.eulerMascheroniConstant / l +
          2 * PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannZeroMass / (Real.sqrt x * l ^ 2) +
          1 / (3 * x ^ 3 * l ^ 2) +
          Real.log ((q : ℝ) / Real.pi) / (2 * l) -
        (1 / l - 2 / (Real.sqrt x * l ^ 2)) *
          ((1 / 2 * (1 - 1 / x) * Real.log ((q : ℝ) / Real.pi) -
              (l - (1 + Real.eulerMascheroniConstant) + Real.log (2 * Real.pi) / x +
                2 * PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannZeroMass / Real.sqrt x)) /
            (1 + 1 / Real.sqrt x) ^ 2) at hh
  rw [hs, hx, hlog, hlog2] at hh
  simp only [← pow_mul, div_eq_mul_inv, mul_inv_rev] at hh hr ⊢
  nlinarith only [hh, hr]

/-- For y ≥ 23/2 and l ≥ 122/25, the cleared lower-envelope polynomial is
nonnegative. Translate both variables to their nonnegative distances from the
cutoff thresholds; all coefficients in the resulting polynomial are positive.
This supplies the rational certificate for the logarithmic lower L-value bound. -/
private theorem lower_envelope_polynomial_nonneg (y l : ℝ) (hy : 23 / 2 ≤ y) (hl : 122 / 25 ≤ l) :
    0 ≤
      (12 * l ^ 2 * y ^ 7 - 96 * l ^ 2 * y ^ 6 + 60 * l ^ 2 * y ^ 5 - 3 * l * y ^ 7 -
                  60 * l * y ^ 6 -
                  3 * y ^ 7 +
                96 * y ^ 6 -
              123 * y ^ 5 -
              8 * y ^ 2 +
            16 * y -
          8) /
        4 := by
  let v := y - 23 / 2
  let t := l - 122 / 25
  have hv : 0 ≤ v := by
    dsimp only [v]; linarith only [hy]
  have ht : 0 ≤ t := by
    dsimp only [t]; linarith only [hl]
  rw [show y = v + 23 / 2 by
      dsimp only [v]; ring,
    show l = t + 122 / 25 by
      dsimp only [t]; ring]
  ring_nf
  positivity

/-- For y ≥ 23/2, l ≥ 122/25, g ≥ 1/2, b ≥ 1, k ≤ 1 and m ≤ 1/16,
the normalized lower envelope is nonnegative. Clear its
positive denominator and reduce the constant coefficients to the polynomial
certificate. Substituting γ, log π, log 2 and the Riemann zero mass for g,b,k,m
controls the reciprocal L-value inequality of Theorem 1.5. -/
private theorem logarithmic_lower_envelope_bound (y l g b k m : ℝ) (hy : 23 / 2 ≤ y)
    (hl : 122 / 25 ≤ l) (hg : 1 / 2 ≤ g) (hb : 1 ≤ b) (hk : k ≤ 1) (hm : m ≤ 1 / 16) :
    0 ≤
      1 - g / l - 2 * m / (y * l ^ 2) - 1 / (3 * y ^ 6 * l ^ 2) + 5 / (2 * y) + (y - b / 2) / l -
          ((1 / l + 2 / (y * l ^ 2)) / (1 - 1 / y) ^ 2) *
            ((1 - 1 / y ^ 2) * (y - b / 2) + (l - 1 - g + (k + b) / y ^ 2 + 2 * m / y)) +
        1 / l +
        2 / l ^ 2 := by
  have hy0 : 0 < y := by linarith only [hy]
  have hl0 : 0 < l := by linarith only [hl]
  have hym : 0 < y - 1 := by linarith only [hy]
  let A := l * y ^ 2 + y ^ 2 + 1
  let B := l * y ^ 2 - 2 * l * y + y ^ 2 - 3
  let G := 2 * l * y - l + 2 * y
  let K := l * y + 2
  have hA : 0 ≤ A := by
    dsimp only [A]; positivity
  have hB : 0 ≤ B := by
    have hyy : 2 * y ≤ y ^ 2 := by nlinarith only [hy]
    have hprod := mul_nonneg hl0.le (sub_nonneg.mpr hyy)
    dsimp only [B]
    nlinarith only [hprod, hy]
  have hG : 0 ≤ G := by
    have hprod := mul_nonneg hl0.le (by linarith only [hy] : 0 ≤ 2 * y - 1)
    dsimp only [G]
    nlinarith only [hprod, hy]
  have hK : 0 ≤ K := by
    dsimp only [K]; positivity
  have hBeta :=
    mul_nonneg (by linarith only [hb] : 0 ≤ b - 1) (mul_nonneg (by positivity : 0 ≤ 6 * y ^ 5) hB)
  have hGamma :=
    mul_nonneg (by linarith only [hg] : 0 ≤ g - 1 / 2)
      (mul_nonneg (by positivity : 0 ≤ 6 * y ^ 6) hG)
  have hLog :=
    mul_nonneg (by linarith only [hk] : 0 ≤ 1 - k) (mul_nonneg (by positivity : 0 ≤ 6 * y ^ 5) hK)
  have hMass :=
    mul_nonneg (by linarith only [hm] : 0 ≤ 1 / 16 - m)
      (mul_nonneg (by positivity : 0 ≤ 12 * y ^ 5) hA)
  have hP := lower_envelope_polynomial_nonneg y l hy hl
  let N :=
    6 * b * y ^ 5 * B + 6 * g * y ^ 6 * G - 6 * k * y ^ 5 * K - 12 * m * y ^ 5 * A +
                        3 * l ^ 2 * y ^ 7 -
                      24 * l ^ 2 * y ^ 6 +
                    15 * l ^ 2 * y ^ 5 -
                  12 * l * y ^ 7 +
                6 * l * y ^ 6 -
              12 * y ^ 7 +
            24 * y ^ 6 -
          2 * y ^ 2 +
        4 * y -
      2
  have hN : 0 ≤ N := by
    dsimp only [N, A, B, G, K] at hBeta hGamma hLog hMass ⊢
    nlinarith only [hBeta, hGamma, hLog, hMass, hP]
  have hId :
    (1 - g / l - 2 * m / (y * l ^ 2) - 1 / (3 * y ^ 6 * l ^ 2) + 5 / (2 * y) + (y - b / 2) / l -
            ((1 / l + 2 / (y * l ^ 2)) / (1 - 1 / y) ^ 2) *
              ((1 - 1 / y ^ 2) * (y - b / 2) + (l - 1 - g + (k + b) / y ^ 2 + 2 * m / y)) +
          1 / l +
          2 / l ^ 2) *
        (6 * y ^ 6 * l ^ 2 * (y - 1) ^ 2) =
      N := by
    dsimp only [N, A, B, G, K]
    field_simp [ne_of_gt hy0, ne_of_gt hl0, ne_of_gt hym]
    ring
  have hD : 0 < 6 * y ^ 6 * l ^ 2 * (y - 1) ^ 2 := by positivity
  nlinarith only [hN, hId, hD]

/-- For real q ≥ 10^10 and under the hypothesis `ZetaLogShape` at the cutoff, log ‖ζ(1+iq)‖
is bounded below by -log log x-γ+log(π²/6)-1/log x-2/(log x)²-4/√x
at x=(log q)²/4. Apply the rational lower certificate to the parity-free
estimate. This is the analytic input for the reciprocal bound of Theorem 1.5. -/
theorem logLValue_lower_bound_at_log_cutoff (q : ℝ) (hq : 10 ^ 10 ≤ q)
    (h : ZetaLogShape q ((Real.log q) ^ 2 / 4)) :
    let x := (Real.log (q : ℝ)) ^ 2 / 4
    (-Real.log (Real.log x) - Real.eulerMascheroniConstant + Real.log (Real.pi ^ 2 / 6) -
        1 / Real.log x -
        2 / (Real.log x) ^ 2 -
        4 / Real.sqrt x) ≤
      Real.log ‖riemannZeta (1 + (q : ℂ) * Complex.I)‖ := by
  let y := Real.log (q : ℝ) / 2
  let x := (Real.log (q : ℝ)) ^ 2 / 4
  let l := Real.log x
  have hb := lValue_log_cutoff_bounds q hq
  have hy : 23 / 2 ≤ y := by
    dsimp only [y]; linarith only [hb.1]
  have hy0 : 0 < y := by linarith only [hy]
  have hx : x = y ^ 2 := by
    dsimp only [x, y]; ring
  have hs : Real.sqrt x = y := hb.2.2.1
  have hl : 122 / 25 ≤ l := lValue_log_cutoff_log_lower q hq
  have hl0 : 0 < l := by linarith only [hl]
  have hpi : 1 ≤ Real.log Real.pi := by
    have hm := Real.log_le_log (by norm_num only : (0 : ℝ) < 3) Real.pi_gt_three.le
    linarith only [hm, Real.log_three_gt_d9]
  have hk : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have hq0 : 0 < (q : ℝ) := by
    have hqR : (10 : ℝ) ^ 10 ≤ q := by exact_mod_cast hq
    linarith only [hqR]
  have hlog : Real.log ((q : ℝ) / Real.pi) = 2 * y - Real.log Real.pi := by
    rw [Real.log_div (ne_of_gt hq0) (ne_of_gt Real.pi_pos)]
    dsimp only [y]
    ring
  have hlog2 : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num only : (2 : ℝ) ≠ 0) (ne_of_gt Real.pi_pos)
  have hr :=
    logarithmic_lower_envelope_bound y l Real.eulerMascheroniConstant (Real.log Real.pi)
      (Real.log 2) PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannZeroMass hy hl
      Real.one_half_lt_eulerMascheroniConstant.le hpi hk
      PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannZeroMass_le_one_sixteenth
  have hh := And.right h
  change
    -Real.log l - Real.eulerMascheroniConstant + Real.log (Real.pi ^ 2 / 6) - 1 / l - 2 / l ^ 2 -
        4 / Real.sqrt x ≤
      Real.log ‖riemannZeta (1 + (q : ℂ) * Complex.I)‖
  change
    -(Real.log l + Real.eulerMascheroniConstant - 1 + Real.eulerMascheroniConstant / l +
                  2 * PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannZeroMass / (Real.sqrt x * l ^ 2) +
                  1 / (3 * x ^ 3 * l ^ 2)) +
              Real.log (Real.pi ^ 2 / 6) -
            3 / (2 * Real.sqrt x) +
          Real.log ((q : ℝ) / Real.pi) / (2 * l) -
        ((1 / l + 2 / (Real.sqrt x * l ^ 2)) / (1 - 1 / Real.sqrt x) ^ 2) *
          (1 / 2 * (1 - 1 / x) * Real.log ((q : ℝ) / Real.pi) +
            (l - (1 + Real.eulerMascheroniConstant) + Real.log (2 * Real.pi) / x +
              2 * PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannZeroMass / Real.sqrt x)) ≤
      Real.log ‖riemannZeta (1 + (q : ℂ) * Complex.I)‖ at hh
  rw [hs, hx, hlog, hlog2] at hh
  rw [hs]
  simp only [← pow_mul, div_eq_mul_inv, mul_inv_rev] at hh hr ⊢
  nlinarith only [hh, hr]

/-- For l ≥ 122/25, five times l+1+3.1/l is at most 7(l+2 log 2).
Use the certified lower bound for log 2 and clear the positive denominator.
This absorbs the cutoff error into the coefficient fourteen of Theorem 1.5. -/
private theorem reciprocal_cutoff_coefficient (l : ℝ) (hl : 122 / 25 ≤ l) :
    5 * (l + 1 + 31 / (10 * l)) ≤ 7 * (l + 2 * Real.log 2) := by
  have hl0 : 0 < l := by linarith only [hl]
  have hk : 1 / 2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hprod := mul_nonneg (by linarith only [hk] : 0 ≤ Real.log 2 - 1 / 2) hl0.le
  field_simp [ne_of_gt hl0]
  nlinarith only [hl, hprod]

/-- For q ≥ 10^10, the product of the exponential upper coefficient and the
cutoff-error factor is at most twice the original reciprocal factor.
Combine the upper-factor comparison with the extra coefficient bound and the
cutoff identity. Used in the reciprocal L-value estimate. -/
theorem lValue_reciprocal_factor_of_log_cutoff (q : ℝ) (hq : 10 ^ 10 ≤ q) :
    let y := Real.log (q : ℝ) / 2
    let l := Real.log ((Real.log (q : ℝ)) ^ 2 / 4)
    (l + 1 + 31 / (10 * l)) * (1 + 5 / y) ≤ 2 * recFactor q := by
  let y := Real.log (q : ℝ) / 2
  let l := Real.log ((Real.log (q : ℝ)) ^ 2 / 4)
  have hb := lValue_log_cutoff_bounds q hq
  have hy : 23 / 2 ≤ y := by
    dsimp only [y]; linarith only [hb.1]
  have hy0 : 0 < y := by linarith only [hy]
  have hl := lValue_log_cutoff_log_lower q hq
  change 122 / 25 ≤ l at hl
  have hl0 : 0 < l := by linarith only [hl]
  have hf := lValue_upper_factor_of_log_cutoff q hq
  change l + 1 + 31 / (10 * l) ≤ 2 * upperFactor q at hf
  have hc := div_le_div_of_nonneg_right (reciprocal_cutoff_coefficient l hl) hy0.le
  have he := hb.2.2.2
  change l = 2 * (Real.log (Real.log (q : ℝ)) - Real.log 2) at he
  have ht : Real.log (Real.log (q : ℝ)) = (l + 2 * Real.log 2) / 2 := by linarith only [he]
  have hi :
    2 * recFactor q = 2 * upperFactor q + 7 * (l + 2 * Real.log 2) / y := by
    dsimp only [recFactor]
    rw [ht,
      show Real.log (q : ℝ) = 2 * y by
        dsimp only [y]; ring]
    field_simp [ne_of_gt hy0]
    ring
  change (l + 1 + 31 / (10 * l)) * (1 + 5 / y) ≤ 2 * recFactor q
  rw [hi]
  simp only [div_eq_mul_inv] at hc hf ⊢
  nlinarith only [hc, hf]

/-- For q ≥ 10^10 and v > 0, the simplified logarithmic lower bound implies
the reciprocal inequality of Theorem 1.5. Exponentiate the negative logarithm,
control both positive errors, and identify the original reciprocal factor.
The logarithmic estimate remains an explicit premise of this conversion. -/
theorem lValue_reciprocal_bound_of_log_bound (q : ℝ) (hq : 10 ^ 10 ≤ q) (v : ℝ) (hv : 0 < v)
    (hb :
      -Real.log (Real.log ((Real.log (q : ℝ)) ^ 2 / 4)) - Real.eulerMascheroniConstant +
            Real.log (Real.pi ^ 2 / 6) -
          1 / Real.log ((Real.log (q : ℝ)) ^ 2 / 4) -
          2 / (Real.log ((Real.log (q : ℝ)) ^ 2 / 4)) ^ 2 -
          4 / Real.sqrt ((Real.log (q : ℝ)) ^ 2 / 4) ≤
        Real.log v) :
    1 / v ≤
      12 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 * recFactor q := by
  let y := Real.log (q : ℝ) / 2
  let l := Real.log ((Real.log (q : ℝ)) ^ 2 / 4)
  have hcut := lValue_log_cutoff_bounds q hq
  have hy : 23 / 2 ≤ y := by
    dsimp only [y]; linarith only [hcut.1]
  have hy0 : 0 < y := by linarith only [hy]
  have hl := lValue_log_cutoff_log_lower q hq
  change 122 / 25 ≤ l at hl
  have hl0 : 0 < l := by linarith only [hl]
  rw [hcut.2.2.1] at hb
  have hn :
    -Real.log v ≤
      Real.log l + Real.eulerMascheroniConstant - Real.log (Real.pi ^ 2 / 6) + (1 / l + 2 / l ^ 2) +
        4 / y := by
    change
      -Real.log l - Real.eulerMascheroniConstant + Real.log (Real.pi ^ 2 / 6) - 1 / l - 2 / l ^ 2 -
          4 / y ≤
        Real.log v at hb
    linarith only [hb]
  have hh := Real.exp_le_exp.mpr hn
  rw [Real.exp_neg, Real.exp_log hv] at hh
  have hz : 0 < Real.pi ^ 2 / 6 := by positivity
  rw [Real.exp_add, Real.exp_add, Real.exp_sub, Real.exp_add, Real.exp_log hl0,
    Real.exp_log hz] at hh
  have he := PseudoPrime.LLS.PaperStatements.exponential_lValue_log_correction l hl
  have h4 := PseudoPrime.LLS.PaperStatements.exponential_reciprocal_cutoff_correction y hy
  have hpos : 0 ≤ 1 + 1 / l + 31 / (10 * l ^ 2) := by positivity
  have hp := mul_le_mul he h4 (Real.exp_pos (4 / y)).le hpos
  have hm :=
    mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ l * Real.exp Real.eulerMascheroniConstant / (Real.pi ^ 2 / 6))
  have hf := lValue_reciprocal_factor_of_log_cutoff q hq
  change (l + 1 + 31 / (10 * l)) * (1 + 5 / y) ≤ 2 * recFactor q at hf
  have ht :=
    mul_le_mul_of_nonneg_left hf
      (by positivity : 0 ≤ 6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2)
  have hi :
    (l * Real.exp Real.eulerMascheroniConstant / (Real.pi ^ 2 / 6)) *
        ((1 + 1 / l + 31 / (10 * l ^ 2)) * (1 + 5 / y)) =
      (6 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2) *
        ((l + 1 + 31 / (10 * l)) * (1 + 5 / y)) := by
    field_simp [ne_of_gt hl0, ne_of_gt hy0, ne_of_gt Real.pi_pos]
  rw [hi] at hm
  have ha := le_trans (by simpa only [mul_assoc] using hh) hm
  have hbFinal := le_trans ha ht
  convert hbFinal using 1 <;> field_simp [ne_of_gt Real.pi_pos]
  ring

/-- The cutoff `x = (log t)²/4` satisfies `100 ≤ x ≤ t` for `t ≥ 10^10`. -/
theorem cutoff_facts {t : ℝ} (ht : 10 ^ 10 ≤ t) :
    100 ≤ (Real.log t) ^ 2 / 4 ∧ (Real.log t) ^ 2 / 4 ≤ t := by
  have hb := lValue_log_cutoff_bounds t ht
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num only : (0 : ℝ) < 10 ^ 10) ht
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt ht0.le
  have h3 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  have hl0 : 0 ≤ Real.log t := by linarith only [hb.1]
  have h4 : Real.log t ≤ 2 * Real.sqrt t := by linarith only [h1, h2]
  have h5 : (Real.log t) ^ 2 ≤ (2 * Real.sqrt t) ^ 2 := pow_le_pow_left₀ hl0 h4 2
  refine ⟨le_trans (by norm_num only : (100 : ℝ) ≤ 128) hb.2.1, ?_⟩
  nlinarith only [h5, h3]

/-- The final numerics: the two-sided logarithmic shape at the cutoff `x = (log t)²/4` gives both
explicit Littlewood bounds on the 1-line for `t ≥ 10^10`. -/
theorem mainBounds_of_shape {t : ℝ} (ht : 10 ^ 10 ≤ t)
    (h : ZetaLogShape t ((Real.log t) ^ 2 / 4)) : MainBounds t := by
  have hre : (1 : ℝ) ≤ (1 + (t : ℂ) * Complex.I).re := by simp
  have hv : 0 < ‖riemannZeta (1 + (t : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re hre)
  exact
    And.intro
      (lValue_upper_bound_of_log_bound t ht _ hv (logLValue_upper_bound_at_log_cutoff t ht h))
      (lValue_reciprocal_bound_of_log_bound t ht _ hv (logLValue_lower_bound_at_log_cutoff t ht h))

end LittlewoodZetaOne.Parts.Numerics

#print axioms LittlewoodZetaOne.Parts.Numerics.cutoff_facts
#print axioms LittlewoodZetaOne.Parts.Numerics.mainBounds_of_shape
