/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LittlewoodZetaOne.Defs

/-!
# Sanity lemmas for the interface in `Defs.lean`

Nothing here is used by the proof. These lemmas pin down that the objects in `Defs.lean` are the
intended ones.
No RH is used except in `zeroMass_term_RH`/`zeroMassAt_eq_RH` (as a hypothesis).
-/

open Complex
open PseudoPrime.AnalyticNumberTheory.RiemannXi

namespace LittlewoodZetaOne.Parts.Audit

/-! ## The twist `n ↦ n^{-it}` -/

/-- `|n^{-it}| = 1` for `n ≥ 1`. -/
theorem norm_twist (t : ℝ) {n : ℕ} (hn : 1 ≤ n) : ‖twist t n‖ = 1 := by
  unfold twist
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp

/-- At `t = 0` the twist is trivial (for every `n`, even `n = 0`). -/
theorem twist_zero (n : ℕ) : twist 0 n = 1 := by
  simp [twist]

/-- `n^{-it} = exp(-i t log n)`: the sign convention of the twist. -/
theorem twist_eq_exp (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    twist t n = Complex.exp (((-(t * Real.log n) : ℝ) : ℂ) * I) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
  rw [twist, Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
  congr 1
  push_cast
  ring

/-- `Re n^{-it} = cos(t log n)`. -/
theorem twist_re (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (twist t n).re = Real.cos (t * Real.log n) := by
  rw [twist_eq_exp t hn, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

/-! ## The twisted sums reduce to the untwisted LLS sums at `t = 0` -/

theorem logSum_zero (x : ℝ) :
    logSum 0 x = ((PseudoPrime.LLS.PaperStatements.logLValueSum x : ℝ) : ℂ) := by
  simp only [logSum, twist_zero, one_mul, PseudoPrime.LLS.PaperStatements.logLValueSum]
  exact (Complex.ofReal_sum _ _).symm

theorem recSum_zero (x : ℝ) :
    recSum 0 x =
      ((PseudoPrime.AnalyticNumberTheory.Arithmetic.reciprocalWeightedMangoldtSum x : ℝ) : ℂ) := by
  simp only [recSum, twist_zero, one_mul,
    PseudoPrime.AnalyticNumberTheory.Arithmetic.reciprocalWeightedMangoldtSum,
    PseudoPrime.AnalyticNumberTheory.Arithmetic.reciprocalWeightedMangoldtTerm]
  exact (Complex.ofReal_sum _ _).symm

theorem logSum_zero_re (x : ℝ) :
    (logSum 0 x).re = PseudoPrime.LLS.PaperStatements.logLValueSum x := by
  rw [logSum_zero, Complex.ofReal_re]

theorem recSum_zero_re (x : ℝ) :
    (recSum 0 x).re =
      PseudoPrime.AnalyticNumberTheory.Arithmetic.reciprocalWeightedMangoldtSum x := by
  rw [recSum_zero, Complex.ofReal_re]

/-! ## `ζ(1+it)`, `ζ'/ζ` and `Γ'/Γ` are Mathlib's objects -/

theorem one_add_mul_I_ne_one {t : ℝ} (ht : t ≠ 0) : 1 + (t : ℂ) * I ≠ 1 := by
  intro h
  have h' := congrArg Complex.im h
  simp at h'
  exact ht h'

theorem one_add_mul_I_re (t : ℝ) : (1 + (t : ℂ) * I).re = 1 := by simp

theorem one_add_mul_I_im (t : ℝ) : (1 + (t : ℂ) * I).im = t := by simp

/-- `riemannZeta` is holomorphic at `1 + it`, `t ≠ 0`. -/
theorem differentiableAt_riemannZeta_one_add {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℂ riemannZeta (1 + (t : ℂ) * I) :=
  differentiableAt_riemannZeta (one_add_mul_I_ne_one ht)

/-- `ζ(1+it) ≠ 0` (unconditional; Mathlib). So `1 / ‖ζ(1+it)‖` in `MainBounds` is a genuine
reciprocal, not Lean's `1 / 0 = 0`. -/
theorem riemannZeta_one_add_ne_zero (t : ℝ) : riemannZeta (1 + (t : ℂ) * I) ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by simp)

theorem norm_riemannZeta_one_add_pos (t : ℝ) : 0 < ‖riemannZeta (1 + (t : ℂ) * I)‖ :=
  norm_pos_iff.mpr (riemannZeta_one_add_ne_zero t)

/-- Mathlib's `riemannZeta` is the Dirichlet series `Σ 1/(n+1)^s` on `Re s > 1`
(and holomorphic off `s = 1`), hence the Riemann zeta function. -/
example {s : ℂ} (hs : 1 < s.re) : riemannZeta s = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ s :=
  zeta_eq_tsum_one_div_nat_add_one_cpow hs

/-- `logDeriv riemannZeta` is `ζ'/ζ`. -/
theorem logDeriv_riemannZeta_eq (s : ℂ) :
    logDeriv riemannZeta s = deriv riemannZeta s / riemannZeta s := rfl

/-- `logDeriv Complex.Gamma` is Mathlib's digamma function `ψ`. -/
theorem gammaTerm_eq_digamma (t : ℝ) :
    gammaTerm t =
      -Real.log Real.pi / 2 + (Complex.digamma ((3 + (t : ℂ) * I) / 2)).re / 2 := rfl

theorem gammaTerm₀_eq_digamma (t : ℝ) :
    gammaTerm₀ t =
      -Real.log Real.pi / 2 + (Complex.digamma (1 + (t : ℂ) * I / 2)).re / 2 := rfl

/-- The arguments of `ψ` are `s₀/2 + 1` and `(s₀ - 1)/2 + 1` for `s₀ = 1 + it`. -/
theorem gamma_args (t : ℝ) :
    (3 + (t : ℂ) * I) / 2 = (1 + (t : ℂ) * I) / 2 + 1 ∧
      1 + (t : ℂ) * I / 2 = ((1 + (t : ℂ) * I) - 1) / 2 + 1 := by
  constructor <;> ring

/-! ## The zero mass -/

/-- `ξ(1) = 1/2 ≠ 0`: the pole of `ζ` is not among the `Zero`s. -/
theorem riemannXi_one : riemannXi 1 = 1 / 2 := by
  simp [riemannXi]

theorem riemannXi_zero : riemannXi 0 = 1 / 2 := by
  simp [riemannXi]

/-- For `ρ = 1/2 + iγ`: `|s₀ - ρ|² = 1/4 + (t - γ)²`. -/
theorem norm_sq_one_add_sub_half (t γ : ℝ) :
    ‖(1 + (t : ℂ) * I) - ((1 / 2 : ℝ) + (γ : ℂ) * I)‖ ^ 2 = 1 / 4 + (t - γ) ^ 2 := by
  have h1 : ((1 + (t : ℂ) * I) - (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I)).re = 1 / 2 := by
    simp; norm_num
  have h2 : ((1 + (t : ℂ) * I) - (((1 / 2 : ℝ) : ℂ) + (γ : ℂ) * I)).im = t - γ := by simp
  rw [Complex.sq_norm, Complex.normSq_apply, h1, h2]
  ring

/-- Under RH each term of `zeroMassAt t` is `m_ρ / (1/4 + (t - γ)²)`, `γ = Im ρ`. -/
theorem zeroMass_term_RH (hRH : RiemannHypothesis) (t : ℝ) (ρ : Zero) :
    (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2 =
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / (1 / 4 + (t - (ρ : ℂ).im) ^ 2) := by
  have hre : (ρ : ℂ).re = 1 / 2 := xi_zero_re_eq_half_of_riemannHypothesis hRH ρ.property
  have h1 : ((1 + (t : ℂ) * I) - (ρ : ℂ)).re = 1 / 2 := by
    simp [hre]; norm_num
  have h2 : ((1 + (t : ℂ) * I) - (ρ : ℂ)).im = t - (ρ : ℂ).im := by simp
  rw [Complex.sq_norm, Complex.normSq_apply, h1, h2]
  congr 1
  ring

theorem zeroMassAt_eq_RH (hRH : RiemannHypothesis) (t : ℝ) :
    zeroMassAt t =
      ∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / (1 / 4 + (t - (ρ : ℂ).im) ^ 2) :=
  tsum_congr (zeroMass_term_RH hRH t)

theorem zeroMassAt_nonneg (t : ℝ) : 0 ≤ zeroMassAt t :=
  tsum_nonneg fun _ ↦ by positivity

/-- (Z0) determines `Z`: the `Z` of `AnalyticCore t` is unique. -/
theorem coreZ0_iff (t Z : ℝ) :
    CoreZ0 t Z ↔ Z = 2 * ((logDeriv riemannZeta (1 + (t : ℂ) * I)).re + gammaTerm t) := by
  unfold CoreZ0
  constructor <;> intro h <;> linarith

/-! ## The range `t ≥ 10^10` and the factor -/

/-- The hypothesis is the real inequality `10000000000 ≤ t`. -/
theorem range_iff (t : ℝ) : (10 : ℝ) ^ 10 ≤ t ↔ (10000000000 : ℝ) ≤ t := by norm_num

/-- The hypothesis set is inhabited. -/
example : ∃ t : ℝ, (10 : ℝ) ^ 10 ≤ t := ⟨(10 : ℝ) ^ 10, le_rfl⟩

/-- `upperFactor` is PseudoPrime's `lValueUpperFactor` (LLS Theorem 1.5) with `q ↦ t`. -/
theorem upperFactor_natCast (q : ℕ) :
    upperFactor (q : ℝ) = PseudoPrime.LLS.PaperStatements.lValueUpperFactor q := rfl

theorem reciprocalFactor_natCast (q : ℕ) :
    upperFactor (q : ℝ) + 14 * Real.log (Real.log q) / Real.log q =
      PseudoPrime.LLS.PaperStatements.lValueReciprocalFactor q := rfl

theorem exp_two_lt_nine : Real.exp 2 < 9 := by
  have h := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith [Real.exp_pos 1]

theorem twenty_le_log {t : ℝ} (ht : (10 : ℝ) ^ 10 ≤ t) : 20 ≤ Real.log t := by
  have h10 : (2 : ℝ) ≤ Real.log 10 :=
    (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_two_lt_nine])
  have h1 : Real.log ((10 : ℝ) ^ 10) ≤ Real.log t := Real.log_le_log (by positivity) ht
  rw [Real.log_pow] at h1
  push_cast at h1
  linarith

theorem two_le_log_log {t : ℝ} (ht : (10 : ℝ) ^ 10 ≤ t) : 2 ≤ Real.log (Real.log t) := by
  have h := twenty_le_log ht
  exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_two_lt_nine])

/-- `log log t - 1/5 < upperFactor t < log log t + 1/2` on the whole range. -/
theorem upperFactor_bounds {t : ℝ} (ht : (10 : ℝ) ^ 10 ≤ t) :
    Real.log (Real.log t) - 1 / 5 < upperFactor t ∧
      upperFactor t < Real.log (Real.log t) + 1 / 2 := by
  have h2 := two_le_log_log ht
  have hlt := Real.log_two_lt_d9
  have hgt := Real.log_two_gt_d9
  have hpos : 0 < 1 / Real.log (Real.log t) := by
    have : (0 : ℝ) < Real.log (Real.log t) := by linarith
    positivity
  have hle : 1 / Real.log (Real.log t) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) h2
  unfold upperFactor
  constructor <;> linarith

theorem upperFactor_pos {t : ℝ} (ht : (10 : ℝ) ^ 10 ≤ t) : 0 < upperFactor t := by
  have := (upperFactor_bounds ht).1
  have := two_le_log_log ht
  linarith

/-- For very large `t` (`log log t ≥ 6`) the factor is below Littlewood's `log log t`. -/
theorem upperFactor_lt_loglog {t : ℝ} (h6 : 6 ≤ Real.log (Real.log t)) :
    upperFactor t < Real.log (Real.log t) := by
  have hgt := Real.log_two_gt_d9
  have hle : 1 / Real.log (Real.log t) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) h6
  unfold upperFactor
  linarith

/-- For `log log t ≤ 5` (e.g. at `t = 10^10`, where `log log t ≈ 3.137`) the factor EXCEEDS
`log log t`: the first bound of `MainBounds` is then weaker than `2e^γ log log t`. -/
theorem loglog_lt_upperFactor {t : ℝ} (h0 : 0 < Real.log (Real.log t))
    (h5 : Real.log (Real.log t) ≤ 5) : Real.log (Real.log t) < upperFactor t := by
  have hlt := Real.log_two_lt_d9
  have hle : 1 / 5 ≤ 1 / Real.log (Real.log t) :=
    one_div_le_one_div_of_le h0 h5
  unfold upperFactor
  linarith

/-! ## `MainBounds` is not vacuous -/

/-- Both right-hand sides of `MainBounds t` are positive on the range. -/
theorem mainBounds_rhs_pos {t : ℝ} (ht : (10 : ℝ) ^ 10 ≤ t) :
    0 < 2 * Real.exp Real.eulerMascheroniConstant * upperFactor t ∧
      0 < 12 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 *
        (upperFactor t + 14 * Real.log (Real.log t) / Real.log t) := by
  have hU := upperFactor_pos ht
  have h20 := twenty_le_log ht
  have h2 := two_le_log_log ht
  have hE := Real.exp_pos Real.eulerMascheroniConstant
  have h14 : 0 ≤ 14 * Real.log (Real.log t) / Real.log t :=
    div_nonneg (by linarith) (by linarith)
  refine ⟨mul_pos (mul_pos two_pos hE) hU, mul_pos ?_ (by linarith)⟩
  exact div_pos (mul_pos (by norm_num) hE) (pow_pos Real.pi_pos 2)

/-- `MainBounds t` gives a genuine two-sided bound: a POSITIVE lower bound and a finite upper
bound for `‖ζ(1+it)‖`, the upper one below `2e^γ (log log t + 1/2)`. -/
theorem mainBounds_two_sided {t : ℝ} (ht : (10 : ℝ) ^ 10 ≤ t) (h : MainBounds t) :
    0 < Real.pi ^ 2 / (12 * Real.exp Real.eulerMascheroniConstant) /
        (upperFactor t + 14 * Real.log (Real.log t) / Real.log t) ∧
      Real.pi ^ 2 / (12 * Real.exp Real.eulerMascheroniConstant) /
          (upperFactor t + 14 * Real.log (Real.log t) / Real.log t) ≤
        ‖riemannZeta (1 + (t : ℂ) * I)‖ ∧
      ‖riemannZeta (1 + (t : ℂ) * I)‖ ≤
        2 * Real.exp Real.eulerMascheroniConstant * upperFactor t ∧
      2 * Real.exp Real.eulerMascheroniConstant * upperFactor t <
        2 * Real.exp Real.eulerMascheroniConstant * (Real.log (Real.log t) + 1 / 2) := by
  obtain ⟨hup, hlow⟩ := h
  obtain ⟨_, hB⟩ := mainBounds_rhs_pos ht
  have hN := norm_riemannZeta_one_add_pos t
  have hE := Real.exp_pos Real.eulerMascheroniConstant
  have hpi := Real.pi_pos
  have hF : 0 < upperFactor t + 14 * Real.log (Real.log t) / Real.log t := by
    have hU := upperFactor_pos ht
    have h20 := twenty_le_log ht
    have h2 := two_le_log_log ht
    have h14 : 0 ≤ 14 * Real.log (Real.log t) / Real.log t :=
      div_nonneg (by linarith) (by linarith)
    linarith
  have heq : Real.pi ^ 2 / (12 * Real.exp Real.eulerMascheroniConstant) /
        (upperFactor t + 14 * Real.log (Real.log t) / Real.log t) =
      1 / (12 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 *
        (upperFactor t + 14 * Real.log (Real.log t) / Real.log t)) := by
    field_simp
  refine ⟨by positivity, ?_, hup, ?_⟩
  · rw [heq]
    exact (one_div_le hN hB).mp hlow
  · exact mul_lt_mul_of_pos_left (upperFactor_bounds ht).2 (mul_pos two_pos hE)

/-! ## The final statement is in Mathlib terms: elaboration checks -/

/-- `10 ^ 10 ≤ t` with `t : ℝ` elaborates to the inequality between REAL numbers `(10:ℝ)^(10:ℕ) ≤ t`. -/
example (t : ℝ) : (10 ^ 10 ≤ t) = ((10 : ℝ) ^ (10 : ℕ) ≤ t) := rfl

/-- `1 + t * Complex.I` with `t : ℝ` is `1 + (t : ℂ) * I` (coercion `Complex.ofReal`). -/
example (t : ℝ) : (1 + t * Complex.I : ℂ) = 1 + Complex.ofReal t * Complex.I := rfl

/-- `MainBounds t` is definitionally the Mathlib-only statement of the LLS display. -/
theorem mainBounds_iff (t : ℝ) :
    MainBounds t ↔
      (‖riemannZeta (1 + t * Complex.I)‖ ≤
          2 * Real.exp Real.eulerMascheroniConstant *
            (Real.log (Real.log t) - Real.log 2 + 1 / 2 + 1 / Real.log (Real.log t)) ∧
        1 / ‖riemannZeta (1 + t * Complex.I)‖ ≤
          12 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 *
            (Real.log (Real.log t) - Real.log 2 + 1 / 2 + 1 / Real.log (Real.log t) +
              14 * Real.log (Real.log t) / Real.log t)) :=
  Iff.rfl

/-- `RiemannHypothesis` (the type of the single axiom) unfolds to Mathlib's statement. -/
example :
    RiemannHypothesis ↔
      ∀ (s : ℂ), riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2 :=
  Iff.rfl

/-- `Real.eulerMascheroniConstant` is `γ = lim (H_n - log n)`, and `1/2 < γ < 2/3`. -/
example :
    Filter.Tendsto (fun n : ℕ ↦ (harmonic n : ℝ) - Real.log n) Filter.atTop
      (nhds Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

example : 1 / 2 < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 2 / 3 :=
  ⟨Real.one_half_lt_eulerMascheroniConstant, Real.eulerMascheroniConstant_lt_two_thirds⟩

/-- `Real.log` is the natural logarithm, inverse to `Real.exp`. -/
example (x : ℝ) : Real.log (Real.exp x) = x := Real.log_exp x

end LittlewoodZetaOne.Parts.Audit

#print axioms LittlewoodZetaOne.Parts.Audit.norm_twist
#print axioms LittlewoodZetaOne.Parts.Audit.twist_re
#print axioms LittlewoodZetaOne.Parts.Audit.logSum_zero
#print axioms LittlewoodZetaOne.Parts.Audit.recSum_zero
#print axioms LittlewoodZetaOne.Parts.Audit.riemannZeta_one_add_ne_zero
#print axioms LittlewoodZetaOne.Parts.Audit.differentiableAt_riemannZeta_one_add
#print axioms LittlewoodZetaOne.Parts.Audit.zeroMassAt_eq_RH
#print axioms LittlewoodZetaOne.Parts.Audit.zeroMassAt_nonneg
#print axioms LittlewoodZetaOne.Parts.Audit.coreZ0_iff
#print axioms LittlewoodZetaOne.Parts.Audit.upperFactor_bounds
#print axioms LittlewoodZetaOne.Parts.Audit.mainBounds_rhs_pos
#print axioms LittlewoodZetaOne.Parts.Audit.mainBounds_two_sided
#print axioms LittlewoodZetaOne.Parts.Audit.mainBounds_iff
