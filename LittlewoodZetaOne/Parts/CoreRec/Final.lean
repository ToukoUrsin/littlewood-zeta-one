/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LittlewoodZetaOne.Parts.CoreRec.Mellin

/-!
# (Z2): the reciprocal formula at s0 = 1 + it

Real parts and bounds of the exact residue formula
recSum_eq_residues (Mellin.lean), combined with (Z0).
-/

open Complex
open PseudoPrime.AnalyticNumberTheory
open PseudoPrime.AnalyticNumberTheory.RiemannXi

namespace LittlewoodZetaOne.Parts.CoreRec

/-! ## Gamma poles -/

theorem gammaPole_add_one_re (t : ℝ) (n : ℕ) : ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1).re = -(2 + 2 * (n : ℝ)) := by
  rw [Complex.add_re, gammaPole_re, Complex.one_re]; ring

theorem gammaPole_add_one_ne_zero (t : ℝ) (n : ℕ) : (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1 ≠ 0 :=
  ne_zero_of_re_ne (by
    rw [gammaPole_add_one_re]
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    intro h; linarith)

theorem gammaResidue_eq (t : ℝ) (n : ℕ) (x : ℝ) :
    PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaResidue (2 + (t : ℂ) * I) n x =
      (x : ℂ) ^ (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1)) - (x : ℂ)⁻¹ * (1 / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1))) := by
  have h : (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) ≠ -1 := fun h ↦ gammaPole_add_one_ne_zero t n (by rw [h]; norm_num)
  rw [PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaResidue, if_neg h]
  ring

theorem alg_partial {a : ℂ} (ha : a ≠ 0) (hb : a + 1 ≠ 0) :
    1 / (a * (a + 1)) = (1 / (-(a + 1) / 2) - 1 / (-a / 2)) / 2 := by
  field_simp <;> ring

theorem gammaB_re (t : ℝ) : (1 + (t : ℂ) * I / 2).re = 1 := by simp

theorem gammaA_re (t : ℝ) : ((3 + (t : ℂ) * I) / 2).re = 3 / 2 := by simp

theorem gammaPole_partial (t : ℝ) (n : ℕ) :
    1 / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1)) =
      (1 / (1 + (t : ℂ) * I / 2 + (n : ℂ)) - 1 / ((3 + (t : ℂ) * I) / 2 + (n : ℂ))) / 2 := by
  have e1 : 1 + (t : ℂ) * I / 2 + (n : ℂ) = -((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1) / 2 := by
    unfold PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole; ring
  have e2 : (3 + (t : ℂ) * I) / 2 + (n : ℂ) = -(PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) / 2 := by
    unfold PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole; ring
  rw [e1, e2]
  exact alg_partial (gammaPole_ne_zero t n) (gammaPole_add_one_ne_zero t n)

theorem gammaPole_D_summable (t : ℝ) : Summable (fun n : ℕ ↦ 1 / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1))) := by
  have h := (PseudoPrime.AnalyticNumberTheory.Gamma.summable_resolventDifference (s := 1 + (t : ℂ) * I / 2)
    (t := (3 + (t : ℂ) * I) / 2) (by rw [gammaB_re]; norm_num) (by rw [gammaA_re]; norm_num)).div_const 2
  exact h.congr (fun n ↦ (gammaPole_partial t n).symm)

theorem gammaPole_D_tsum (t : ℝ) :
    (∑' n : ℕ, 1 / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1))) =
      (Complex.digamma ((3 + (t : ℂ) * I) / 2) - Complex.digamma (1 + (t : ℂ) * I / 2)) / 2 := by
  rw [PseudoPrime.AnalyticNumberTheory.Gamma.digamma_sub_eq_resolventSeries (s := (3 + (t : ℂ) * I) / 2)
    (t := 1 + (t : ℂ) * I / 2) (by rw [gammaA_re]; norm_num) (by rw [gammaB_re]; norm_num),
    ← tsum_div_const]
  exact tsum_congr (fun n ↦ gammaPole_partial t n)

/-- Re of the constant gamma-pole sum is G(t) - G0(t). -/
theorem gammaPole_D_re (t : ℝ) : (∑' n : ℕ, 1 / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1))).re = gammaTerm t - gammaTerm₀ t := by
  rw [gammaPole_D_tsum, Complex.div_ofNat_re, Complex.sub_re]
  simp only [Complex.digamma_def]
  unfold gammaTerm gammaTerm₀
  ring

theorem norm_cpow_gammaPole (t : ℝ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ‖(x : ℂ) ^ (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n)‖ = x⁻¹ ^ 3 * (x⁻¹ ^ 2) ^ n := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, gammaPole_re, Real.rpow_neg hx.le]
  have h : (3 + 2 * (n : ℝ)) = ((3 + 2 * n : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast, ← inv_pow, pow_add, pow_mul]

theorem three_le_norm_gammaPole (t : ℝ) (n : ℕ) : (3 : ℝ) ≤ ‖(PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n)‖ := by
  have h := Complex.abs_re_le_norm (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n)
  rw [gammaPole_re, abs_neg] at h
  have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have := le_abs_self (3 + 2 * (n : ℝ))
  linarith

theorem two_le_norm_gammaPole_add_one (t : ℝ) (n : ℕ) : (2 : ℝ) ≤ ‖(PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1‖ := by
  have h := Complex.abs_re_le_norm ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1)
  rw [gammaPole_add_one_re, abs_neg] at h
  have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have := le_abs_self (2 + 2 * (n : ℝ))
  linarith

theorem norm_gammaPole_T_term_le (t : ℝ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ‖(x : ℂ) ^ (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1))‖ ≤ x⁻¹ ^ 3 / 6 * (x⁻¹ ^ 2) ^ n := by
  rw [norm_div, norm_mul, norm_cpow_gammaPole t hx n]
  have h3 := three_le_norm_gammaPole t n
  have h2 := two_le_norm_gammaPole_add_one t n
  have hnum : 0 ≤ x⁻¹ ^ 3 * (x⁻¹ ^ 2) ^ n := by positivity
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left hnum (by norm_num)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sub_nonneg.mpr h2)])

theorem inv_sq_le_quarter {x : ℝ} (hx : 2 ≤ x) : x⁻¹ ^ 2 ≤ 1 / 4 := by
  have hx0 : 0 < x := by linarith
  have hu0 : 0 < x⁻¹ := inv_pos.mpr hx0
  have hu : x⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hx
  have := mul_le_mul hu hu hu0.le (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  rw [sq]
  linarith

theorem gammaPole_T_majorant {x : ℝ} (hx : 2 ≤ x) :
    HasSum (fun n : ℕ ↦ x⁻¹ ^ 3 / 6 * (x⁻¹ ^ 2) ^ n) (x⁻¹ ^ 3 / 6 * (1 - x⁻¹ ^ 2)⁻¹) :=
  (hasSum_geometric_of_lt_one (sq_nonneg _)
    (lt_of_le_of_lt (inv_sq_le_quarter hx) (by norm_num))).mul_left _

theorem gammaPole_T_summable (t : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    Summable (fun n : ℕ ↦ (x : ℂ) ^ (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1))) :=
  Summable.of_norm_bounded (gammaPole_T_majorant hx).summable
    (fun n ↦ norm_gammaPole_T_term_le t (by linarith) n)

/-- The x-dependent gamma-pole sum is at most 2/x^3 for x at least 2. -/
theorem norm_gammaPole_T_le (t : ℝ) {x : ℝ} (hx : 2 ≤ x) : ‖(∑' n : ℕ, (x : ℂ) ^ (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1)))‖ ≤ 2 / x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hb := tsum_of_norm_bounded (gammaPole_T_majorant hx)
    (fun n ↦ norm_gammaPole_T_term_le t hx0 n)
  refine hb.trans ?_
  have hq := inv_sq_le_quarter hx
  have hinv : (1 - x⁻¹ ^ 2)⁻¹ ≤ (3 / 4 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith)
  have hu3 : 0 ≤ x⁻¹ ^ 3 := by positivity
  have h1 : x⁻¹ ^ 3 / 6 * (1 - x⁻¹ ^ 2)⁻¹ ≤ x⁻¹ ^ 3 / 6 * (3 / 4 : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left hinv (by positivity)
  have h2 : (3 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
  rw [h2] at h1
  have h3 : 2 / x ^ 3 = 2 * x⁻¹ ^ 3 := by rw [div_eq_mul_inv, inv_pow]
  rw [h3]
  linarith

theorem gammaResidue_tsum (t : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    (∑' n : ℕ, PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaResidue (2 + (t : ℂ) * I) n x) =
      (∑' n : ℕ, (x : ℂ) ^ (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1))) - (x : ℂ)⁻¹ * (∑' n : ℕ, 1 / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1))) := by
  rw [tsum_congr (fun n ↦ gammaResidue_eq t n x)]
  exact ((gammaPole_T_summable t hx).hasSum.sub
    ((gammaPole_D_summable t).hasSum.mul_left _)).tsum_eq

/-! ## Zeros -/

theorem zeroPole_mul_add_one (hRH : RiemannHypothesis) (t : ℝ) (ρ : Zero) :
    ((ρ : ℂ) - (1 + (t : ℂ) * I)) * (((ρ : ℂ) - (1 + (t : ℂ) * I)) + 1) = -((‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have hre := zeroPole_re hRH t ρ
  have h1 : ((ρ : ℂ) - (1 + (t : ℂ) * I)) + 1 = -(starRingEnd ℂ) ((ρ : ℂ) - (1 + (t : ℂ) * I)) := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.conj_re, hre]; norm_num
    · rw [Complex.add_im, Complex.one_im, Complex.neg_im, Complex.conj_im]; ring
  rw [h1, mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_sub_rev (ρ : ℂ) (1 + (t : ℂ) * I)]

theorem alg_zero_res (m X u c : ℂ) (hc : c ≠ 0) :
    m * ((X - u) / (-c)) = m / c * u - m / c * X := by
  field_simp <;> ring

theorem zeroResidue_eq (hRH : RiemannHypothesis) (t : ℝ) (x : ℝ) (ρ : Zero) :
    (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (((x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I)) - (x : ℂ)⁻¹) / (((ρ : ℂ) - (1 + (t : ℂ) * I)) * (((ρ : ℂ) - (1 + (t : ℂ) * I)) + 1))) =
      (((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) * (x : ℂ)⁻¹ - (((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I)) := by
  have hpos : 0 < ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ :=
    lt_of_lt_of_le (by norm_num) (half_le_norm_s0_sub_zero hRH t ρ)
  have hn : ((‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos hpos 2).ne'
  rw [zeroPole_mul_add_one hRH t ρ, Complex.ofReal_div, Complex.ofReal_natCast]
  exact alg_zero_res _ _ _ _ hn

theorem norm_zeroW_term (hRH : RiemannHypothesis) (t : ℝ) {x : ℝ} (hx : 0 < x) (ρ : Zero) :
    ‖(((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I))‖ = x ^ (-(1 / 2) : ℝ) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2) := by
  have hw : 0 ≤ ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2) := div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, zeroPole_re hRH t ρ, mul_comm]

theorem zeroW_summable (hRH : RiemannHypothesis) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Summable (fun ρ : Zero ↦ (((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I))) :=
  Summable.of_norm_bounded ((summable_zeroMassAt hRH t).mul_left (x ^ (-(1 / 2) : ℝ)))
    (fun ρ ↦ (norm_zeroW_term hRH t hx ρ).le)

/-- The oscillating zero sum is at most Z / sqrt x. -/
theorem norm_zeroW_le (hRH : RiemannHypothesis) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖(∑' ρ : Zero, (((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I)))‖ ≤ x ^ (-(1 / 2) : ℝ) * zeroMassAt t := by
  unfold zeroMassAt
  exact tsum_of_norm_bounded ((summable_zeroMassAt hRH t).hasSum.mul_left (x ^ (-(1 / 2) : ℝ)))
    (fun ρ ↦ (norm_zeroW_term hRH t hx ρ).le)

theorem zeroResidue_tsum (hRH : RiemannHypothesis) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    (∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (((x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I)) - (x : ℂ)⁻¹) / (((ρ : ℂ) - (1 + (t : ℂ) * I)) * (((ρ : ℂ) - (1 + (t : ℂ) * I)) + 1)))) = ((zeroMassAt t : ℝ) : ℂ) * (x : ℂ)⁻¹ - (∑' ρ : Zero, (((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I))) := by
  have hZ : HasSum (fun ρ : Zero ↦ (((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ)) ((zeroMassAt t : ℝ) : ℂ) := by
    unfold zeroMassAt
    exact Complex.hasSum_ofReal.mpr (summable_zeroMassAt hRH t).hasSum
  rw [tsum_congr (fun ρ ↦ zeroResidue_eq hRH t x ρ)]
  exact ((hZ.mul_right _).sub (zeroW_summable hRH t hx).hasSum).tsum_eq

/-! ## Pole of zeta -/

theorem norm_poleTerm_le {t : ℝ} (ht : 1 ≤ t) {x : ℝ} (hx : 2 ≤ x) : ‖(((x : ℂ) ^ (-((t : ℂ) * I)) - (x : ℂ)⁻¹) / ((-((t : ℂ) * I)) * ((-((t : ℂ) * I)) + 1)))‖ ≤ 2 / t ^ 2 := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  have h1 : ‖(x : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, poleAlpha_re, Real.rpow_zero]
  have h2 : ‖(x : ℂ)⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hx
    linarith
  have hnum : ‖(x : ℂ) ^ (-((t : ℂ) * I)) - (x : ℂ)⁻¹‖ ≤ 3 / 2 := by
    have := norm_sub_le ((x : ℂ) ^ (-((t : ℂ) * I))) ((x : ℂ)⁻¹)
    linarith
  have ha : ‖(-((t : ℂ) * I))‖ = t := by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
  have hb : t ≤ ‖(-((t : ℂ) * I)) + 1‖ := by
    have h := Complex.abs_im_le_norm ((-((t : ℂ) * I)) + 1)
    have him : ((-((t : ℂ) * I)) + 1).im = -t := by
      simp only [Complex.add_im, Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re,
        Complex.one_im, add_zero]
    rw [him, abs_neg] at h
    exact (le_abs_self t).trans h
  rw [norm_div, norm_mul, ha]
  have hden : t ^ 2 ≤ t * ‖(-((t : ℂ) * I)) + 1‖ := by nlinarith
  have hpos : 0 < t ^ 2 := by positivity
  have s1 : ‖(x : ℂ) ^ (-((t : ℂ) * I)) - (x : ℂ)⁻¹‖ / (t * ‖(-((t : ℂ) * I)) + 1‖) ≤ (3 / 2) / (t * ‖(-((t : ℂ) * I)) + 1‖) :=
    div_le_div_of_nonneg_right hnum (by positivity)
  have s2 : (3 / 2 : ℝ) / (t * ‖(-((t : ℂ) * I)) + 1‖) ≤ (3 / 2) / t ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) hpos hden
  have s3 : (3 / 2 : ℝ) / t ^ 2 ≤ 2 / t ^ 2 :=
    div_le_div_of_nonneg_right (by norm_num) hpos.le
  exact s1.trans (s2.trans s3)

/-! ## Assembly -/

theorem re_assemble (L Ip T D W : ℂ) (Z x : ℝ) :
    (-L * (1 - (x : ℂ)⁻¹) + Ip - (T - (x : ℂ)⁻¹ * D) - ((Z : ℂ) * (x : ℂ)⁻¹ - W)).re =
      -L.re * (1 - x⁻¹) + Ip.re - T.re + x⁻¹ * D.re - Z * x⁻¹ + W.re := by
  rw [← Complex.ofReal_inv]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero]
  ring

theorem exists_theta {Z s w : ℝ} (hZ : 0 ≤ Z) (hs : 0 < s) (hw : |w| ≤ Z / s) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧ θ / s * Z = -w := by
  rcases eq_or_lt_of_le hZ with h0 | hpos
  · refine ⟨0, by norm_num, ?_⟩
    rw [← h0, zero_div] at hw
    have hw0 : w = 0 := abs_eq_zero.mp (le_antisymm hw (abs_nonneg w))
    rw [hw0, zero_div, zero_mul, neg_zero]
  · have hs' := hs.ne'
    have hZ' := hpos.ne'
    refine ⟨-w * s / Z, ?_, ?_⟩
    · rw [abs_div, abs_mul, abs_neg, abs_of_pos hs, abs_of_pos hpos, div_le_one hpos]
      rwa [le_div_iff₀ hs] at hw
    · field_simp

/-- (Z2): the reciprocal formula at s0 = 1 + it. -/
theorem coreZ2 (hRH : RiemannHypothesis) {t : ℝ} (ht : 1 ≤ t) : CoreZ2 t (zeroMassAt t) := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have ht0 : t ≠ 0 := by
    intro h
    rw [h] at ht
    norm_num at ht
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hWre : |(∑' ρ : Zero, (((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I))).re| ≤ zeroMassAt t / Real.sqrt x := by
    refine (Complex.abs_re_le_norm _).trans ((norm_zeroW_le hRH t hx0).trans_eq ?_)
    rw [Real.rpow_neg hx0.le, Real.sqrt_eq_rpow]
    ring
  obtain ⟨θ, hθ, hθeq⟩ := exists_theta (zeroMassAt_nonneg t) hsq hWre
  refine ⟨θ, -(((x : ℂ) ^ (-((t : ℂ) * I)) - (x : ℂ)⁻¹) / ((-((t : ℂ) * I)) * ((-((t : ℂ) * I)) + 1))).re + (∑' n : ℕ, (x : ℂ) ^ (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1))).re, hθ, ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := abs_le.mp ((Complex.abs_re_le_norm (((x : ℂ) ^ (-((t : ℂ) * I)) - (x : ℂ)⁻¹) / ((-((t : ℂ) * I)) * ((-((t : ℂ) * I)) + 1)))).trans (norm_poleTerm_le ht hx))
    obtain ⟨b1, b2⟩ := abs_le.mp ((Complex.abs_re_le_norm (∑' n : ℕ, (x : ℂ) ^ (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) / ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) * ((PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1)))).trans (norm_gammaPole_T_le t hx))
    rw [abs_le]
    constructor <;> linarith
  · have hrec := congrArg Complex.re (recSum_eq_residues hRH ht0 (by linarith : 1 < x))
    rw [gammaResidue_tsum t hx, zeroResidue_tsum hRH t hx0, re_assemble] at hrec
    have hz0 := coreZ0 hRH ht
    unfold CoreZ0 at hz0
    have hD := gammaPole_D_re t
    linear_combination (-1 : ℝ) * hrec + (-1 : ℝ) * hθeq + (-x⁻¹) * hz0 + (-x⁻¹) * hD

end LittlewoodZetaOne.Parts.CoreRec
