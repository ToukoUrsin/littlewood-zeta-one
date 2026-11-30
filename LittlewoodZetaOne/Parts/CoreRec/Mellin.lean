/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LittlewoodZetaOne.Parts.CoreRec.Mass
import PseudoPrime.AnalyticNumberTheory.General.ReciprocalMellinInversion
import PseudoPrime.AnalyticNumberTheory.Gamma.ReciprocalPoleMellin
import PseudoPrime.AnalyticNumberTheory.Gamma.EulerLogSeries

/-!
# Reciprocal Mellin formula for zeta at s0 = 1 + it (exact form)

Termwise Mellin inversion of the Hadamard / digamma / pole expansion of -zeta'/zeta(s0 + u)
against the kernel x^u/(u(u+1)); no contour shifts. The pole of zeta is a resolvent at -it
(real part 0), handled by translating the vertical line.
-/

open Complex
open PseudoPrime.AnalyticNumberTheory
open PseudoPrime.AnalyticNumberTheory.RiemannXi

namespace LittlewoodZetaOne.Parts.CoreRec

/-! ## Arithmetic side -/

/-- Twisted von Mangoldt coefficients. -/
noncomputable def twistCoeff (t : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * twist t n

theorem twistCoeff_zero (t : ℝ) : twistCoeff t 0 = 0 := by
  rw [twistCoeff, ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul]

theorem recSum_eq_shifted (t x : ℝ) :
    recSum t x =
      General.reciprocalWeightedSum (General.shiftedLSeriesCoefficient (twistCoeff t) 1) x := by
  unfold recSum General.reciprocalWeightedSum
  apply Finset.sum_congr rfl
  intro n _
  simp only [General.shiftedLSeriesCoefficient, twistCoeff, Complex.ofReal_one, Complex.cpow_neg,
    Complex.cpow_one, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_natCast]
  ring

theorem term_twistCoeff (t : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (twistCoeff t) s n =
      LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (s + (t : ℂ) * I) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, twistCoeff, twist,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg]
    ring

theorem add_tI_re (s : ℂ) (t : ℝ) : (s + (t : ℂ) * I).re = s.re := by
  rw [Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]

theorem LSeriesSummable_twistCoeff (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (twistCoeff t) s := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s + (t : ℂ) * I)
    (by rw [add_tI_re]; exact hs)
  rw [LSeriesSummable] at h ⊢
  rwa [funext (term_twistCoeff t s)]

theorem LSeries_twistCoeff (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (twistCoeff t) s = -logDeriv riemannZeta (s + (t : ℂ) * I) := by
  have hre : 1 < (s + (t : ℂ) * I).re := by rw [add_tI_re]; exact hs
  have h1 : LSeries (twistCoeff t) s =
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (s + (t : ℂ) * I) :=
    tsum_congr (term_twistCoeff t s)
  rw [h1, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, logDeriv_apply,
    neg_div]

theorem vert_re (τ y : ℝ) : ((τ : ℂ) + y * I).re = τ := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

theorem ne_zero_of_re_ne {w : ℂ} (h : w.re ≠ 0) : w ≠ 0 := fun h0 ↦ h (by rw [h0, Complex.zero_re])

theorem vert_ne_zero {τ : ℝ} (hτ : 0 < τ) (y : ℝ) : ((τ : ℂ) + y * I) ≠ 0 :=
  ne_zero_of_re_ne (by rw [vert_re]; exact hτ.ne')

theorem vert_add_one_ne_zero {τ : ℝ} (hτ : 0 < τ) (y : ℝ) : ((τ : ℂ) + y * I) + 1 ≠ 0 :=
  ne_zero_of_re_ne (by rw [Complex.add_re, vert_re, Complex.one_re]; linarith)

/-- The twisted smoothed sum as a vertical integral of -zeta'/zeta(s0 + u). -/
theorem recSum_eq_integral (t : ℝ) {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    recSum t x =
      (2 * Real.pi : ℝ)⁻¹ •
        ∫ y : ℝ,
          -logDeriv riemannZeta ((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)) * (x : ℂ) ^ ((τ : ℂ) + y * I) /
            (((τ : ℂ) + y * I) * (((τ : ℂ) + y * I) + 1)) := by
  have hsum : LSeriesSummable (twistCoeff t) ((1 + τ : ℝ) : ℂ) :=
    LSeriesSummable_twistCoeff t (by rw [Complex.ofReal_re]; linarith)
  rw [recSum_eq_shifted,
    General.reciprocalWeightedSum_shifted_integral (twistCoeff t) (twistCoeff_zero t) 1 hx hτ hsum]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  have hr : 1 < (((1 + τ : ℝ) : ℂ) + y * I).re := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    linarith
  rw [LSeries_twistCoeff t hr]
  have he : ((1 + τ : ℝ) : ℂ) + y * I + (t : ℂ) * I = (1 + (t : ℂ) * I) + ((τ : ℂ) + y * I) := by
    push_cast; ring
  rw [he]

/-! ## Kernel algebra -/

theorem alg_kernel {X α z : ℂ} (hα : α ≠ 0) (hz : z ≠ 0) (h1 : z + 1 ≠ 0) (hzα : z - α ≠ 0) :
    X / (α * z * (z - α)) * (z / (z + 1)) = (1 / (z - α) + 1 / α) * (X / (z * (z + 1))) := by
  field_simp <;> ring

theorem alg_pole {X1 X2 α z : ℂ} (hα : α ≠ 0) (hz : z ≠ 0) (h1 : z + 1 ≠ 0) (hzα : z - α ≠ 0)
    (hβ : -1 - α ≠ 0) :
    (X1 * X2) / (α * z * (z - α)) * (z / (z + 1)) =
      (X1 * (-1 - α) / α) * (X2 / ((-1 - α) * (z - α) * ((z - α) - (-1 - α)))) := by
  have e : (z - α) - (-1 - α) = z + 1 := by ring
  rw [e]
  field_simp <;> ring

theorem alg_res {A B Xi α : ℂ} (hα : α ≠ 0) (hβ : -1 - α ≠ 0) (hα1 : α + 1 ≠ 0)
    (h : A * B = Xi) :
    (A * (-1 - α) / α) * ((B - 1) / (-1 - α) ^ 2) = (A - Xi) / (α * (α + 1)) := by
  subst h
  field_simp <;> ring

theorem half_res {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (1 / (-a / 2) - 1 / (b / 2)) / 2 = -(1 / b + 1 / a) := by
  field_simp <;> ring

/-- The reciprocal resolvent kernel as (centered resolvent) times (smoothing kernel);
pure algebra, valid for every nonzero pole off the line. -/
theorem kernel_eq {α : ℂ} (hα : α ≠ 0) {x τ : ℝ} (hτ : 0 < τ) (y : ℝ)
    (hzα : ((τ : ℂ) + y * I) - α ≠ 0) :
    General.reciprocalResolventKernel α x τ y =
      (1 / (((τ : ℂ) + y * I) - α) + 1 / α) * ((x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * (((τ : ℂ) + y * I) + 1))) := by
  unfold General.reciprocalResolventKernel General.centeredResolventKernel
  exact alg_kernel hα (vert_ne_zero hτ y) (vert_add_one_ne_zero hτ y) hzα

/-! ## The pole of zeta: resolvent at -it -/

theorem poleAlpha_ne_zero {t : ℝ} (ht : t ≠ 0) : (-((t : ℂ) * I)) ≠ 0 :=
  neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero)

theorem poleAlpha_re (t : ℝ) : (-((t : ℂ) * I)).re = 0 := by
  rw [Complex.neg_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, neg_zero]

theorem poleBeta_re (t : ℝ) : (-1 - (-((t : ℂ) * I))).re = -1 := by
  rw [Complex.sub_re, poleAlpha_re, Complex.neg_re, Complex.one_re, sub_zero]

theorem vert_sub_poleAlpha_ne_zero (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    ((τ : ℂ) + y * I) - (-((t : ℂ) * I)) ≠ 0 :=
  ne_zero_of_re_ne (by rw [Complex.sub_re, vert_re, poleAlpha_re, sub_zero]; exact hτ.ne')

theorem poleKernel_eq {t : ℝ} (ht : t ≠ 0) {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) (y : ℝ) :
    General.reciprocalResolventKernel (-((t : ℂ) * I)) x τ y =
      ((x : ℂ) ^ (-((t : ℂ) * I)) * (-1 - (-((t : ℂ) * I))) / (-((t : ℂ) * I))) *
        General.centeredResolventKernel (-1 - (-((t : ℂ) * I))) x τ (y + t) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hβ : (-1 - (-((t : ℂ) * I))) ≠ 0 := ne_zero_of_re_ne (by rw [poleBeta_re]; norm_num)
  have hw : (τ : ℂ) + ((y + t : ℝ) : ℂ) * I = ((τ : ℂ) + y * I) - (-((t : ℂ) * I)) := by
    push_cast; ring
  have hxz : (x : ℂ) ^ ((τ : ℂ) + y * I) =
      (x : ℂ) ^ (-((t : ℂ) * I)) * (x : ℂ) ^ (((τ : ℂ) + y * I) - (-((t : ℂ) * I))) := by
    rw [← Complex.cpow_add _ _ hx0]; congr 1; ring
  unfold General.reciprocalResolventKernel General.centeredResolventKernel
  rw [hw, hxz]
  exact alg_pole (poleAlpha_ne_zero ht) (vert_ne_zero hτ y) (vert_add_one_ne_zero hτ y)
    (vert_sub_poleAlpha_ne_zero t hτ y) hβ

theorem poleKernel_integrable {t : ℝ} (ht : t ≠ 0) {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    MeasureTheory.Integrable (fun y : ℝ ↦ General.reciprocalResolventKernel (-((t : ℂ) * I)) x τ y) := by
  have hβ : (-1 - (-((t : ℂ) * I))).re < 0 := by rw [poleBeta_re]; norm_num
  have h := ((General.integrable_centeredResolventKernel hβ hτ hx).comp_add_right t).const_mul
    ((x : ℂ) ^ (-((t : ℂ) * I)) * (-1 - (-((t : ℂ) * I))) / (-((t : ℂ) * I)))
  exact h.congr (Filter.Eventually.of_forall (fun y ↦ (poleKernel_eq ht hx hτ y).symm))

theorem poleKernel_integral {t : ℝ} (ht : t ≠ 0) {x τ : ℝ} (hx : 1 < x) (hτ : 0 < τ) :
    (2 * Real.pi)⁻¹ • (∫ y : ℝ, General.reciprocalResolventKernel (-((t : ℂ) * I)) x τ y) =
      ((x : ℂ) ^ (-((t : ℂ) * I)) - (x : ℂ)⁻¹) / ((-((t : ℂ) * I)) * ((-((t : ℂ) * I)) + 1)) := by
  have hx0' : 0 < x := zero_lt_one.trans hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0'.ne'
  have hβ : (-1 - (-((t : ℂ) * I))).re < 0 := by rw [poleBeta_re]; norm_num
  have hβ0 : (-1 - (-((t : ℂ) * I))) ≠ 0 := ne_zero_of_re_ne (by rw [poleBeta_re]; norm_num)
  have hα1 : (-((t : ℂ) * I)) + 1 ≠ 0 :=
    ne_zero_of_re_ne (by rw [Complex.add_re, poleAlpha_re, Complex.one_re]; norm_num)
  have he : (∫ y : ℝ, General.reciprocalResolventKernel (-((t : ℂ) * I)) x τ y) =
      ((x : ℂ) ^ (-((t : ℂ) * I)) * (-1 - (-((t : ℂ) * I))) / (-((t : ℂ) * I))) *
        ∫ y : ℝ, General.centeredResolventKernel (-1 - (-((t : ℂ) * I))) x τ y := by
    calc (∫ y : ℝ, General.reciprocalResolventKernel (-((t : ℂ) * I)) x τ y)
        = ∫ y : ℝ, ((x : ℂ) ^ (-((t : ℂ) * I)) * (-1 - (-((t : ℂ) * I))) / (-((t : ℂ) * I))) *
            General.centeredResolventKernel (-1 - (-((t : ℂ) * I))) x τ (y + t) :=
          MeasureTheory.integral_congr_ae
            (Filter.Eventually.of_forall (fun y ↦ poleKernel_eq ht hx0' hτ y))
      _ = ((x : ℂ) ^ (-((t : ℂ) * I)) * (-1 - (-((t : ℂ) * I))) / (-((t : ℂ) * I))) *
            ∫ y : ℝ, General.centeredResolventKernel (-1 - (-((t : ℂ) * I))) x τ (y + t) :=
          MeasureTheory.integral_const_mul _ _
      _ = _ := by
          rw [MeasureTheory.integral_add_right_eq_self
            (fun y : ℝ ↦ General.centeredResolventKernel (-1 - (-((t : ℂ) * I))) x τ y) t]
  have hxx : (x : ℂ) ^ (-((t : ℂ) * I)) * (x : ℂ) ^ (-1 - (-((t : ℂ) * I))) = (x : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ hx0, show (-((t : ℂ) * I)) + (-1 - (-((t : ℂ) * I))) = -1 by ring,
      Complex.cpow_neg_one]
  rw [he, ← mul_smul_comm, General.integral_centeredResolventKernel_eq hβ hτ hx]
  exact alg_res (poleAlpha_ne_zero ht) hβ0 hα1 hxx

/-! ## Gamma poles -/

theorem gammaPole_re (t : ℝ) (n : ℕ) :
    (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n).re = -(3 + 2 * (n : ℝ)) := by
  simp only [PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole, Complex.neg_re, Complex.add_re, Complex.one_re,
    Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
    mul_one, add_zero]
  ring

theorem gammaPole_ne_zero (t : ℝ) (n : ℕ) : PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n ≠ 0 :=
  ne_zero_of_re_ne (by
    rw [gammaPole_re]
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    intro h; linarith)

theorem vert_sub_gammaPole_ne_zero (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (y : ℝ) (n : ℕ) :
    ((τ : ℂ) + y * I) - PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n ≠ 0 :=
  ne_zero_of_re_ne (by
    rw [Complex.sub_re, vert_re, gammaPole_re]
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    intro h; linarith)

theorem digamma_half_sub_eq_gammaPoleSeries (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (y : ℝ) :
    (Complex.digamma (((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)) / 2 + 1) - Complex.digamma ((1 + (t : ℂ) * I) / 2 + 1)) / 2 =
      -(∑' n : ℕ, (1 / (((τ : ℂ) + y * I) - PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1 / (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n))) := by
  have hS : 0 < (((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)) / 2 + 1).re := by
    rw [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.add_re, s0_re, vert_re]
    linarith
  have hT : 0 < ((1 + (t : ℂ) * I) / 2 + 1).re := by
    rw [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, s0_re]
    norm_num
  rw [PseudoPrime.AnalyticNumberTheory.Gamma.digamma_sub_eq_resolventSeries hS hT, ← tsum_div_const, ← tsum_neg]
  apply tsum_congr
  intro n
  have e1 : (1 + (t : ℂ) * I) / 2 + 1 + (n : ℂ) = -(PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) / 2 := by
    unfold PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole; ring
  have e2 : ((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)) / 2 + 1 + (n : ℂ) = (((τ : ℂ) + y * I) - PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) / 2 := by
    unfold PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole; ring
  rw [e1, e2]
  exact half_res (gammaPole_ne_zero t n) (vert_sub_gammaPole_ne_zero t hτ y n)

/-! ## Zeros -/

theorem zeroPole_re (hRH : RiemannHypothesis) (t : ℝ) (ρ : Zero) :
    ((ρ : ℂ) - (1 + (t : ℂ) * I)).re = -(1 / 2) := by
  rw [Complex.sub_re, s0_re, zero_re hRH ρ]; norm_num

theorem zeroPole_ne_zero (hRH : RiemannHypothesis) (t : ℝ) (ρ : Zero) :
    (ρ : ℂ) - (1 + (t : ℂ) * I) ≠ 0 :=
  ne_zero_of_re_ne (by rw [zeroPole_re hRH]; norm_num)

theorem vert_sub_zeroPole_ne_zero (hRH : RiemannHypothesis) (t : ℝ) {τ : ℝ} (hτ : 0 < τ) (y : ℝ)
    (ρ : Zero) : ((τ : ℂ) + y * I) - ((ρ : ℂ) - (1 + (t : ℂ) * I)) ≠ 0 :=
  ne_zero_of_re_ne (by
    rw [Complex.sub_re, vert_re, zeroPole_re hRH]
    intro h; linarith)

/-! ## Pointwise decomposition of the integrand -/

theorem integrand_decomp (hRH : RiemannHypothesis) {t : ℝ} (ht : t ≠ 0) (x : ℝ) {τ : ℝ}
    (hτ : 0 < τ) (y : ℝ) :
    -logDeriv riemannZeta ((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)) * (x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * (((τ : ℂ) + y * I) + 1)) =
      -logDeriv riemannZeta (1 + (t : ℂ) * I) * ((x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * (((τ : ℂ) + y * I) + 1))) +
          General.reciprocalResolventKernel (-((t : ℂ) * I)) x τ y -
        (∑' n : ℕ, General.reciprocalResolventKernel (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) x τ y) -
        ∑' ρ : Zero,
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
            General.reciprocalResolventKernel ((ρ : ℂ) - (1 + (t : ℂ) * I)) x τ y := by
  have hzre : ((τ : ℂ) + y * I).re = τ := vert_re τ y
  have hs0 := s0_re t
  have hsre : ((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)).re = 1 + τ := by rw [Complex.add_re, hs0, hzre]
  have hne : (1 + (t : ℂ) * I) + ((τ : ℂ) + y * I) ≠ 1 := fun h ↦ by
    have h2 := congrArg Complex.re h
    rw [hsre, Complex.one_re] at h2
    linarith
  have hX := logDeriv_eq_pole_gamma_zeta_of_regular (s := (1 + (t : ℂ) * I) + ((τ : ℂ) + y * I))
    (by rw [hsre]; linarith) hne (riemannZeta_ne_zero_of_one_le_re (by rw [hsre]; linarith))
  have hX0 := logDeriv_eq_pole_gamma_zeta_of_regular (s := (1 + (t : ℂ) * I))
    (by rw [hs0]; norm_num) (s0_ne_one ht) (riemannZeta_ne_zero_of_one_le_re (by rw [hs0]))
  have hξ := logDeriv_sub_eq_zeroSubtypeSeries_RH hRH (s := (1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)) (t := (1 + (t : ℂ) * I))
    (by rw [hsre]; linarith) (by rw [hs0]; norm_num)
  have hΓ := digamma_half_sub_eq_gammaPoleSeries t hτ y
  have hP := kernel_eq (poleAlpha_ne_zero ht) (x := x) hτ y (vert_sub_poleAlpha_ne_zero t hτ y)
  have hG : (∑' n : ℕ, General.reciprocalResolventKernel (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) x τ y) =
      (∑' n : ℕ, (1 / (((τ : ℂ) + y * I) - PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) + 1 / (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n))) * ((x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * (((τ : ℂ) + y * I) + 1))) := by
    rw [← tsum_mul_right]
    exact tsum_congr (fun n ↦ kernel_eq (gammaPole_ne_zero t n) hτ y
      (vert_sub_gammaPole_ne_zero t hτ y n))
  have hZs : (∑' ρ : Zero,
        (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
          General.reciprocalResolventKernel ((ρ : ℂ) - (1 + (t : ℂ) * I)) x τ y) =
      (logDeriv riemannXi ((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)) - logDeriv riemannXi (1 + (t : ℂ) * I)) * ((x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * (((τ : ℂ) + y * I) + 1))) := by
    rw [hξ, ← tsum_mul_right]
    apply tsum_congr
    intro ρ
    rw [kernel_eq (zeroPole_ne_zero hRH t ρ) hτ y (vert_sub_zeroPole_ne_zero hRH t hτ y ρ)]
    have e1 : ((τ : ℂ) + y * I) - ((ρ : ℂ) - (1 + (t : ℂ) * I)) = (1 + (t : ℂ) * I) + ((τ : ℂ) + y * I) - (ρ : ℂ) := by ring
    have e2 : (1 : ℂ) / ((ρ : ℂ) - (1 + (t : ℂ) * I)) = -(1 / ((1 + (t : ℂ) * I) - (ρ : ℂ))) := by
      rw [← neg_sub (1 + (t : ℂ) * I) (ρ : ℂ), div_neg]
    rw [e1, e2]
    ring
  rw [hP, hG, hZs, mul_div_assoc]
  linear_combination ((x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * (((τ : ℂ) + y * I) + 1))) * (hX - hX0 + hΓ)

/-! ## The exact formula -/

/-- Exact reciprocal formula at s0 = 1 + it: the twisted smoothed sum equals the sum of the
"residues" (endpoint, zeta pole, trivial zeros, nontrivial zeros). -/
theorem recSum_eq_residues (hRH : RiemannHypothesis) {t : ℝ} (ht : t ≠ 0) {x : ℝ} (hx : 1 < x) :
    recSum t x =
      -logDeriv riemannZeta (1 + (t : ℂ) * I) * (1 - (x : ℂ)⁻¹) +
          ((x : ℂ) ^ (-((t : ℂ) * I)) - (x : ℂ)⁻¹) / ((-((t : ℂ) * I)) * ((-((t : ℂ) * I)) + 1)) -
        (∑' n : ℕ, PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaResidue (2 + (t : ℂ) * I) n x) -
        ∑' ρ : Zero,
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
            (((x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I)) - (x : ℂ)⁻¹) /
              (((ρ : ℂ) - (1 + (t : ℂ) * I)) * (((ρ : ℂ) - (1 + (t : ℂ) * I)) + 1))) := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, 0 < τ := ⟨1, one_pos⟩
  have hx0 : 0 < x := zero_lt_one.trans hx
  obtain ⟨hA, hAI⟩ := General.reciprocalMellin_integrable_and_integral hτ hx
  have hA' := hA.const_mul (-logDeriv riemannZeta (1 + (t : ℂ) * I))
  have hP := poleKernel_integrable ht hx0 hτ
  have hPI := poleKernel_integral ht hx hτ
  have hκ : 0 ≤ (2 + (t : ℂ) * I).re := by
    rw [Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Complex.re_ofNat]
    norm_num
  have hC := PseudoPrime.AnalyticNumberTheory.Gamma.integrable_reciprocalGammaPoleSeries hκ hτ hx0
  have hCI := PseudoPrime.AnalyticNumberTheory.Gamma.integral_tsum_reciprocalGammaPole_eq hκ hτ hx
  have hm := summable_power_mass_at hRH t (p := 3 / 2) (by norm_num)
  have hαre : ∀ ρ : Zero, ((ρ : ℂ) - (1 + (t : ℂ) * I)).re < 0 := fun ρ ↦ by
    rw [zeroPole_re hRH t ρ]; norm_num
  have hαne : ∀ ρ : Zero, (ρ : ℂ) - (1 + (t : ℂ) * I) ≠ -1 := fun ρ h ↦ by
    have h2 := congrArg Complex.re h
    rw [zeroPole_re hRH t ρ, Complex.neg_re, Complex.one_re] at h2
    norm_num at h2
  have hD := General.integrable_tsum_reciprocalResolventKernel
    (fun ρ : Zero ↦ (ρ : ℂ) - (1 + (t : ℂ) * I)) (fun ρ ↦ analyticOrderNatAt riemannXi (ρ : ℂ)) hαre hτ hx0 hm
  have hDI := General.reciprocalResolvent_integral_tsum
    (fun ρ : Zero ↦ (ρ : ℂ) - (1 + (t : ℂ) * I)) (fun ρ ↦ analyticOrderNatAt riemannXi (ρ : ℂ)) hαre hαne hτ
    hx hm
  have he := funext (fun y : ℝ ↦ integrand_decomp hRH ht x hτ y)
  have hAP : MeasureTheory.Integrable (fun y : ℝ ↦
      -logDeriv riemannZeta (1 + (t : ℂ) * I) * ((x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * (((τ : ℂ) + y * I) + 1))) +
        General.reciprocalResolventKernel (-((t : ℂ) * I)) x τ y) := hA'.add hP
  have hAPC : MeasureTheory.Integrable (fun y : ℝ ↦
      -logDeriv riemannZeta (1 + (t : ℂ) * I) * ((x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * (((τ : ℂ) + y * I) + 1))) +
          General.reciprocalResolventKernel (-((t : ℂ) * I)) x τ y -
        (∑' n : ℕ, General.reciprocalResolventKernel (PseudoPrime.AnalyticNumberTheory.Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) x τ y)) := hAP.sub hC
  rw [recSum_eq_integral t hx0 hτ, he,
    MeasureTheory.integral_sub hAPC hD,
    MeasureTheory.integral_sub hAP hC, MeasureTheory.integral_add hA' hP,
    MeasureTheory.integral_const_mul, smul_sub, smul_sub, smul_add, ← mul_smul_comm, hAI, hPI,
    hCI, hDI]

end LittlewoodZetaOne.Parts.CoreRec
