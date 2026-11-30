/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are copied or adapted from mizar/PseudoPrimeLean
(https://github.com/mizar/PseudoPrimeLean, commit c6794791eec24f296a3cead936ecf190d997565a),
Copyright (c) 2026 Mizar, Apache License 2.0; source files:
  PseudoPrime/AnalyticNumberTheory/RiemannZeta/ShiftedMellin.lean
  PseudoPrime/AnalyticNumberTheory/RiemannXi/LogDerivZeta.lean
(vendored in this repository). Changes made by Touko Ursin on 2026-11-30:
the real point `σ` is replaced by `σ + it`; the zeros are shifted by `-it`, the gamma poles
use the shift `2 + it`, and the pole of `ζ` is added.
-/
import LittlewoodZetaOne.Parts.CoreLogA.Basic
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ShiftedMellin
import PseudoPrime.AnalyticNumberTheory.General.ShiftedZeroBounds

/-!
# CoreLogA, part 2: the shifted explicit formula at sigma + it, sigma > 1

Adapted from PseudoPrime/AnalyticNumberTheory/RiemannZeta/ShiftedMellin.lean and
PseudoPrime/AnalyticNumberTheory/RiemannXi/LogDerivZeta.lean (mizar/PseudoPrimeLean, Apache-2.0):
the real point sigma is replaced by sigma + it; the zeros are shifted by -it, the gamma poles use
the shift kappa = 2 + it, and the pole of zeta sits at 1 - it - sigma.
-/

open Complex

namespace LittlewoodZetaOne.Parts.CoreLogA

open PseudoPrime.AnalyticNumberTheory
open PseudoPrime.AnalyticNumberTheory.RiemannXi (riemannXi Zero)

theorem s1_re (σ t : ℝ) : ((σ : ℂ) + (t : ℂ) * I).re = σ := by simp

theorem s1_add_re (σ t : ℝ) (z : ℂ) : ((σ : ℂ) + (t : ℂ) * I + z).re = σ + z.re := by simp

theorem kappa_re (t : ℝ) : (2 + (t : ℂ) * I).re = 2 := by simp

theorem kappa_re_nonneg (t : ℝ) : 0 ≤ (2 + (t : ℂ) * I).re := by rw [kappa_re]; norm_num

theorem vert_re (τ y : ℝ) : ((τ : ℂ) + (y : ℂ) * I).re = τ := by simp

theorem beta_re_neg (t : ℝ) {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) :
    (-((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ))).re < 0 := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have h : (-((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ))).re = -(σ + 2 + 2 * (n : ℝ)) := by
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, mul_one, sub_self, add_zero]
  rw [h]
  linarith only [hσ, hn]

theorem pole_re_neg (t : ℝ) {σ : ℝ} (hσ : 1 < σ) : (1 - ((σ : ℂ) + (t : ℂ) * I)).re < 0 := by
  rw [Complex.sub_re, Complex.one_re, s1_re]
  linarith only [hσ]

/-- The pointwise partial-fraction expansion of the centered logarithmic derivative of zeta
at sigma + it: shifted zeros, the pole, and the gamma poles. -/
theorem logDeriv_zeta_shift_sub (hRH : RiemannHypothesis) (t : ℝ) {σ : ℝ} (hσ : 1 < σ) {z : ℂ}
    (hz : 1 < σ + z.re) :
    logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I + z) - logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) =
      (∑' ρ : Zero,
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
            (1 / (z - (zshift t ρ - (σ : ℂ))) + 1 / (zshift t ρ - (σ : ℂ)))) -
        (1 / ((σ : ℂ) + (t : ℂ) * I + z - 1) - 1 / ((σ : ℂ) + (t : ℂ) * I - 1)) -
        (-(∑' n : ℕ,
            (1 / (z - (-((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ)))) +
              1 / (-((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ)))))) := by
  have hs : 1 < ((σ : ℂ) + (t : ℂ) * I + z).re := by rw [s1_add_re]; exact hz
  have ht' : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by rw [s1_re]; exact hσ
  have hξ :
      logDeriv riemannXi ((σ : ℂ) + (t : ℂ) * I + z) - logDeriv riemannXi ((σ : ℂ) + (t : ℂ) * I) =
        ∑' ρ : Zero,
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
            (1 / (z - (zshift t ρ - (σ : ℂ))) + 1 / (zshift t ρ - (σ : ℂ))) := by
    rw [RiemannXi.logDeriv_sub_eq_zeroSubtypeSeries_RH hRH (by linarith only [hs])
      (by linarith only [ht'])]
    apply tsum_congr
    intro ρ
    have e1 : (σ : ℂ) + (t : ℂ) * I + z - (ρ : ℂ) = z - (zshift t ρ - (σ : ℂ)) := by
      unfold zshift; ring
    have e2 : (σ : ℂ) + (t : ℂ) * I - (ρ : ℂ) = -(zshift t ρ - (σ : ℂ)) := by
      unfold zshift; ring
    rw [e1, e2]
    simp only [one_div, inv_neg, sub_neg_eq_add]
  have hγ :
      (Complex.digamma (((σ : ℂ) + (t : ℂ) * I + z) / 2 + 1) -
            Complex.digamma (((σ : ℂ) + (t : ℂ) * I) / 2 + 1)) / 2 =
        -(∑' n : ℕ,
            (1 / (z - (-((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ)))) +
              1 / (-((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ))))) := by
    have hsp : 0 < (((σ : ℂ) + (t : ℂ) * I + z) / 2 + 1).re := by
      rw [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
      linarith only [hs]
    have htp : 0 < (((σ : ℂ) + (t : ℂ) * I) / 2 + 1).re := by
      rw [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
      linarith only [ht']
    rw [Gamma.digamma_sub_eq_resolventSeries hsp htp, ← tsum_div_const, ← tsum_neg]
    apply tsum_congr
    intro n
    have hs0 : 0 < ((σ : ℂ) + z).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      linarith only [hz]
    have hσ0 : 0 < (σ : ℂ).re := by
      rw [Complex.ofReal_re]
      linarith only [hσ]
    have e1 : ((σ : ℂ) + (t : ℂ) * I + z) / 2 + 1 = ((σ : ℂ) + z + (2 + (t : ℂ) * I)) / 2 := by ring
    have e2 : ((σ : ℂ) + (t : ℂ) * I) / 2 + 1 = ((σ : ℂ) + (2 + (t : ℂ) * I)) / 2 := by ring
    have e3 : z - -((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ)) =
        (σ : ℂ) + z + (2 + (t : ℂ) * I) + 2 * (n : ℂ) := by ring
    have h1 := Gamma.halfArgument_resolvent_eq hs0 (kappa_re_nonneg t) n
    have h2 := Gamma.halfArgument_resolvent_eq hσ0 (kappa_re_nonneg t) n
    rw [sub_div, e1, e2, h1, h2, e3]
    simp only [one_div, inv_neg]
    ring
  rw [RiemannXi.logDeriv_zeta_sub_eq_xi_sub_pole_sub_gamma hs ht', hξ, hγ]

/-- The centered Mellin integral of -zeta'/zeta at sigma + it: integrability and value. -/
theorem centered_integrable_and_integral (hRH : RiemannHypothesis) (t : ℝ) {σ τ x : ℝ}
    (hσ : 1 < σ) (hτ : 0 < τ) (hx : 1 < x) :
    MeasureTheory.Integrable
        (fun y : ℝ ↦
          -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I + ((τ : ℂ) + y * I)) -
                logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)) *
              (x : ℂ) ^ ((τ : ℂ) + y * I) /
            ((τ : ℂ) + y * I) ^ 2) ∧
      (2 * Real.pi)⁻¹ •
          (∫ y : ℝ,
            -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I + ((τ : ℂ) + y * I)) -
                  logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)) *
                (x : ℂ) ^ ((τ : ℂ) + y * I) /
              ((τ : ℂ) + y * I) ^ 2) =
        ((x : ℂ) ^ (1 - ((σ : ℂ) + (t : ℂ) * I)) - 1) / (1 - ((σ : ℂ) + (t : ℂ) * I)) ^ 2 -
          (∑' ρ : Zero,
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
              (((x : ℂ) ^ (zshift t ρ - (σ : ℂ)) - 1) / (zshift t ρ - (σ : ℂ)) ^ 2)) -
          (General.gammaShiftSum x (2 + (t : ℂ) * I) σ -
            ∑' n : ℕ, 1 / ((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ)) ^ 2) := by
  let P := General.centeredResolventKernel (1 - ((σ : ℂ) + (t : ℂ) * I)) x τ
  let Z := fun y : ℝ ↦
    ∑' ρ : Zero,
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
        General.centeredResolventKernel (zshift t ρ - (σ : ℂ)) x τ y
  let G := fun y : ℝ ↦
    ∑' n : ℕ,
      General.centeredResolventKernel (-((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ))) x τ y
  have haP := pole_re_neg t hσ
  have haZ : ∀ ρ : Zero, (zshift t ρ - (σ : ℂ)).re < 0 := zshift_sub_re_neg hRH t hσ.le
  have haG := beta_re_neg t hσ.le
  have hm32 :
      Summable
        (fun ρ : Zero ↦
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖zshift t ρ - (σ : ℂ)‖ ^ (3 / 2 : ℝ)) :=
    summable_zshift_power_mass hRH t hσ.le (show (1 : ℝ) < 3 / 2 by norm_num only)
  have hP : MeasureTheory.Integrable P :=
    General.integrable_centeredResolventKernel haP hτ (zero_lt_one.trans hx)
  have hZ : MeasureTheory.Integrable Z :=
    General.integrable_tsum_centeredResolventKernel (fun ρ : Zero ↦ zshift t ρ - (σ : ℂ))
      (fun ρ : Zero ↦ analyticOrderNatAt riemannXi (ρ : ℂ)) haZ hτ (zero_lt_one.trans hx) hm32
  have hG : MeasureTheory.Integrable G := by
    have h :=
      General.integrable_tsum_centeredResolventKernel
        (fun n : ℕ ↦ -((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ))) (fun _ ↦ 1) haG hτ
        (zero_lt_one.trans hx)
        (by
          simpa only [Nat.cast_one] using
            Gamma.summable_gammaPole_power_mass (kappa_re_nonneg t) hσ.le
              (show (1 : ℝ) < 3 / 2 by norm_num only))
    simpa only [Nat.cast_one, one_mul] using h
  have he :
    ∀ y : ℝ,
      -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I + ((τ : ℂ) + y * I)) -
              logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)) *
            (x : ℂ) ^ ((τ : ℂ) + y * I) /
          ((τ : ℂ) + y * I) ^ 2 =
        P y - Z y - G y := by
    intro y
    have hz : 1 < σ + ((τ : ℂ) + y * I).re := by
      rw [vert_re]
      linarith only [hσ, hτ]
    change
      _ =
        General.centeredResolventKernel (1 - ((σ : ℂ) + (t : ℂ) * I)) x τ y -
          (∑' ρ : Zero,
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
              General.centeredResolventKernel (zshift t ρ - (σ : ℂ)) x τ y) -
          (∑' n : ℕ,
            General.centeredResolventKernel (-((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ))) x τ y)
    have hGk :=
      General.tsum_centeredResolventKernel_eq_difference
        (fun n : ℕ ↦ -((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ))) (fun _ ↦ 1) haG hτ (x := x) y
    simp only [Nat.cast_one, one_mul] at hGk
    rw [logDeriv_zeta_shift_sub hRH t hσ hz,
      General.tsum_centeredResolventKernel_eq_difference (fun ρ : Zero ↦ zshift t ρ - (σ : ℂ))
        (fun ρ : Zero ↦ analyticOrderNatAt riemannXi (ρ : ℂ)) haZ hτ,
      hGk, General.centeredResolventKernel_eq_difference haP hτ]
    rw [show (τ : ℂ) + y * I - (1 - ((σ : ℂ) + (t : ℂ) * I)) =
          (σ : ℂ) + (t : ℂ) * I + ((τ : ℂ) + y * I) - 1 by ring,
      show 1 - ((σ : ℂ) + (t : ℂ) * I) = -((σ : ℂ) + (t : ℂ) * I - 1) by ring]
    simp only [one_div, inv_neg]
    ring
  refine ⟨((hP.sub hZ).sub hG).congr (Filter.Eventually.of_forall (fun y ↦ (he y).symm)), ?_⟩
  simp_rw [he]
  rw [MeasureTheory.integral_sub (f := fun y ↦ P y - Z y) (g := G) (hP.sub hZ) hG,
    MeasureTheory.integral_sub (f := P) (g := Z) hP hZ, smul_sub, smul_sub]
  dsimp only [P, Z, G]
  rw [General.integral_centeredResolventKernel_eq haP hτ hx,
    General.centeredResolvent_integral_tsum (fun ρ : Zero ↦ zshift t ρ - (σ : ℂ))
      (fun ρ : Zero ↦ analyticOrderNatAt riemannXi (ρ : ℂ)) haZ hτ hx hm32,
    Gamma.normalized_integral_gammaPoleResolvent_eq (kappa_re_nonneg t) hσ.le hτ hx]

/-- The derivative of zeta'/zeta at sigma + it as the sum of the three inverse-square series. -/
theorem deriv_logDeriv_zeta_shift (hRH : RiemannHypothesis) (t : ℝ) {σ : ℝ} (hσ : 1 < σ) :
    deriv (logDeriv riemannZeta) ((σ : ℂ) + (t : ℂ) * I) =
      (∑' ρ : Zero, -(analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) / (zshift t ρ - (σ : ℂ)) ^ 2) +
          1 / ((σ : ℂ) + (t : ℂ) * I - 1) ^ 2 -
        ∑' n : ℕ, 1 / ((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ)) ^ 2 := by
  have hs : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by rw [s1_re]; exact hσ
  have hn : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun he ↦ by
    rw [he, Complex.one_re] at hs
    exact lt_irrefl _ hs
  have hζ := analyticOn_riemannZeta ((σ : ℂ) + (t : ℂ) * I) hn
  have hDζ : AnalyticAt ℂ (logDeriv riemannZeta) ((σ : ℂ) + (t : ℂ) * I) :=
    hζ.deriv.div hζ (riemannZeta_ne_zero_of_one_lt_re hs)
  have ha : HasDerivAt (fun z : ℂ ↦ (σ : ℂ) + (t : ℂ) * I + z) 1 0 :=
    (hasDerivAt_id (0 : ℂ)).const_add ((σ : ℂ) + (t : ℂ) * I)
  have hdz' :
    HasDerivAt (logDeriv riemannZeta) (deriv (logDeriv riemannZeta) ((σ : ℂ) + (t : ℂ) * I))
      ((fun z : ℂ ↦ (σ : ℂ) + (t : ℂ) * I + z) 0) := by
    simpa only [add_zero] using hDζ.differentiableAt.hasDerivAt
  have hdz := (hdz'.comp 0 ha).sub_const (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I))
  simp only [Function.comp_def, mul_one] at hdz
  have hb : HasDerivAt (fun z : ℂ ↦ (σ : ℂ) + (t : ℂ) * I + z - 1) 1 0 := ha.sub_const 1
  have hp :=
    ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).div hb
          (show (σ : ℂ) + (t : ℂ) * I + 0 - 1 ≠ 0 by
            rw [add_zero]; exact sub_ne_zero.mpr hn)).sub_const
      (1 / ((σ : ℂ) + (t : ℂ) * I - 1))
  simp only [add_zero, zero_mul, one_mul, zero_sub] at hp
  have hh :=
    General.hasDerivAt_centeredResolventSum_zero (fun ρ : Zero ↦ zshift t ρ - (σ : ℂ))
      (fun ρ : Zero ↦ analyticOrderNatAt riemannXi (ρ : ℂ)) (half_le_norm_zshift_sub hRH t hσ.le)
      (summable_zshift_sq_mass hRH t hσ.le)
  have hg :=
    Gamma.hasDerivAt_gammaPole_centeredSum_zero (κ := 2 + (t : ℂ) * I) (kappa_re_nonneg t) hσ.le
  have hd := (hh.sub hp).sub hg
  have he :
    (fun z : ℂ ↦
        logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I + z) -
          logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)) =ᶠ[nhds 0]
      (fun z : ℂ ↦
        (∑' ρ : Zero,
            (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
              (1 / (z - (zshift t ρ - (σ : ℂ))) + 1 / (zshift t ρ - (σ : ℂ)))) -
          (1 / ((σ : ℂ) + (t : ℂ) * I + z - 1) - 1 / ((σ : ℂ) + (t : ℂ) * I - 1)) -
          (-(∑' n : ℕ,
              (1 / (z - (-((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ)))) +
                1 / (-((σ : ℂ) + (2 + (t : ℂ) * I) + 2 * (n : ℂ))))))) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
        (show (0 : ℂ) ∈ Metric.ball 0 ((σ - 1) / 2) by
          rw [Metric.mem_ball, dist_self]; linarith only [hσ])] with
      z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hr := Complex.re_le_norm (-z)
    rw [Complex.neg_re, norm_neg] at hr
    exact logDeriv_zeta_shift_sub hRH t hσ (by linarith only [hr, hz, hσ])
  have hc := hdz.unique (hd.congr_of_eventuallyEq he)
  rw [hc]
  ring

/-- The sum over shifted zeros appearing in the shifted formula. -/
noncomputable def zeroSum (t x σ : ℝ) : ℂ :=
  ∑' ρ : Zero,
    -(analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (x : ℂ) ^ (zshift t ρ - (σ : ℂ)) /
      (zshift t ρ - (σ : ℂ)) ^ 2

/-- The shifted explicit formula at sigma + it, sigma > 1, x > 1. -/
theorem shifted_formula (hRH : RiemannHypothesis) (t : ℝ) {σ x : ℝ} (hσ : 1 < σ) (hx : 1 < x) :
    General.logarithmicWeightedSum (General.shiftedLSeriesCoefficient (coef t) σ) x =
      (x : ℂ) ^ (1 - ((σ : ℂ) + (t : ℂ) * I)) / ((σ : ℂ) + (t : ℂ) * I - 1) ^ 2 -
          logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) * (Real.log x : ℂ) -
          deriv (logDeriv riemannZeta) ((σ : ℂ) + (t : ℂ) * I) +
        zeroSum t x σ -
        General.gammaShiftSum x (2 + (t : ℂ) * I) σ := by
  have hτ : (0 : ℝ) < 1 := zero_lt_one
  obtain ⟨hC, hM⟩ := centered_integrable_and_integral hRH t hσ hτ hx
  obtain ⟨hK, hKI⟩ := General.logarithmicMellin_integrable_and_integral hτ hx
  have hO := deriv_logDeriv_zeta_shift hRH t hσ
  have hz :
      Summable
        (fun ρ : Zero ↦
          -(analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (x : ℂ) ^ (zshift t ρ - (σ : ℂ)) /
            (zshift t ρ - (σ : ℂ)) ^ 2) :=
    General.summable_shifted_zero_residues (fun ρ : Zero ↦ zshift t ρ)
      (fun ρ : Zero ↦ analyticOrderNatAt riemannXi (ρ : ℂ)) (zshift_re hRH t) hσ.le
      (zero_lt_one.trans hx) (summable_zshift_mass hRH t)
  have hi :
      Summable
        (fun ρ : Zero ↦
          -(analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) / (zshift t ρ - (σ : ℂ)) ^ 2) := by
    apply Summable.of_norm_bounded (summable_zshift_sq_mass hRH t hσ.le)
    intro ρ
    rw [norm_div, norm_neg, Complex.norm_natCast, norm_pow]
  have hsplit :
      (∑' ρ : Zero,
          (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
            (((x : ℂ) ^ (zshift t ρ - (σ : ℂ)) - 1) / (zshift t ρ - (σ : ℂ)) ^ 2)) =
        (∑' ρ : Zero, -(analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) / (zshift t ρ - (σ : ℂ)) ^ 2) -
          zeroSum t x σ := by
    unfold zeroSum
    rw [← hi.tsum_sub hz]
    exact tsum_congr (fun ρ ↦ by ring)
  have hV :
      (2 * Real.pi)⁻¹ •
          (∫ y : ℝ,
            logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) *
              ((x : ℂ) ^ (((1 : ℝ) : ℂ) + y * I) / (((1 : ℝ) : ℂ) + y * I) ^ 2)) =
        logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) * (Real.log x : ℂ) := by
    rw [MeasureTheory.integral_const_mul, Complex.real_smul]
    rw [Complex.real_smul] at hKI
    rw [← mul_assoc, mul_comm _ (logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)), mul_assoc, hKI]
  have hA :=
    General.logWeightedSum_shifted_integral (coef t) (coef_zero t) σ (zero_lt_one.trans hx) hτ
      (LSeriesSummable_coef t (by rw [Complex.ofReal_re]; linarith only [hσ]))
  have hfun :
      (fun y : ℝ ↦
          LSeries (coef t) (((σ + 1 : ℝ) : ℂ) + y * I) * (x : ℂ) ^ (((1 : ℝ) : ℂ) + y * I) /
            (((1 : ℝ) : ℂ) + y * I) ^ 2) =
        fun y : ℝ ↦
          -(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I + (((1 : ℝ) : ℂ) + y * I)) -
                  logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)) *
                (x : ℂ) ^ (((1 : ℝ) : ℂ) + y * I) /
              (((1 : ℝ) : ℂ) + y * I) ^ 2 -
            logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) *
              ((x : ℂ) ^ (((1 : ℝ) : ℂ) + y * I) / (((1 : ℝ) : ℂ) + y * I) ^ 2) := by
    funext y
    have hs : 1 < (((σ + 1 : ℝ) : ℂ) + y * I).re := by
      rw [vert_re]
      linarith only [hσ]
    rw [LSeries_coef t hs,
      show ((σ + 1 : ℝ) : ℂ) + y * I + (t : ℂ) * I =
        (σ : ℂ) + (t : ℂ) * I + (((1 : ℝ) : ℂ) + y * I) by push_cast; ring]
    ring
  rw [hfun, MeasureTheory.integral_sub hC (hK.const_mul _), smul_sub, hV] at hA
  rw [show 1 - ((σ : ℂ) + (t : ℂ) * I) = -((σ : ℂ) + (t : ℂ) * I - 1) by ring, neg_sq] at hM
  rw [show 1 - ((σ : ℂ) + (t : ℂ) * I) = -((σ : ℂ) + (t : ℂ) * I - 1) by ring]
  linear_combination hA + hM - hsplit + hO

end LittlewoodZetaOne.Parts.CoreLogA
