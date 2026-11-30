/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LittlewoodZetaOne.Defs
import PseudoPrime.AnalyticNumberTheory.RiemannZeta.ShiftedMellin
import PseudoPrime.AnalyticNumberTheory.General.LSeriesDecay
import PseudoPrime.AnalyticNumberTheory.General.LogarithmicEndpoints

/-!
# CoreLogA, part 1: shifted zero masses, (Z0), and the Dirichlet series of zeta(s + it)

Direct zeta-specific route to (Z1).
-/

open Complex

namespace LittlewoodZetaOne.Parts.CoreLogA

open PseudoPrime.AnalyticNumberTheory
open PseudoPrime.AnalyticNumberTheory.RiemannXi (riemannXi Zero)

/-- A zero of xi shifted down by it: the zeros of s ↦ xi(s + it). -/
noncomputable def zshift (t : ℝ) (ρ : Zero) : ℂ := (ρ : ℂ) - (t : ℂ) * I

theorem zshift_re (hRH : RiemannHypothesis) (t : ℝ) (ρ : Zero) : (zshift t ρ).re = 1 / 2 := by
  have h := RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH ρ.property
  simp [zshift, h]

theorem norm_sub_one_of_re_half {z : ℂ} (hz : z.re = 1 / 2) : ‖z - 1‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hz]
  ring

theorem half_le_norm_zshift_sub (hRH : RiemannHypothesis) (t : ℝ) {σ : ℝ} (hσ : 1 ≤ σ) (ρ : Zero) :
    (1 / 2 : ℝ) ≤ ‖zshift t ρ - (σ : ℂ)‖ := by
  have hh := Complex.re_le_norm ((σ : ℂ) - zshift t ρ)
  rw [Complex.sub_re, Complex.ofReal_re, zshift_re hRH, norm_sub_rev] at hh
  linarith only [hh, hσ]

theorem zshift_sub_re_neg (hRH : RiemannHypothesis) (t : ℝ) {σ : ℝ} (hσ : 1 ≤ σ) (ρ : Zero) :
    (zshift t ρ - (σ : ℂ)).re < 0 := by
  rw [Complex.sub_re, Complex.ofReal_re, zshift_re hRH]
  linarith only [hσ]

/-- Summability of the shifted power masses Σ m_ρ / |ρ - it - σ|^p, p > 1, σ ≥ 1. -/
theorem summable_zshift_power_mass (hRH : RiemannHypothesis) (t : ℝ) {σ : ℝ} (hσ : 1 ≤ σ) {p : ℝ}
    (hp : 1 < p) :
    Summable
      (fun ρ : Zero ↦ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖zshift t ρ - (σ : ℂ)‖ ^ p) := by
  have hs := RiemannXi.summable_shifted_power_mass_RH hRH hσ hp
  have hδ := half_le_norm_zshift_sub hRH t hσ
  have hc : ∀ ρ : Zero, ‖(ρ : ℂ) - (σ : ℂ)‖ ≤ (1 + 2 * |t|) * ‖zshift t ρ - (σ : ℂ)‖ := by
    intro ρ
    have ht := norm_add_le (zshift t ρ - (σ : ℂ)) ((t : ℂ) * I)
    have he : zshift t ρ - (σ : ℂ) + (t : ℂ) * I = (ρ : ℂ) - (σ : ℂ) := by
      unfold zshift; ring
    rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at ht
    nlinarith only [ht, hδ ρ, abs_nonneg t]
  apply
    Summable.of_nonneg_of_le
      (fun ρ ↦ div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) (fun ρ ↦ ?_)
      (hs.mul_left ((1 + 2 * |t|) ^ p))
  have hd := Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hδ ρ)) p
  have hρσ : 0 < ‖(ρ : ℂ) - (σ : ℂ)‖ :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (RiemannXi.norm_zero_sub_real_ge_half_RH hRH hσ ρ)
  have he := Real.rpow_pos_of_pos hρσ p
  have hcp : ‖(ρ : ℂ) - (σ : ℂ)‖ ^ p ≤ (1 + 2 * |t|) ^ p * ‖zshift t ρ - (σ : ℂ)‖ ^ p := by
    have h := Real.rpow_le_rpow (norm_nonneg _) (hc ρ) (zero_lt_one.trans hp).le
    rwa [Real.mul_rpow (by positivity) (norm_nonneg _)] at h
  change
    (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖zshift t ρ - (σ : ℂ)‖ ^ p ≤
      (1 + 2 * |t|) ^ p *
        ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) - (σ : ℂ)‖ ^ p)
  rw [← mul_div_assoc, div_le_div_iff₀ hd he]
  have hm :=
    mul_le_mul_of_nonneg_left hcp
      (Nat.cast_nonneg (analyticOrderNatAt riemannXi (ρ : ℂ)) : (0 : ℝ) ≤ _)
  calc
    _ ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
        ((1 + 2 * |t|) ^ p * ‖zshift t ρ - (σ : ℂ)‖ ^ p) := hm
    _ = _ := by ring

theorem summable_zshift_sq_mass (hRH : RiemannHypothesis) (t : ℝ) {σ : ℝ} (hσ : 1 ≤ σ) :
    Summable
      (fun ρ : Zero ↦ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖zshift t ρ - (σ : ℂ)‖ ^ 2) := by
  simpa only [Real.rpow_two] using
    summable_zshift_power_mass hRH t hσ (show (1 : ℝ) < 2 by norm_num)

theorem summable_zshift_mass (hRH : RiemannHypothesis) (t : ℝ) :
    Summable (fun ρ : Zero ↦ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖zshift t ρ‖ ^ 2) := by
  have h := summable_zshift_sq_mass hRH t (le_refl (1 : ℝ))
  refine h.congr (fun ρ ↦ ?_)
  rw [Complex.ofReal_one, norm_sub_one_of_re_half (zshift_re hRH t ρ)]

theorem zeroMassAt_eq (hRH : RiemannHypothesis) (t : ℝ) :
    zeroMassAt t =
      ∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖zshift t ρ‖ ^ 2 := by
  unfold zeroMassAt
  apply tsum_congr
  intro ρ
  have h : (1 + (t : ℂ) * I) - (ρ : ℂ) = -(zshift t ρ - 1) := by
    unfold zshift; ring
  rw [h, norm_neg, norm_sub_one_of_re_half (zshift_re hRH t ρ)]

theorem zeroMassAt_nonneg (t : ℝ) : 0 ≤ zeroMassAt t :=
  tsum_nonneg (fun ρ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem re_one_div_of_re_half {w : ℂ} (hw : w.re = 1 / 2) : (1 / w).re = 1 / 2 / ‖w‖ ^ 2 := by
  rw [one_div, Complex.inv_re, hw, Complex.normSq_eq_norm_sq]

/-- Re xi'/xi(1 + it) = Z/2 under RH. -/
theorem re_logDeriv_xi (hRH : RiemannHypothesis) (t : ℝ) :
    (logDeriv riemannXi (1 + (t : ℂ) * I)).re = zeroMassAt t / 2 := by
  have hs0 : (1 + (t : ℂ) * I).re = 1 := by simp
  have hs : 1 / 2 < (1 + (t : ℂ) * I).re := by rw [hs0]; norm_num
  have h1 : 1 / 2 < (1 : ℂ).re := by rw [Complex.one_re]; norm_num
  have hH := RiemannXi.logDeriv_sub_eq_zeroSubtypeSeries_RH hRH hs h1
  have hS : ∀ {s : ℂ}, 1 / 2 < s.re →
      Summable (fun ρ : Zero ↦
        (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))) :=
    fun hs' ↦
      (RiemannXi.summable_genus_terms_of_riemannHypothesis hRH hs').subtype
        (fun z : ℂ ↦ riemannXi z = 0)
  have hf : Summable (fun ρ : Zero ↦
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
        (1 / ((1 + (t : ℂ) * I) - (ρ : ℂ)) - 1 / (1 - (ρ : ℂ)))) :=
    ((hS hs).sub (hS h1)).congr (fun ρ ↦ by ring)
  have hre := Complex.re_tsum hf
  have hterm : ∀ ρ : Zero,
      ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
        (1 / ((1 + (t : ℂ) * I) - (ρ : ℂ)) - 1 / (1 - (ρ : ℂ)))).re =
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖zshift t ρ‖ ^ 2 / 2 -
        (RiemannXi.riemannXiZeroMultiplicity (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 / 2 := by
    intro ρ
    have hρ := RiemannXi.xi_zero_re_eq_half_of_riemannHypothesis hRH ρ.property
    have ha : ((1 + (t : ℂ) * I) - (ρ : ℂ)).re = 1 / 2 := by
      rw [Complex.sub_re, hs0, hρ]; norm_num
    have hb : ((1 : ℂ) - (ρ : ℂ)).re = 1 / 2 := by
      rw [Complex.sub_re, Complex.one_re, hρ]; norm_num
    have hna : ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ = ‖zshift t ρ‖ := by
      have h : (1 + (t : ℂ) * I) - (ρ : ℂ) = -(zshift t ρ - 1) := by
        unfold zshift; ring
      rw [h, norm_neg, norm_sub_one_of_re_half (zshift_re hRH t ρ)]
    have hnb : ‖(1 : ℂ) - (ρ : ℂ)‖ = ‖(ρ : ℂ)‖ := by
      rw [norm_sub_rev, norm_sub_one_of_re_half hρ]
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.sub_re,
      re_one_div_of_re_half ha, re_one_div_of_re_half hb, hna, hnb]
    unfold RiemannXi.riemannXiZeroMultiplicity
    ring
  simp_rw [hterm] at hre
  have hA := (summable_zshift_mass hRH t).div_const 2
  have hB := (RiemannXi.summable_inverse_square_mass_RH hRH).div_const 2
  rw [hA.tsum_sub hB, tsum_div_const, tsum_div_const, ← zeroMassAt_eq hRH,
    RiemannXi.tsum_zeroInvSq_eq_two_mass_RH hRH] at hre
  have h10 := RiemannXi.centeredLogDeriv_one_eq_tsum_invNormSq_RH hRH
  rw [RiemannXi.tsum_multiplicityInvSq_eq_two_mass_RH hRH] at h10
  have h1re : (logDeriv riemannXi 1).re = RiemannXi.riemannZeroMass := by
    have h := congrArg Complex.re h10
    have h0 := congrArg Complex.re RiemannXi.logDeriv_riemannXi_one_eq_neg_zero
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at h h0
    linarith only [h, h0]
  have hHre := congrArg Complex.re hH
  rw [Complex.sub_re, hre, h1re] at hHre
  linarith only [hHre]

/-- (Z0): Re zeta'/zeta(1 + it) = Z/2 - G(t) under RH, for t ≠ 0. -/
theorem coreZ0 (hRH : RiemannHypothesis) {t : ℝ} (ht : t ≠ 0) : CoreZ0 t (zeroMassAt t) := by
  unfold CoreZ0
  have hs0 : (1 + (t : ℂ) * I).re = 1 := by simp
  have hn : (1 + (t : ℂ) * I) ≠ 1 := by
    intro h
    have h' := congrArg Complex.im h
    simp at h'
    exact ht h'
  have hz : riemannZeta (1 + (t : ℂ) * I) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hs0])
  have h :=
    RiemannXi.logDeriv_eq_pole_gamma_zeta_of_regular (s := 1 + (t : ℂ) * I)
      (by rw [hs0]; norm_num) hn hz
  have hre := congrArg Complex.re h
  rw [re_logDeriv_xi hRH t] at hre
  have hp : (1 / ((1 + (t : ℂ) * I) - 1)).re = 0 := by
    have h' : (1 + (t : ℂ) * I) - 1 = (t : ℂ) * I := by ring
    rw [h', one_div, Complex.inv_re]
    simp
  have hl : (Complex.log (Real.pi : ℂ) / 2).re = Real.log Real.pi / 2 := by
    rw [Complex.div_ofNat_re, Complex.log_ofReal_re]
  have hg : (Complex.digamma ((1 + (t : ℂ) * I) / 2 + 1) / 2).re =
      (logDeriv Complex.Gamma ((3 + (t : ℂ) * I) / 2)).re / 2 := by
    rw [Complex.div_ofNat_re, Complex.digamma_def,
      show (1 + (t : ℂ) * I) / 2 + 1 = (3 + (t : ℂ) * I) / 2 by ring]
  simp only [Complex.add_re, Complex.sub_re] at hre
  rw [hp, hl, hg] at hre
  unfold gammaTerm
  linarith only [hre]

/-! ## The Dirichlet series of zeta(s + it) -/

/-- The coefficients Λ(n) n^{-it} of -zeta'/zeta(s + it). -/
noncomputable def coef (t : ℝ) (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ) * twist t n

theorem term_mul_twist (c : ℕ → ℂ) (t : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n ↦ c n * twist t n) s n = LSeries.term c (s + (t : ℂ) * I) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_def, LSeries.term_def, if_neg hn, if_neg hn, twist,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]
    ring

theorem coef_zero (t : ℝ) : coef t 0 = 0 := by simp [coef]

theorem coef_one (t : ℝ) : coef t 1 = 0 := by simp [coef]

theorem add_mul_I_re (s : ℂ) (t : ℝ) : (s + (t : ℂ) * I).re = s.re := by simp

theorem LSeriesSummable_coef (t : ℝ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (coef t) s := by
  have h :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (s := s + (t : ℂ) * I)
      (by rw [add_mul_I_re]; exact hs)
  rw [LSeriesSummable] at h ⊢
  rwa [show LSeries.term (coef t) s =
      LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (s + (t : ℂ) * I) from
    funext (term_mul_twist _ t s)]

theorem LSeries_coef (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (coef t) s = -logDeriv riemannZeta (s + (t : ℂ) * I) := by
  have h :=
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (s := s + (t : ℂ) * I)
      (by rw [add_mul_I_re]; exact hs)
  rw [logDeriv_apply, ← neg_div, ← h]
  exact tsum_congr (term_mul_twist _ t s)

theorem abscissa_coef (t : ℝ) : LSeries.abscissaOfAbsConv (coef t) < ⊤ :=
  ((LSeriesSummable_coef t (s := ((2 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; norm_num)).abscissaOfAbsConv_le).trans_lt (EReal.coe_lt_top _)

/-- s ↦ zeta(s + it). -/
noncomputable def zetaShift (t : ℝ) (s : ℂ) : ℂ := riemannZeta (s + (t : ℂ) * I)

theorem logDeriv_zetaShift (t : ℝ) (s : ℂ) :
    logDeriv (zetaShift t) s = logDeriv riemannZeta (s + (t : ℂ) * I) := by
  rw [logDeriv_apply, logDeriv_apply]
  change deriv (fun s : ℂ ↦ riemannZeta (s + (t : ℂ) * I)) s / riemannZeta (s + (t : ℂ) * I) = _
  rw [deriv_comp_add_const]

theorem deriv_logDeriv_zetaShift (t : ℝ) (s : ℂ) :
    deriv (logDeriv (zetaShift t)) s = deriv (logDeriv riemannZeta) (s + (t : ℂ) * I) := by
  have h : logDeriv (zetaShift t) = fun s ↦ logDeriv riemannZeta (s + (t : ℂ) * I) :=
    funext (logDeriv_zetaShift t)
  rw [h, deriv_comp_add_const]

theorem add_mul_I_ne_one {t : ℝ} (ht : t ≠ 0) (s : ℂ) (hs : s.im = 0) : s + (t : ℂ) * I ≠ 1 := by
  intro h
  have h' := congrArg Complex.im h
  simp [hs] at h'
  exact ht h'

theorem analyticAt_zetaShift {t : ℝ} (ht : t ≠ 0) (σ : ℝ) : AnalyticAt ℂ (zetaShift t) (σ : ℂ) := by
  have h : AnalyticAt ℂ riemannZeta ((σ : ℂ) + (t : ℂ) * I) :=
    analyticOn_riemannZeta _ (add_mul_I_ne_one ht _ (Complex.ofReal_im σ))
  have h2 : AnalyticAt ℂ (fun s : ℂ ↦ s + (t : ℂ) * I) (σ : ℂ) := analyticAt_id.add analyticAt_const
  exact AnalyticAt.comp (g := riemannZeta) (f := fun s : ℂ ↦ s + (t : ℂ) * I) h h2

theorem zetaShift_ne_zero (t : ℝ) {σ : ℝ} (hσ : 1 ≤ σ) : zetaShift t (σ : ℂ) ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re (by rw [add_mul_I_re, Complex.ofReal_re]; exact hσ)

theorem analyticAt_logDeriv_zetaShift {t : ℝ} (ht : t ≠ 0) {σ : ℝ} (hσ : 1 ≤ σ) :
    AnalyticAt ℂ (logDeriv (zetaShift t)) (σ : ℂ) :=
  (analyticAt_zetaShift ht σ).deriv.div (analyticAt_zetaShift ht σ) (zetaShift_ne_zero t hσ)

theorem tendsto_zetaShift (t : ℝ) :
    Filter.Tendsto (fun σ : ℝ ↦ zetaShift t (σ : ℂ)) Filter.atTop (nhds 1) := by
  let b : ℕ → ℂ := fun n ↦ (1 : ℕ → ℂ) n * twist t n
  have hb : ∀ {s : ℂ}, 1 < s.re → LSeriesSummable b s := by
    intro s hs
    have h : LSeriesSummable (1 : ℕ → ℂ) (s + (t : ℂ) * I) :=
      LSeriesSummable_one_iff.mpr (by rw [add_mul_I_re]; exact hs)
    rw [LSeriesSummable] at h ⊢
    rwa [show LSeries.term b s = LSeries.term (1 : ℕ → ℂ) (s + (t : ℂ) * I) from
      funext (term_mul_twist _ t s)]
  have ha : LSeries.abscissaOfAbsConv b < ⊤ :=
    ((hb (s := ((2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; norm_num)).abscissaOfAbsConv_le).trans_lt
      (EReal.coe_lt_top _)
  have ht := LSeries.tendsto_atTop ha
  have hb1 : b 1 = 1 := by simp [b, twist]
  rw [hb1] at ht
  apply ht.congr'
  filter_upwards [Filter.Ioi_mem_atTop (1 : ℝ)] with σ hσ
  rw [zetaShift,
    ← LSeries_one_eq_riemannZeta (s := (σ : ℂ) + (t : ℂ) * I)
      (by rw [add_mul_I_re, Complex.ofReal_re]; exact hσ)]
  exact tsum_congr (term_mul_twist _ t σ)

theorem logDeriv_zetaShift_eq_neg_LSeries (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    logDeriv (zetaShift t) s = -LSeries (coef t) s := by
  rw [logDeriv_zetaShift, LSeries_coef t hs, neg_neg]

theorem tendsto_logDeriv_zetaShift (t : ℝ) :
    Filter.Tendsto (fun σ : ℝ ↦ logDeriv (zetaShift t) (σ : ℂ)) Filter.atTop (nhds 0) := by
  have ht := (LSeries.tendsto_atTop (abscissa_coef t)).neg
  rw [coef_one, neg_zero] at ht
  apply ht.congr'
  filter_upwards [Filter.Ioi_mem_atTop (1 : ℝ)] with σ hσ
  exact (logDeriv_zetaShift_eq_neg_LSeries t (by rw [Complex.ofReal_re]; exact hσ)).symm

theorem isBigO_logDeriv_zetaShift (t : ℝ) :
    Asymptotics.IsBigO Filter.atTop (fun σ : ℝ ↦ logDeriv (zetaShift t) (σ : ℂ))
      (fun σ : ℝ ↦ (2 : ℂ) ^ (-(σ : ℂ))) := by
  have ho :=
    (General.isBigO_LSeries_of_zero_one (coef t) (coef_zero t) (coef_one t)
      (abscissa_coef t)).neg_left
  apply ho.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.Ioi_mem_atTop (1 : ℝ)] with σ hσ
  exact (logDeriv_zetaShift_eq_neg_LSeries t (by rw [Complex.ofReal_re]; exact hσ)).symm

theorem deriv_logDeriv_zetaShift_eq (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    deriv (logDeriv (zetaShift t)) s = LSeries (LSeries.logMul (coef t)) s := by
  have he : logDeriv (zetaShift t) =ᶠ[nhds s] -LSeries (coef t) := by
    filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hs)] with z
      hz
    exact logDeriv_zetaShift_eq_neg_LSeries t hz
  have ha : LSeries.abscissaOfAbsConv (coef t) < s.re :=
    ((LSeriesSummable_coef t (s := (((1 + s.re) / 2 : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; linarith only [hs])).abscissaOfAbsConv_le).trans_lt
        (by rw [Complex.ofReal_re]; exact EReal.coe_lt_coe_iff.mpr (by linarith only [hs]))
  rw [he.deriv_eq, (LSeries_hasDerivAt ha).neg.deriv, neg_neg]

theorem isBigO_deriv_logDeriv_zetaShift (t : ℝ) :
    Asymptotics.IsBigO Filter.atTop (fun σ : ℝ ↦ deriv (logDeriv (zetaShift t)) (σ : ℂ))
      (fun σ : ℝ ↦ (2 : ℂ) ^ (-(σ : ℂ))) := by
  have ha : LSeries.abscissaOfAbsConv (LSeries.logMul (coef t)) < ⊤ := by
    rw [LSeries.abscissaOfAbsConv_logMul]
    exact abscissa_coef t
  have ho :=
    General.isBigO_LSeries_of_zero_one (LSeries.logMul (coef t))
      (by simp only [LSeries.logMul, Nat.cast_zero, Complex.log_zero, zero_mul])
      (by simp only [LSeries.logMul, Nat.cast_one, Complex.log_one, zero_mul]) ha
  apply ho.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.Ioi_mem_atTop (1 : ℝ)] with σ hσ
  exact (deriv_logDeriv_zetaShift_eq t (by rw [Complex.ofReal_re]; exact hσ)).symm

theorem integrableOn_logDeriv_zetaShift {t : ℝ} (ht : t ≠ 0) :
    MeasureTheory.IntegrableOn (fun σ : ℝ ↦ logDeriv (zetaShift t) (σ : ℂ)) (Set.Ioi 1) := by
  apply General.integrableOn_of_isBigO_two_neg_cpow _ (isBigO_logDeriv_zetaShift t)
  intro σ hσ
  exact
    ((analyticAt_logDeriv_zetaShift ht hσ).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt

theorem integrableOn_deriv_logDeriv_zetaShift {t : ℝ} (ht : t ≠ 0) :
    MeasureTheory.IntegrableOn (fun σ : ℝ ↦ deriv (logDeriv (zetaShift t)) (σ : ℂ))
      (Set.Ioi 1) := by
  apply General.integrableOn_of_isBigO_two_neg_cpow _ (isBigO_deriv_logDeriv_zetaShift t)
  intro σ hσ
  exact
    ((analyticAt_logDeriv_zetaShift ht hσ).deriv.continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt

end LittlewoodZetaOne.Parts.CoreLogA
