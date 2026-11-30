/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LittlewoodZetaOne.Defs
import PseudoPrime.AnalyticNumberTheory.RiemannXi.LogDerivGammaFactor
import PseudoPrime.AnalyticNumberTheory.RiemannXi.ZeroMellin

/-!
# Zero mass at s0 = 1 + it and (Z0)

Direct zeta-specific route: genus-one Hadamard sum of xi under RH,
functional equation xi'/xi(1-s) = -xi'/xi(s), and xi'/xi = pole + gamma + zeta'/zeta.
-/

open Complex
open PseudoPrime.AnalyticNumberTheory
open PseudoPrime.AnalyticNumberTheory.RiemannXi

namespace LittlewoodZetaOne.Parts.CoreRec

theorem zero_re (hRH : RiemannHypothesis) (ρ : Zero) : (ρ : ℂ).re = 1 / 2 :=
  xi_zero_re_eq_half_of_riemannHypothesis hRH ρ.property

theorem s0_re (t : ℝ) : (1 + (t : ℂ) * I).re = 1 := by
  simp only [Complex.add_re, Complex.one_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

theorem s0_sub_zero_re (hRH : RiemannHypothesis) (t : ℝ) (ρ : Zero) :
    ((1 + (t : ℂ) * I) - (ρ : ℂ)).re = 1 / 2 := by
  rw [Complex.sub_re, s0_re, zero_re hRH ρ]
  norm_num

theorem half_le_norm_s0_sub_zero (hRH : RiemannHypothesis) (t : ℝ) (ρ : Zero) :
    (1 / 2 : ℝ) ≤ ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ := by
  have h := Complex.re_le_norm ((1 + (t : ℂ) * I) - (ρ : ℂ))
  rwa [s0_sub_zero_re hRH t ρ] at h

/-- Power mass at s0 for every exponent p > 1 (real power). -/
theorem summable_power_mass_at (hRH : RiemannHypothesis) (t : ℝ) {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : Zero ↦
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) - (1 + (t : ℂ) * I)‖ ^ p) := by
  have h1 : Summable (fun ρ : Zero ↦
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) - 1‖ ^ p) := by
    simpa only [riemannXiZeroMultiplicity, Complex.ofReal_one] using
      summable_shifted_power_mass_RH hRH (σ := 1) le_rfl hp
  refine Summable.of_nonneg_of_le
    (fun ρ ↦ div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) (fun ρ ↦ ?_)
    (h1.mul_left ((1 + 2 * |t|) ^ p))
  have ha : (1 / 2 : ℝ) ≤ ‖(ρ : ℂ) - (1 + (t : ℂ) * I)‖ := by
    rw [norm_sub_rev]; exact half_le_norm_s0_sub_zero hRH t ρ
  have hb : (1 / 2 : ℝ) ≤ ‖(ρ : ℂ) - 1‖ := by
    simpa only [Complex.ofReal_one] using norm_zero_sub_real_ge_half_RH hRH (σ := 1) le_rfl ρ
  have hab : ‖(ρ : ℂ) - 1‖ ≤ (1 + 2 * |t|) * ‖(ρ : ℂ) - (1 + (t : ℂ) * I)‖ := by
    have h := norm_add_le ((ρ : ℂ) - (1 + (t : ℂ) * I)) ((t : ℂ) * I)
    have he : (ρ : ℂ) - (1 + (t : ℂ) * I) + (t : ℂ) * I = (ρ : ℂ) - 1 := by ring
    have hn : ‖(t : ℂ) * I‖ = |t| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [he, hn] at h
    nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ha), abs_nonneg t]
  have hpp : ‖(ρ : ℂ) - 1‖ ^ p ≤ (1 + 2 * |t|) ^ p * ‖(ρ : ℂ) - (1 + (t : ℂ) * I)‖ ^ p := by
    have h := Real.rpow_le_rpow (norm_nonneg _) hab (zero_lt_one.trans hp).le
    rwa [Real.mul_rpow (by positivity) (norm_nonneg _)] at h
  have hd := Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) ha) p
  have he := Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hb) p
  change (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) - (1 + (t : ℂ) * I)‖ ^ p ≤
    (1 + 2 * |t|) ^ p * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) - 1‖ ^ p)
  rw [← mul_div_assoc, div_le_div_iff₀ hd he]
  have hm := mul_le_mul_of_nonneg_left hpp
    (Nat.cast_nonneg (analyticOrderNatAt riemannXi (ρ : ℂ)) : (0 : ℝ) ≤ _)
  exact hm.trans_eq (by ring)

/-- The zero mass at s0 = 1 + it converges (statement in the form of Defs.zeroMassAt). -/
theorem summable_zeroMassAt (hRH : RiemannHypothesis) (t : ℝ) :
    Summable (fun ρ : PseudoPrime.AnalyticNumberTheory.RiemannXi.Zero ↦
      (analyticOrderNatAt PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannXi (ρ : ℂ) : ℝ) /
        ‖(1 + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2) := by
  have h := summable_power_mass_at hRH t (p := 2) (by norm_num)
  refine h.congr (fun ρ ↦ ?_)
  rw [Real.rpow_two, norm_sub_rev]

theorem zeroMassAt_nonneg (t : ℝ) : 0 ≤ zeroMassAt t :=
  tsum_nonneg (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem inv_re_of_re_half {w : ℂ} (hw : w.re = 1 / 2) : (1 / w).re = (1 / 2) / ‖w‖ ^ 2 := by
  rw [one_div, Complex.inv_re, hw, Complex.normSq_eq_norm_sq]

theorem norm_one_sub_zero_sq (hRH : RiemannHypothesis) (ρ : Zero) :
    ‖(1 : ℂ) - (ρ : ℂ)‖ ^ 2 = ‖(ρ : ℂ)‖ ^ 2 := by
  have h := zero_re hRH ρ
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, h]
  ring

/-- Genus-one Hadamard sum of xi over the zero subtype. -/
theorem centered_logDeriv_eq_zeroSubtypeGenus (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    logDeriv riemannXi s - logDeriv riemannXi 0 =
      ∑' ρ : Zero,
        (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)) := by
  rw [centered_logDeriv_eq_genusSum_RH hRH hs]
  symm
  apply
    tsum_subtype_eq_of_support_subset (s := {ρ : ℂ | riemannXi ρ = 0}) (f := fun ρ : ℂ ↦
      (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / (s - ρ) + 1 / ρ))
  intro ρ hρ
  by_contra hn
  have ho : analyticOrderNatAt riemannXi ρ = 0 := by
    rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hn), ENat.toNat_zero]
  exact hρ (by simp only [ho, Nat.cast_zero, zero_mul])

theorem summable_invSq_mass (hRH : RiemannHypothesis) :
    Summable (fun ρ : Zero ↦ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
  simpa only [riemannXiZeroMultiplicity] using summable_inverse_square_mass_RH hRH

theorem re_genus_term (hRH : RiemannHypothesis) {s : ℂ} (hs : s.re = 1) (ρ : Zero) :
    ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))).re =
      (1 / 2) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖s - (ρ : ℂ)‖ ^ 2) +
        (1 / 2) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
  have h1 : (s - (ρ : ℂ)).re = 1 / 2 := by
    rw [Complex.sub_re, hs, zero_re hRH ρ]; norm_num
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.add_re, inv_re_of_re_half h1,
    inv_re_of_re_half (zero_re hRH ρ)]
  ring

theorem re_genusSum (hRH : RiemannHypothesis) {s : ℂ} (hs : s.re = 1)
    (hS : Summable (fun ρ : Zero ↦
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖s - (ρ : ℂ)‖ ^ 2)) :
    (∑' ρ : Zero,
        (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))).re =
      (∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖s - (ρ : ℂ)‖ ^ 2) / 2 +
        (∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) / 2 := by
  have hsum : Summable (fun ρ : Zero ↦
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))) :=
    (summable_genus_terms_of_riemannHypothesis hRH (s := s) (by rw [hs]; norm_num)).subtype
      (fun z : ℂ ↦ riemannXi z = 0)
  have hM := summable_invSq_mass hRH
  rw [Complex.re_tsum hsum, tsum_congr (fun ρ ↦ re_genus_term hRH hs ρ),
    Summable.tsum_add (hS.mul_left _) (hM.mul_left _), tsum_mul_left, tsum_mul_left]
  ring

/-- Re xi'/xi(1 + it) = Z/2 under RH. -/
theorem re_logDeriv_riemannXi_at (hRH : RiemannHypothesis) (t : ℝ) :
    (logDeriv riemannXi (1 + (t : ℂ) * I)).re = zeroMassAt t / 2 := by
  have hs := s0_re t
  have hA := congrArg Complex.re
    (centered_logDeriv_eq_zeroSubtypeGenus hRH (s := 1 + (t : ℂ) * I) (by rw [hs]; norm_num))
  have hB := congrArg Complex.re
    (centered_logDeriv_eq_zeroSubtypeGenus hRH (s := 1) (by rw [Complex.one_re]; norm_num))
  have hS1 : Summable (fun ρ : Zero ↦
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 : ℂ) - (ρ : ℂ)‖ ^ 2) :=
    (summable_invSq_mass hRH).congr (fun ρ ↦ by rw [norm_one_sub_zero_sq hRH ρ])
  rw [Complex.sub_re, re_genusSum hRH hs (summable_zeroMassAt hRH t)] at hA
  rw [Complex.sub_re, re_genusSum hRH Complex.one_re hS1] at hB
  have h0 : logDeriv riemannXi 0 = -logDeriv riemannXi 1 := by
    have h := logDeriv_one_sub 1
    rwa [sub_self] at h
  have hM1 :
      (∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 : ℂ) - (ρ : ℂ)‖ ^ 2) =
        ∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 :=
    tsum_congr (fun ρ ↦ by rw [norm_one_sub_zero_sq hRH ρ])
  rw [h0, Complex.neg_re] at hA hB
  rw [hM1] at hB
  unfold zeroMassAt
  linarith

theorem s0_ne_one {t : ℝ} (ht : t ≠ 0) : (1 + (t : ℂ) * I) ≠ 1 := by
  intro h
  have h2 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.one_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] at h2
  exact ht h2

/-- (Z0): Re zeta'/zeta(1+it) = Z/2 - G(t). -/
theorem coreZ0 (hRH : RiemannHypothesis) {t : ℝ} (ht : 1 ≤ t) : CoreZ0 t (zeroMassAt t) := by
  unfold CoreZ0
  have hs := s0_re t
  have hne : (1 + (t : ℂ) * I) ≠ 1 := s0_ne_one (by linarith)
  have hz : riemannZeta (1 + (t : ℂ) * I) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hs])
  have h := congrArg Complex.re
    (logDeriv_eq_pole_gamma_zeta_of_regular (s := 1 + (t : ℂ) * I) (by rw [hs]; norm_num) hne hz)
  rw [re_logDeriv_riemannXi_at hRH t] at h
  have hpole : (1 / ((1 + (t : ℂ) * I) - 1)).re = 0 := by
    rw [add_sub_cancel_left, one_div, Complex.inv_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, zero_div]
  have hlog : (Complex.log (Real.pi : ℂ) / 2).re = Real.log Real.pi / 2 := by
    rw [← Complex.ofReal_log Real.pi_pos.le, Complex.div_ofNat_re, Complex.ofReal_re]
  have hdig : Complex.digamma ((1 + (t : ℂ) * I) / 2 + 1) =
      logDeriv Complex.Gamma ((3 + (t : ℂ) * I) / 2) := by
    rw [Complex.digamma_def]; congr 1; ring
  rw [Complex.add_re, Complex.add_re, Complex.sub_re, hpole, hlog, hdig,
    Complex.div_ofNat_re] at h
  unfold gammaTerm
  linarith

end LittlewoodZetaOne.Parts.CoreRec
