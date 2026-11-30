/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are copied or adapted from mizar/PseudoPrimeLean
(https://github.com/mizar/PseudoPrimeLean, commit c6794791eec24f296a3cead936ecf190d997565a),
Copyright (c) 2026 Mizar, Apache License 2.0; source files:
  PseudoPrime/LLS/Extensions/CompletedEndpoint.lean
  PseudoPrime/LLS/Extensions/OrdinaryEndpoint.lean
(vendored in this repository). Changes made by Touko Ursin on 2026-11-30:
the argument is specialised to the completed function `s ↦ ξ(s+it)`.
-/
import LittlewoodZetaOne.Defs
import PseudoPrime.AnalyticNumberTheory.RiemannXi.ZeroMellin
import PseudoPrime.AnalyticNumberTheory.RiemannXi.LogDerivZeta
import PseudoPrime.AnalyticNumberTheory.RiemannXi.LogDerivGammaFactor

/-!
# Zero mass at s₀ = 1 + it and (Z0)  (CoreRecB, part 1)

* summable_power_mass: Σ_ρ m_ρ / |ρ - s₀|^p < ∞ for p > 1 (under RH);
* summable_zeroMassAt, zeroMassAt_nonneg;
* re_logDeriv_xi: Re ξ'/ξ(s₀) = Z/2 (Hadamard genus-one sum + ξ(1-s) = ξ(s));
* coreZ0: Re ζ'/ζ(s₀) = Z/2 - G(t).

The argument follows PseudoPrime/LLS/Extensions/{CompletedEndpoint, OrdinaryEndpoint}.lean
(mizar/PseudoPrimeLean, Apache-2.0), specialised to the completed function s ↦ ξ(s + it).
-/

open Complex
open PseudoPrime.AnalyticNumberTheory
open PseudoPrime.AnalyticNumberTheory.RiemannXi

namespace LittlewoodZetaOne.Parts.CoreRecB

/-- Under RH every zero of ξ has real part 1/2. -/
theorem zero_re (hRH : RiemannHypothesis) (ρ : Zero) : (ρ : ℂ).re = 1 / 2 :=
  xi_zero_re_eq_half_of_riemannHypothesis hRH ρ.property

/-- Under RH the zeros stay at distance ≥ 1/2 from s₀ = 1 + it. -/
theorem half_le_norm (hRH : RiemannHypothesis) (t : ℝ) (ρ : Zero) :
    (1 / 2 : ℝ) ≤ ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ := by
  have hh := Complex.re_le_norm ((1 + (t : ℂ) * I) - (ρ : ℂ))
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
    zero_re hRH ρ] at hh
  linarith only [hh]

/-- Under RH, Σ_ρ m_ρ / |ρ - s₀|^p converges for every p > 1. -/
theorem summable_power_mass (hRH : RiemannHypothesis) (t : ℝ) {p : ℝ} (hp : 1 < p) :
    Summable (fun ρ : Zero ↦
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) - (1 + (t : ℂ) * I)‖ ^ p) := by
  have hs := summable_shifted_power_mass_RH hRH (σ := 1) le_rfl hp
  have hδ : ∀ ρ : Zero, (1 / 2 : ℝ) ≤ ‖(ρ : ℂ) - (1 + (t : ℂ) * I)‖ := fun ρ ↦ by
    rw [norm_sub_rev]; exact half_le_norm hRH t ρ
  have hc : ∀ ρ : Zero,
      ‖(ρ : ℂ) - ((1 : ℝ) : ℂ)‖ ≤ (1 + 2 * |t|) * ‖(ρ : ℂ) - (1 + (t : ℂ) * I)‖ := by
    intro ρ
    have h1 : (ρ : ℂ) - ((1 : ℝ) : ℂ) = ((ρ : ℂ) - (1 + (t : ℂ) * I)) + (t : ℂ) * I := by
      push_cast; ring
    have h2 : ‖(t : ℂ) * I‖ = |t| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h3 := norm_add_le ((ρ : ℂ) - (1 + (t : ℂ) * I)) ((t : ℂ) * I)
    rw [← h1, h2] at h3
    nlinarith only [h3, hδ ρ, abs_nonneg t]
  apply Summable.of_nonneg_of_le
    (fun ρ ↦ div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) (fun ρ ↦ ?_)
    (hs.mul_left ((1 + 2 * |t|) ^ p))
  change (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) - (1 + (t : ℂ) * I)‖ ^ p ≤
    (1 + 2 * |t|) ^ p *
      ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ) - ((1 : ℝ) : ℂ)‖ ^ p)
  have hd : 0 < ‖(ρ : ℂ) - (1 + (t : ℂ) * I)‖ ^ p :=
    Real.rpow_pos_of_pos (by linarith only [hδ ρ]) p
  have h1pos : 0 < ‖(ρ : ℂ) - ((1 : ℝ) : ℂ)‖ := by
    have := norm_zero_sub_real_ge_half_RH hRH (σ := 1) le_rfl ρ
    linarith only [this]
  have he : 0 < ‖(ρ : ℂ) - ((1 : ℝ) : ℂ)‖ ^ p := Real.rpow_pos_of_pos h1pos p
  have hcp : ‖(ρ : ℂ) - ((1 : ℝ) : ℂ)‖ ^ p ≤
      (1 + 2 * |t|) ^ p * ‖(ρ : ℂ) - (1 + (t : ℂ) * I)‖ ^ p := by
    have h := Real.rpow_le_rpow (norm_nonneg _) (hc ρ) (zero_lt_one.trans hp).le
    rwa [Real.mul_rpow (by positivity) (norm_nonneg _)] at h
  rw [← mul_div_assoc, div_le_div_iff₀ hd he]
  calc (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * ‖(ρ : ℂ) - ((1 : ℝ) : ℂ)‖ ^ p
      ≤ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
          ((1 + 2 * |t|) ^ p * ‖(ρ : ℂ) - (1 + (t : ℂ) * I)‖ ^ p) :=
        mul_le_mul_of_nonneg_left hcp (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **Summability of the zero mass at s₀** (under RH). -/
theorem summable_zeroMassAt (hRH : RiemannHypothesis) (t : ℝ) :
    Summable (fun ρ : PseudoPrime.AnalyticNumberTheory.RiemannXi.Zero ↦
      (analyticOrderNatAt PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannXi (ρ : ℂ) : ℝ) /
        ‖(1 + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2) := by
  have h := summable_power_mass hRH t (p := 2) (by norm_num)
  refine h.congr (fun ρ ↦ ?_)
  rw [Real.rpow_two, norm_sub_rev]

/-- The zero mass is nonnegative (no hypothesis needed). -/
theorem zeroMassAt_nonneg (t : ℝ) : 0 ≤ zeroMassAt t :=
  tsum_nonneg (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- HasSum form of the zero mass. -/
theorem hasSum_zeroMassAt (hRH : RiemannHypothesis) (t : ℝ) :
    HasSum (fun ρ : Zero ↦
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2)
      (zeroMassAt t) :=
  (summable_zeroMassAt hRH t).hasSum

/-- Under RH and Re s > 1/2: the genus-one Hadamard sum over the zero subtype. -/
theorem hasSum_genus (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun ρ : Zero ↦
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ)))
      (logDeriv riemannXi s - logDeriv riemannXi 0) := by
  have hsum := summable_genus_terms_of_riemannHypothesis hRH hs
  have hsub := hsum.subtype (fun z : ℂ ↦ riemannXi z = 0)
  have he : (∑' ρ : Zero,
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))) =
      ∑' ρ : ℂ, (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / (s - ρ) + 1 / ρ) := by
    apply tsum_subtype_eq_of_support_subset (s := {ρ : ℂ | riemannXi ρ = 0}) (f := fun ρ : ℂ ↦
      (analyticOrderNatAt riemannXi ρ : ℂ) * (1 / (s - ρ) + 1 / ρ))
    intro ρ hρ
    by_contra hn
    have ho : analyticOrderNatAt riemannXi ρ = 0 := by
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hn), ENat.toNat_zero]
    exact hρ (by simp only [ho, Nat.cast_zero, zero_mul])
  rw [centered_logDeriv_eq_genusSum_RH hRH hs, ← he]
  exact hsub.hasSum

/-- Real part of a genus-one term at a critical zero. -/
theorem genus_term_re (hRH : RiemannHypothesis) (s : ℂ) (ρ : Zero) :
    ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) * (1 / (s - (ρ : ℂ)) + 1 / (ρ : ℂ))).re =
      (s.re - 1 / 2) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖s - (ρ : ℂ)‖ ^ 2) +
        1 / 2 * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
  have hc : ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℕ) : ℂ) =
      (((analyticOrderNatAt riemannXi (ρ : ℂ) : ℕ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, one_div, one_div, Complex.add_re, Complex.inv_re, Complex.inv_re,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.sub_re, zero_re hRH ρ]
  ring

/-- Under RH, |1 - ρ| = |ρ| for zeros of ξ. -/
theorem norm_one_sub_zero_sq (hRH : RiemannHypothesis) (ρ : Zero) :
    ‖(1 : ℂ) - (ρ : ℂ)‖ ^ 2 = ‖(ρ : ℂ)‖ ^ 2 := by
  have h := zero_re hRH ρ
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, h]
  ring

/-- Under RH: Σ_ρ m_ρ/|ρ|² = -2 Re ξ'/ξ(0). -/
theorem hasSum_invSq (hRH : RiemannHypothesis) :
    HasSum (fun ρ : Zero ↦ (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
      (-2 * (logDeriv riemannXi 0).re) := by
  have h := Complex.hasSum_re (hasSum_genus hRH (s := 1) (by norm_num))
  have h1 : logDeriv riemannXi 1 = -logDeriv riemannXi 0 := by
    have := logDeriv_one_sub 0
    rwa [sub_zero] at this
  rw [h1] at h
  convert h using 1
  · funext ρ
    rw [genus_term_re hRH 1 ρ, norm_one_sub_zero_sq hRH ρ, Complex.one_re]
    ring
  · simp only [Complex.sub_re, Complex.neg_re]
    ring

/-- Under RH: Re ξ'/ξ(1 + it) = Z/2. -/
theorem re_logDeriv_xi (hRH : RiemannHypothesis) (t : ℝ) :
    (logDeriv riemannXi (1 + (t : ℂ) * I)).re = zeroMassAt t / 2 := by
  have hre : (1 + (t : ℂ) * I).re = 1 := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have h := Complex.hasSum_re (hasSum_genus hRH (s := 1 + (t : ℂ) * I) (by rw [hre]; norm_num))
  have h2 := ((hasSum_zeroMassAt hRH t).mul_left (1 / 2)).add ((hasSum_invSq hRH).mul_left (1 / 2))
  have h3 : (fun ρ : Zero ↦ ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
      (1 / ((1 + (t : ℂ) * I) - (ρ : ℂ)) + 1 / (ρ : ℂ))).re) =
      fun ρ : Zero ↦ 1 / 2 * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) /
        ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2) +
        1 / 2 * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
    funext ρ
    rw [genus_term_re hRH _ ρ, hre]
    norm_num
  rw [h3] at h
  have hu := h.unique h2
  rw [Complex.sub_re] at hu
  linarith only [hu]

/-- **(Z0)**: Re ζ'/ζ(1 + it) = Z/2 - G(t) (for t ≠ 0; in particular t ≥ 1). -/
theorem coreZ0_of_ne (hRH : RiemannHypothesis) {t : ℝ} (ht : t ≠ 0) : CoreZ0 t (zeroMassAt t) := by
  have hre : (1 + (t : ℂ) * I).re = 1 := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hne : (1 + (t : ℂ) * I) ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add,
      add_zero] at him
    exact ht him
  have hz : riemannZeta (1 + (t : ℂ) * I) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hre])
  have h := logDeriv_eq_pole_gamma_zeta_of_regular (s := 1 + (t : ℂ) * I) (by rw [hre]; norm_num)
    hne hz
  have hx := re_logDeriv_xi hRH t
  rw [h] at hx
  have harg : (1 + (t : ℂ) * I) / 2 + 1 = (3 + (t : ℂ) * I) / 2 := by ring
  have hpole : (1 / ((1 + (t : ℂ) * I) - 1)).re = 0 := by
    rw [add_sub_cancel_left, one_div, Complex.inv_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, zero_div]
  rw [harg, Complex.digamma_def] at hx
  simp only [Complex.add_re, Complex.sub_re, hpole, Complex.div_ofNat_re,
    Complex.log_ofReal_re] at hx
  unfold CoreZ0 gammaTerm
  linarith only [hx]

/-- **(Z0)** in the form of `CoreZ0` (`Defs.lean`), for t ≥ 1. -/
theorem coreZ0 (hRH : RiemannHypothesis) {t : ℝ} (ht : 1 ≤ t) : CoreZ0 t (zeroMassAt t) :=
  coreZ0_of_ne hRH (by linarith only [ht])

end LittlewoodZetaOne.Parts.CoreRecB

#print axioms LittlewoodZetaOne.Parts.CoreRecB.summable_zeroMassAt
#print axioms LittlewoodZetaOne.Parts.CoreRecB.zeroMassAt_nonneg
#print axioms LittlewoodZetaOne.Parts.CoreRecB.coreZ0
