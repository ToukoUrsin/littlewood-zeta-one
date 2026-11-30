/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are copied or adapted from mizar/PseudoPrimeLean
(https://github.com/mizar/PseudoPrimeLean, commit c6794791eec24f296a3cead936ecf190d997565a),
Copyright (c) 2026 Mizar, Apache License 2.0; source files:
  PseudoPrime/LLS/Extensions/ShiftedFormulaIntegration.lean
(vendored in this repository). Changes made by Touko Ursin on 2026-11-30:
the integration of the shifted formula is redone at `σ + it` for `ζ(s+it)`, with the extra term
of the pole of `ζ`.
-/
import LittlewoodZetaOne.Parts.CoreLogA.Shifted
import PseudoPrime.AnalyticNumberTheory.General.ShiftedGammaBounds
import PseudoPrime.AnalyticNumberTheory.General.LogarithmicShiftIntegral
import PseudoPrime.AnalyticNumberTheory.General.LogarithmicEndpoints

/-!
# CoreLogA: the log-value formula (Z1) at 1 + it by the direct zeta-specific route

The shifted explicit formula at sigma + it (Shifted.lean) is integrated over
sigma in (1, ∞) and divided by log x, following PseudoPrime's Lemma 2.5 pipeline
(LLS/Extensions/ShiftedFormulaIntegration.lean, mizar/PseudoPrimeLean, Apache-2.0).
The pole of zeta contributes the extra term poleTerm, bounded by 1/(t^2 log^2 x).
-/

open Complex

namespace LittlewoodZetaOne.Parts.CoreLogA

open PseudoPrime.AnalyticNumberTheory
open PseudoPrime.AnalyticNumberTheory.RiemannXi (riemannXi Zero)

/-- The residue term of the pole of zeta in the shifted formula at sigma + it. -/
noncomputable def poleTerm (t x σ : ℝ) : ℂ :=
  (x : ℂ) ^ (1 - ((σ : ℂ) + (t : ℂ) * I)) / ((σ : ℂ) + (t : ℂ) * I - 1) ^ 2

/-- The origin terms of the shifted formula. -/
noncomputable def originTerm (t x σ : ℝ) : ℂ :=
  -deriv (logDeriv (zetaShift t)) (σ : ℂ) - logDeriv (zetaShift t) (σ : ℂ) * (Real.log x : ℂ)

theorem shifted_formula' (hRH : RiemannHypothesis) (t : ℝ) {σ x : ℝ} (hσ : 1 < σ) (hx : 1 < x) :
    General.logarithmicWeightedSum (General.shiftedLSeriesCoefficient (coef t) σ) x =
      poleTerm t x σ + originTerm t x σ + zeroSum t x σ -
        General.gammaShiftSum x (2 + (t : ℂ) * I) σ := by
  rw [shifted_formula hRH t hσ hx, poleTerm, originTerm, logDeriv_zetaShift,
    deriv_logDeriv_zetaShift]
  ring

theorem integrableOn_originTerm {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    MeasureTheory.IntegrableOn (fun σ : ℝ ↦ originTerm t x σ) (Set.Ioi 1) := by
  unfold originTerm
  exact
    MeasureTheory.Integrable.sub
      (MeasureTheory.Integrable.neg (integrableOn_deriv_logDeriv_zetaShift ht))
      (MeasureTheory.Integrable.mul_const (integrableOn_logDeriv_zetaShift ht) _)

theorem integrableOn_zeroSum (hRH : RiemannHypothesis) (t : ℝ) {x : ℝ} (hx : 1 < x) :
    MeasureTheory.IntegrableOn (fun σ : ℝ ↦ zeroSum t x σ) (Set.Ioi 1) := by
  unfold zeroSum
  exact
    General.integrableOn_shifted_zero_sum (fun ρ : Zero ↦ zshift t ρ)
      (fun ρ : Zero ↦ analyticOrderNatAt riemannXi (ρ : ℂ)) (zshift_re hRH t) hx
      (summable_zshift_mass hRH t)

theorem integrableOn_gamma (t : ℝ) {x : ℝ} (hx : 1 < x) :
    MeasureTheory.IntegrableOn (fun σ : ℝ ↦ General.gammaShiftSum x (2 + (t : ℂ) * I) σ)
      (Set.Ioi 1) :=
  General.integrableOn_gammaShiftSum hx (kappa_re_nonneg t)

theorem integrableOn_poleTerm (hRH : RiemannHypothesis) {t : ℝ} (ht : t ≠ 0) {x : ℝ} (hx : 1 < x) :
    MeasureTheory.IntegrableOn (fun σ : ℝ ↦ poleTerm t x σ) (Set.Ioi 1) := by
  have hF := General.integrableOn_logarithmicWeightedSum_shifted (coef t) (coef_one t) x
  have hO := integrableOn_originTerm ht x
  have hZ := integrableOn_zeroSum hRH t hx
  have hG := integrableOn_gamma t hx
  have h :=
    MeasureTheory.Integrable.add
      (MeasureTheory.Integrable.sub (MeasureTheory.Integrable.sub hF hO) hZ) hG
  apply MeasureTheory.Integrable.congr h
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with σ hσ
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [shifted_formula' hRH t (Set.mem_Ioi.mp hσ) hx]
  ring

theorem logSum_eq (t x : ℝ) :
    logSum t x =
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          coef t n * ((n : ℂ)⁻¹ / (Real.log n : ℂ)) * (Real.log (x / n) : ℂ)) /
        (Real.log x : ℂ) := by
  rw [logSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  rw [coef]
  push_cast
  ring

/-- The integrated shifted formula: an exact identity for log |zeta(1 + it)|. -/
theorem log_norm_zeta_eq (hRH : RiemannHypothesis) {t : ℝ} (ht : t ≠ 0) {x : ℝ} (hx : 1 < x) :
    Real.log ‖riemannZeta (1 + (t : ℂ) * I)‖ =
      (logSum t x).re - (logDeriv riemannZeta (1 + (t : ℂ) * I)).re / Real.log x -
          (∫ σ : ℝ in Set.Ioi 1, poleTerm t x σ).re / Real.log x -
          (∫ σ : ℝ in Set.Ioi 1, zeroSum t x σ).re / Real.log x +
        (∫ σ : ℝ in Set.Ioi 1, General.gammaShiftSum x (2 + (t : ℂ) * I) σ).re / Real.log x := by
  have hP := integrableOn_poleTerm hRH ht hx
  have hO := integrableOn_originTerm ht x
  have hZ := integrableOn_zeroSum hRH t hx
  have hG := integrableOn_gamma t hx
  have hPO :
      MeasureTheory.IntegrableOn (fun σ : ℝ ↦ poleTerm t x σ + originTerm t x σ) (Set.Ioi 1) :=
    MeasureTheory.Integrable.add hP hO
  have hPOZ :
      MeasureTheory.IntegrableOn
        (fun σ : ℝ ↦ poleTerm t x σ + originTerm t x σ + zeroSum t x σ) (Set.Ioi 1) :=
    MeasureTheory.Integrable.add hPO hZ
  have he :
      (∫ σ : ℝ in Set.Ioi 1,
          General.logarithmicWeightedSum (General.shiftedLSeriesCoefficient (coef t) σ) x) =
        (∫ σ : ℝ in Set.Ioi 1, poleTerm t x σ) + (∫ σ : ℝ in Set.Ioi 1, originTerm t x σ) +
            (∫ σ : ℝ in Set.Ioi 1, zeroSum t x σ) -
          ∫ σ : ℝ in Set.Ioi 1, General.gammaShiftSum x (2 + (t : ℂ) * I) σ := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        (fun σ hσ ↦ shifted_formula' hRH t (Set.mem_Ioi.mp hσ) hx),
      MeasureTheory.integral_sub hPOZ hG, MeasureTheory.integral_add hPO hZ,
      MeasureTheory.integral_add hP hO]
  have hInt := General.integral_logarithmicWeightedSum_shifted (coef t) (coef_one t) x
  have hor :=
    General.integral_shifted_origin_re_div_log (F := zetaShift t) hx
      (fun σ _ ↦ analyticAt_zetaShift ht σ) (fun σ hσ ↦ zetaShift_ne_zero t hσ)
      (tendsto_zetaShift t) (tendsto_logDeriv_zetaShift t) (integrableOn_logDeriv_zetaShift ht)
      (integrableOn_deriv_logDeriv_zetaShift ht)
  have hre := Complex.reCLM.integral_comp_comm hO
  change
    (∫ σ : ℝ in Set.Ioi 1,
        (-deriv (logDeriv (zetaShift t)) (σ : ℂ) -
            logDeriv (zetaShift t) (σ : ℂ) * (Real.log x : ℂ)).re) =
      (∫ σ : ℝ in Set.Ioi 1, originTerm t x σ).re at hre
  have hF1 : zetaShift t 1 = riemannZeta (1 + (t : ℂ) * I) := rfl
  rw [hre, logDeriv_zetaShift, hF1] at hor
  have hsum :
      (logSum t x).re =
        ((∫ σ : ℝ in Set.Ioi 1, poleTerm t x σ).re + (∫ σ : ℝ in Set.Ioi 1, originTerm t x σ).re +
              (∫ σ : ℝ in Set.Ioi 1, zeroSum t x σ).re -
            (∫ σ : ℝ in Set.Ioi 1, General.gammaShiftSum x (2 + (t : ℂ) * I) σ).re) /
          Real.log x := by
    rw [logSum_eq, ← hInt, he, Complex.div_ofReal_re, Complex.sub_re, Complex.add_re,
      Complex.add_re]
  linear_combination -hsum - hor

theorem exists_theta {y c : ℝ} (h : |y| ≤ c) : ∃ θ : ℝ, |θ| ≤ 1 ∧ y = θ * c := by
  rcases eq_or_lt_of_le ((abs_nonneg y).trans h) with hc | hc
  · refine ⟨0, by simp, ?_⟩
    have h0 : |y| ≤ 0 := by rw [hc]; exact h
    rw [abs_nonpos_iff.mp h0, zero_mul]
  · refine ⟨y / c, ?_, (div_mul_cancel₀ y hc.ne').symm⟩
    rw [abs_div, abs_of_pos hc, div_le_one hc]
    exact h

theorem norm_poleTerm_le {t : ℝ} (ht : t ≠ 0) {x : ℝ} (hx : 0 < x) (σ : ℝ) :
    ‖poleTerm t x σ‖ ≤ x / t ^ 2 * x ^ (-σ) := by
  have him : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * I - 1‖ := by
    have h := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I - 1)
    have hi : ((σ : ℂ) + (t : ℂ) * I - 1).im = t := by simp
    rwa [hi] at h
  have ht2 : t ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I - 1‖ ^ 2 := by
    rw [← sq_abs t]
    exact pow_le_pow_left₀ (abs_nonneg t) him 2
  have htp : 0 < t ^ 2 := by positivity
  have hre : (1 - ((σ : ℂ) + (t : ℂ) * I)).re = 1 + -σ := by
    rw [Complex.sub_re, Complex.one_re, s1_re]
    ring
  rw [poleTerm, norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre,
    Real.rpow_add hx, Real.rpow_one, div_mul_eq_mul_div]
  exact
    div_le_div_of_nonneg_left (mul_nonneg hx.le (Real.rpow_nonneg hx.le _)) htp ht2

theorem norm_integral_poleTerm_le {t : ℝ} (ht : t ≠ 0) {x : ℝ} (hx : 1 < x) :
    ‖∫ σ : ℝ in Set.Ioi 1, poleTerm t x σ‖ ≤ 1 / (t ^ 2 * Real.log x) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have htp : 0 < t ^ 2 := by positivity
  have hgi :
      MeasureTheory.IntegrableOn (fun σ : ℝ ↦ x / t ^ 2 * x ^ (-σ)) (Set.Ioi 1) :=
    MeasureTheory.Integrable.const_mul (General.integrableOn_rpow_neg hx) (x / t ^ 2)
  have h :=
    MeasureTheory.norm_integral_le_of_norm_le hgi
      (Filter.Eventually.of_forall (fun σ : ℝ ↦ norm_poleTerm_le ht hx0 σ))
  rw [MeasureTheory.integral_const_mul, General.integral_rpow_neg hx] at h
  refine h.trans (le_of_eq ?_)
  field_simp

/-- (Z1) at 1 + it for every real t ≠ 0, under RH. -/
theorem coreZ1_of_ne_zero (hRH : RiemannHypothesis) {t : ℝ} (ht : t ≠ 0) :
    CoreZ1 t (zeroMassAt t) := by
  intro x hx2
  have hx : 1 < x := lt_of_lt_of_le (by norm_num) hx2
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have htp : 0 < t ^ 2 := by positivity
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hmain := log_norm_zeta_eq hRH ht hx
  have hZ0 : (logDeriv riemannZeta (1 + (t : ℂ) * I)).re = zeroMassAt t / 2 - gammaTerm t :=
    coreZ0 hRH ht
  have hZb :
      ‖∫ σ : ℝ in Set.Ioi 1, zeroSum t x σ‖ ≤
        x ^ (-(1 / 2 : ℝ)) / Real.log x * zeroMassAt t := by
    rw [zeroMassAt_eq hRH t]
    unfold zeroSum
    exact
      General.norm_integral_shifted_zero_residues_le (fun ρ : Zero ↦ zshift t ρ)
        (fun ρ : Zero ↦ analyticOrderNatAt riemannXi (ρ : ℂ)) (zshift_re hRH t) hx
        (summable_zshift_mass hRH t)
  have hsq : x ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hx0.le]
    exact (one_div _).symm
  have hzabs :
      |(∫ σ : ℝ in Set.Ioi 1, zeroSum t x σ).re / Real.log x| ≤
        zeroMassAt t / (Real.sqrt x * (Real.log x) ^ 2) := by
    rw [abs_div, abs_of_pos hL]
    calc
      |(∫ σ : ℝ in Set.Ioi 1, zeroSum t x σ).re| / Real.log x ≤
          ‖∫ σ : ℝ in Set.Ioi 1, zeroSum t x σ‖ / Real.log x :=
        div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hL.le
      _ ≤ x ^ (-(1 / 2 : ℝ)) / Real.log x * zeroMassAt t / Real.log x :=
        div_le_div_of_nonneg_right hZb hL.le
      _ = zeroMassAt t / (Real.sqrt x * (Real.log x) ^ 2) := by
        rw [hsq]
        field_simp
  have hGb := General.norm_integrated_gammaShiftSum_div_log_le hx (kappa_re_nonneg t)
  have hgabs :
      |(∫ σ : ℝ in Set.Ioi 1, General.gammaShiftSum x (2 + (t : ℂ) * I) σ).re / Real.log x| ≤
        2 / (x * (Real.log x) ^ 2) := by
    rw [← Complex.div_ofReal_re]
    exact (Complex.abs_re_le_norm _).trans hGb
  have hPb := norm_integral_poleTerm_le ht hx
  have hpabs :
      |(∫ σ : ℝ in Set.Ioi 1, poleTerm t x σ).re / Real.log x| ≤
        2 / (t ^ 2 * (Real.log x) ^ 2) := by
    rw [abs_div, abs_of_pos hL]
    calc
      |(∫ σ : ℝ in Set.Ioi 1, poleTerm t x σ).re| / Real.log x ≤
          ‖∫ σ : ℝ in Set.Ioi 1, poleTerm t x σ‖ / Real.log x :=
        div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hL.le
      _ ≤ 1 / (t ^ 2 * Real.log x) / Real.log x := div_le_div_of_nonneg_right hPb hL.le
      _ = 1 / (t ^ 2 * (Real.log x) ^ 2) := by
        field_simp
      _ ≤ 2 / (t ^ 2 * (Real.log x) ^ 2) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨θ, hθ1, hθ⟩ := exists_theta hzabs
  refine
    ⟨θ,
      -((∫ σ : ℝ in Set.Ioi 1, poleTerm t x σ).re / Real.log x) +
        (∫ σ : ℝ in Set.Ioi 1, General.gammaShiftSum x (2 + (t : ℂ) * I) σ).re / Real.log x,
      hθ1, ?_, ?_⟩
  · have h1 := abs_add_le
      (-((∫ σ : ℝ in Set.Ioi 1, poleTerm t x σ).re / Real.log x))
      ((∫ σ : ℝ in Set.Ioi 1, General.gammaShiftSum x (2 + (t : ℂ) * I) σ).re / Real.log x)
    rw [abs_neg] at h1
    linarith only [h1, hgabs, hpabs]
  · rw [hmain, hZ0, hθ]
    field_simp
    ring

/-- (Z1): the log-value formula at 1 + it, under RH, for t ≥ 1 (the form used in `Main.lean`;
it holds for all t ≠ 0, see coreZ1_of_ne_zero). -/
theorem coreZ1 (hRH : RiemannHypothesis) {t : ℝ} (ht : 1 ≤ t) : CoreZ1 t (zeroMassAt t) :=
  coreZ1_of_ne_zero hRH (ne_of_gt (lt_of_lt_of_le zero_lt_one ht))

/-- (Z1) with the RH axiom of Upstream.lean applied. -/
theorem coreZ1_uncond {t : ℝ} (ht : 1 ≤ t) : CoreZ1 t (zeroMassAt t) :=
  coreZ1 riemannHypothesis ht

end LittlewoodZetaOne.Parts.CoreLogA
