/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are copied or adapted from mizar/PseudoPrimeLean
(https://github.com/mizar/PseudoPrimeLean, commit c6794791eec24f296a3cead936ecf190d997565a),
Copyright (c) 2026 Mizar, Apache License 2.0; source files:
  PseudoPrime/LLS/Extensions/ReciprocalArithmeticMellin.lean
  PseudoPrime/LLS/Extensions/CompletedReciprocalFormula.lean
  PseudoPrime/LLS/Extensions/ReciprocalGammaFormula.lean
  PseudoPrime/LLS/Extensions/ReciprocalFormulaDerivation.lean
(vendored in this repository). Changes made by Touko Ursin on 2026-11-30:
the derivation is specialised to `L(s) = ζ(s+it)`, completed function `ξ(s+it)`, shift `2 + it`,
with one more resolvent term for the pole of `ζ(s+it)` at `s = 1 - it`.
-/
import LittlewoodZetaOne.Parts.CoreRecB.ZeroMass
import PseudoPrime.AnalyticNumberTheory.General.ReciprocalResolventMellin
import PseudoPrime.AnalyticNumberTheory.General.ReciprocalMellinInversion
import PseudoPrime.AnalyticNumberTheory.Gamma.ReciprocalPoleMellin
import PseudoPrime.AnalyticNumberTheory.Gamma.EulerLogSeries

/-!
# The exact reciprocal formula at s₀ = 1 + it  (CoreRecB, part 2)

Specialisation of the general-framework derivation
(PseudoPrime/LLS/Extensions/{ReciprocalArithmeticMellin, CompletedReciprocalFormula,
ReciprocalGammaFormula, ReciprocalFormulaDerivation}.lean, mizar/PseudoPrimeLean, Apache-2.0)
to the data  L(s) = ζ(s + it), completed(s) = ξ(s + it), shift κ = 2 + it, with the extra
simple pole of ζ(s + it) at s = 1 - it, i.e. one more resolvent term at α = -it.

Main result recSum_formula:
  recSum t x = -ζ'/ζ(s₀)(1 - 1/x) - Σ_ρ m_ρ (x^a - 1/x)/(a(a+1))   [a = ρ - s₀]
               + (x^α - 1/x)/(α(α+1))                                 [α = -it]
               - Σ_n reciprocalGammaResidue (2 + it) n x.
-/

open Complex
open PseudoPrime.AnalyticNumberTheory
open PseudoPrime.AnalyticNumberTheory.RiemannXi
open PseudoPrime.AnalyticNumberTheory.General (reciprocalResolventKernel)

namespace LittlewoodZetaOne.Parts.CoreRecB

/-! ### elementary facts on the vertical line -/

theorem ne_zero_of_re_ne_zero {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 :=
  fun h0 ↦ h (by rw [h0, Complex.zero_re])

theorem u_re (τ y : ℝ) : ((τ : ℂ) + y * I).re = τ := by simp

theorem s0_re (t : ℝ) : (1 + (t : ℂ) * I).re = 1 := by simp

theorem tI_re (t : ℝ) : ((t : ℂ) * I).re = 0 := by simp

theorem tI_ne_zero {t : ℝ} (ht : t ≠ 0) : (t : ℂ) * I ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero

theorem zeroShift_re (hRH : RiemannHypothesis) (t : ℝ) (ρ : Zero) :
    ((ρ : ℂ) - (1 + (t : ℂ) * I)).re = -(1 / 2) := by
  rw [Complex.sub_re, s0_re, zero_re hRH ρ]; norm_num

/-! ### arithmetic side -/

/-- The coefficients Λ(n) n^(-it). -/
noncomputable def twistedMangoldt (t : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * twist t n

theorem twistedMangoldt_zero (t : ℝ) : twistedMangoldt t 0 = 0 := by
  rw [twistedMangoldt, ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_mul]

theorem term_twistedMangoldt (t : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (twistedMangoldt t) s n =
      LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (s + (t : ℂ) * I) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, twistedMangoldt, twist]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h1 : (n : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn')
    have h2 : (n : ℂ) ^ ((t : ℂ) * I) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn')
    rw [Complex.cpow_add _ _ hn', Complex.cpow_neg]
    field_simp

theorem LSeries_twistedMangoldt {t : ℝ} {s : ℂ} (hs : 1 < s.re) :
    LSeries (twistedMangoldt t) s = -logDeriv riemannZeta (s + (t : ℂ) * I) := by
  have hre : 1 < (s + (t : ℂ) * I).re := by
    rw [Complex.add_re, tI_re, add_zero]; exact hs
  have h : LSeries (twistedMangoldt t) s =
      LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (s + (t : ℂ) * I) :=
    tsum_congr (term_twistedMangoldt t s)
  rw [h, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, logDeriv_apply,
    neg_div]

theorem LSeriesSummable_twistedMangoldt {t : ℝ} {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (twistedMangoldt t) s := by
  have hre : 1 < (s + (t : ℂ) * I).re := by
    rw [Complex.add_re, tI_re, add_zero]; exact hs
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt hre
  unfold LSeriesSummable at h ⊢
  rw [funext (term_twistedMangoldt t s)]
  exact h

theorem recSum_eq_reciprocalWeightedSum (t x : ℝ) :
    recSum t x =
      General.reciprocalWeightedSum (General.shiftedLSeriesCoefficient (twistedMangoldt t) 1) x := by
  unfold recSum General.reciprocalWeightedSum
  apply Finset.sum_congr rfl
  intro n _
  simp only [General.shiftedLSeriesCoefficient, twistedMangoldt, Complex.ofReal_one,
    Complex.cpow_neg, Complex.cpow_one, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_sub, Complex.ofReal_natCast]
  ring

/-- The integrand of the arithmetic Mellin integral. -/
noncomputable def arithIntegrand (t x τ y : ℝ) : ℂ :=
  -logDeriv riemannZeta ((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)) * (x : ℂ) ^ ((τ : ℂ) + y * I) /
    (((τ : ℂ) + y * I) * ((τ : ℂ) + y * I + 1))

/-- Arithmetic side: recSum is the reciprocal Mellin integral of -ζ'/ζ(s₀ + u). -/
theorem recSum_eq_integral {t x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    recSum t x = (2 * Real.pi : ℝ)⁻¹ • ∫ y : ℝ, arithIntegrand t x τ y := by
  have hsum : LSeriesSummable (twistedMangoldt t) ((1 + τ : ℝ) : ℂ) :=
    LSeriesSummable_twistedMangoldt (by rw [Complex.ofReal_re]; linarith only [hτ])
  rw [recSum_eq_reciprocalWeightedSum,
    General.reciprocalWeightedSum_shifted_integral (twistedMangoldt t) (twistedMangoldt_zero t) 1
      hx hτ hsum]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  have hr : 1 < (((1 + τ : ℝ) : ℂ) + y * I).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero]
    linarith only [hτ]
  have he : ((1 + τ : ℝ) : ℂ) + y * I + (t : ℂ) * I = (1 + (t : ℂ) * I) + ((τ : ℂ) + y * I) := by
    push_cast; ring
  rw [LSeries_twistedMangoldt hr, he, arithIntegrand]

/-! ### kernel algebra -/

theorem resolvent_kernel_algebra {a u w : ℂ} (ha : a ≠ 0) (hu : u ≠ 0) (hu1 : u + 1 ≠ 0)
    (hua : u - a ≠ 0) :
    (1 / (u - a) + 1 / a) * (w / (u * (u + 1))) = w / (a * (u + 1) * (u - a)) := by
  field_simp
  ring

theorem u_ne_zero {τ : ℝ} (hτ : 0 < τ) (y : ℝ) : (τ : ℂ) + y * I ≠ 0 :=
  ne_zero_of_re_ne_zero (by rw [u_re]; exact hτ.ne')

theorem u_add_one_ne_zero {τ : ℝ} (hτ : 0 < τ) (y : ℝ) : (τ : ℂ) + y * I + 1 ≠ 0 :=
  ne_zero_of_re_ne_zero (by rw [Complex.add_re, u_re, Complex.one_re]; linarith only [hτ])

theorem u_sub_ne_zero {τ : ℝ} (hτ : 0 < τ) (y : ℝ) {a : ℂ} (ha : a.re ≤ 0) :
    (τ : ℂ) + y * I - a ≠ 0 :=
  ne_zero_of_re_ne_zero (by rw [Complex.sub_re, u_re]; linarith only [hτ, ha])

/-! ### zero part -/

/-- Pointwise: the zero resolvent series is the centred ξ'/ξ difference times the kernel. -/
theorem zeroKernel_tsum (hRH : RiemannHypothesis) (t : ℝ) {τ x : ℝ} (hτ : 0 < τ) (y : ℝ) :
    (∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
        reciprocalResolventKernel ((ρ : ℂ) - (1 + (t : ℂ) * I)) x τ y) =
      (logDeriv riemannXi ((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)) -
          logDeriv riemannXi (1 + (t : ℂ) * I)) *
        ((x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * ((τ : ℂ) + y * I + 1))) := by
  have hs : 1 / 2 < ((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)).re := by
    rw [Complex.add_re, s0_re, u_re]; linarith only [hτ]
  have ht' : 1 / 2 < (1 + (t : ℂ) * I).re := by rw [s0_re]; norm_num
  rw [logDeriv_sub_eq_zeroSubtypeSeries_RH hRH hs ht', ← tsum_mul_right]
  apply tsum_congr
  intro ρ
  have hre := zeroShift_re hRH t ρ
  have hα : ((ρ : ℂ) - (1 + (t : ℂ) * I)).re < 0 := by rw [hre]; norm_num
  have ha : (ρ : ℂ) - (1 + (t : ℂ) * I) ≠ 0 := ne_zero_of_re_ne_zero hα.ne
  rw [General.reciprocalResolventKernel_eq hα hτ y,
    ← resolvent_kernel_algebra ha (u_ne_zero hτ y) (u_add_one_ne_zero hτ y)
      (u_sub_ne_zero hτ y hα.le)]
  have e1 : (1 + (t : ℂ) * I) + ((τ : ℂ) + y * I) - (ρ : ℂ) =
      (τ : ℂ) + y * I - ((ρ : ℂ) - (1 + (t : ℂ) * I)) := by ring
  have e2 : (1 + (t : ℂ) * I) - (ρ : ℂ) = -((ρ : ℂ) - (1 + (t : ℂ) * I)) := by ring
  rw [e1, e2, one_div (-((ρ : ℂ) - (1 + (t : ℂ) * I))), inv_neg, sub_neg_eq_add, ← one_div]
  ring

/-! ### gamma part -/

theorem kappa_re (t : ℝ) : (0 : ℝ) ≤ (2 + (t : ℂ) * I).re := by
  rw [Complex.add_re, tI_re]; norm_num

/-- Pointwise: the gamma pole series is minus the centred digamma difference times the kernel. -/
theorem gammaKernel_tsum (t : ℝ) {τ x : ℝ} (hτ : 0 < τ) (y : ℝ) :
    (∑' n : ℕ, reciprocalResolventKernel (Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) x τ y) =
      -((Complex.digamma (((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)) / 2 + 1) -
            Complex.digamma ((1 + (t : ℂ) * I) / 2 + 1)) / 2) *
        ((x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * ((τ : ℂ) + y * I + 1))) := by
  have hs : 0 < (((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)) / 2 + 1).re := by
    rw [Complex.add_re, Complex.div_ofNat_re, Complex.add_re, s0_re, u_re, Complex.one_re]
    linarith only [hτ]
  have ht' : 0 < ((1 + (t : ℂ) * I) / 2 + 1).re := by
    rw [Complex.add_re, Complex.div_ofNat_re, s0_re, Complex.one_re]; norm_num
  rw [Gamma.digamma_sub_eq_resolventSeries hs ht', ← tsum_div_const, ← tsum_neg, ← tsum_mul_right]
  apply tsum_congr
  intro n
  have hα : (Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n).re < 0 :=
    Gamma.reciprocalGammaPole_re_neg (kappa_re t) n
  have hp : Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n ≠ 0 := ne_zero_of_re_ne_zero hα.ne
  have hup := u_sub_ne_zero hτ y hα.le
  rw [General.reciprocalResolventKernel_eq hα hτ y,
    ← resolvent_kernel_algebra hp (u_ne_zero hτ y) (u_add_one_ne_zero hτ y) hup]
  congr 1
  have e1 : ((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)) / 2 + 1 + (n : ℂ) =
      ((τ : ℂ) + y * I - Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) / 2 := by
    rw [Gamma.reciprocalGammaPole]; ring
  have e2 : (1 + (t : ℂ) * I) / 2 + 1 + (n : ℂ) =
      (-Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) / 2 := by
    rw [Gamma.reciprocalGammaPole]; ring
  rw [e1, e2]
  field_simp
  ring

/-! ### the pole of ζ: one more resolvent term at α = -it (Re α = 0) -/

/-- The pole kernel x^u / (α (u+1) (u - α)) with α = -it. -/
noncomputable def poleKernel (t x τ y : ℝ) : ℂ :=
  (x : ℂ) ^ ((τ : ℂ) + y * I) /
    (-((t : ℂ) * I) * ((τ : ℂ) + y * I + 1) * ((τ : ℂ) + y * I - -((t : ℂ) * I)))

/-- Auxiliary kernel x^z/(z (z - β)), β = -1 + it, written with known Mellin kernels. -/
noncomputable def poleAux (t x τ y : ℝ) : ℂ :=
  -(1 / (-1 + (t : ℂ) * I)) *
      ((x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * ((τ : ℂ) + y * I + 1))) +
    ((-1 + (t : ℂ) * I) + 1) * reciprocalResolventKernel (-1 + (t : ℂ) * I) x τ y

theorem pole_algebra {α β z w v : ℂ} (hαβ : β = -1 - α) (hα : α ≠ 0) (hz : z ≠ 0)
    (hz1 : z + 1 ≠ 0) (hβ : β ≠ 0) (hzb : z - β ≠ 0) :
    (w * v) / (α * (z + α + 1) * (z + α - α)) =
      v / α * (-(1 / β) * (w / (z * (z + 1))) + (β + 1) * (w / (β * (z + 1) * (z - β)))) := by
  have h1 : z + α + 1 = z - β := by rw [hαβ]; ring
  have h2 : z + α - α = z := by ring
  have h3 : β + 1 = -α := by rw [hαβ]; ring
  rw [h1, h2, h3]
  field_simp
  rw [hαβ]
  ring

theorem beta_re (t : ℝ) : (-1 + (t : ℂ) * I).re = -1 := by
  rw [Complex.add_re, tI_re, Complex.neg_re, Complex.one_re, add_zero]

theorem beta_ne_neg_one {t : ℝ} (ht : t ≠ 0) : -1 + (t : ℂ) * I ≠ -1 := by
  intro h
  exact tI_ne_zero ht (by linear_combination h)

/-- The pole kernel is a constant times a translate of the auxiliary kernel. -/
theorem poleKernel_eq {t x τ : ℝ} (ht : t ≠ 0) (hx : 0 < x) (hτ : 0 < τ) (y : ℝ) :
    poleKernel t x τ y =
      (x : ℂ) ^ (-((t : ℂ) * I)) / -((t : ℂ) * I) * poleAux t x τ (y + t) := by
  have hβre : (-1 + (t : ℂ) * I).re < 0 := by rw [beta_re]; norm_num
  unfold poleKernel poleAux
  rw [General.reciprocalResolventKernel_eq hβre hτ (y + t)]
  have hz_eq : (τ : ℂ) + y * I = ((τ : ℂ) + ((y + t : ℝ) : ℂ) * I) + -((t : ℂ) * I) := by
    push_cast; ring
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [hz_eq, Complex.cpow_add _ _ hx0]
  have hz_eq' : (τ : ℂ) + ((y + t : ℝ) : ℂ) * I + -((t : ℂ) * I) + -((t : ℂ) * I) =
      (τ : ℂ) + ((y + t : ℝ) : ℂ) * I + -((t : ℂ) * I) + -((t : ℂ) * I) := rfl
  exact pole_algebra (by ring) (neg_ne_zero.mpr (tI_ne_zero ht)) (u_ne_zero hτ (y + t))
    (u_add_one_ne_zero hτ (y + t)) (ne_zero_of_re_ne_zero hβre.ne)
    (u_sub_ne_zero hτ (y + t) hβre.le)

theorem poleAux_integral {t x τ : ℝ} (ht : t ≠ 0) (hτ : 0 < τ) (hx : 1 < x) :
    MeasureTheory.Integrable (poleAux t x τ) ∧
      (2 * Real.pi)⁻¹ • (∫ y : ℝ, poleAux t x τ y) =
        ((x : ℂ) ^ (-1 + (t : ℂ) * I) - 1) / (-1 + (t : ℂ) * I) := by
  have hβre : (-1 + (t : ℂ) * I).re < 0 := by rw [beta_re]; norm_num
  have hβ : -1 + (t : ℂ) * I ≠ 0 := ne_zero_of_re_ne_zero hβre.ne
  have hβ1 : (-1 + (t : ℂ) * I) + 1 ≠ 0 := by
    have h : (-1 + (t : ℂ) * I) + 1 = (t : ℂ) * I := by ring
    rw [h]; exact tI_ne_zero ht
  obtain ⟨hG, hGI⟩ := General.reciprocalMellin_integrable_and_integral hτ hx
  have hK := General.integrable_reciprocalResolventKernel (α := -1 + (t : ℂ) * I) hβre hτ
    (zero_lt_one.trans hx)
  have hKI := General.integral_reciprocalResolventKernel_eq hβre (beta_ne_neg_one ht) hτ hx
  refine ⟨(hG.const_mul _).add (hK.const_mul _), ?_⟩
  unfold poleAux
  rw [MeasureTheory.integral_add (hG.const_mul _) (hK.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, smul_add,
    ← mul_smul_comm, ← mul_smul_comm, hGI, hKI]
  field_simp
  ring

theorem poleKernel_integral {t x τ : ℝ} (ht : t ≠ 0) (hτ : 0 < τ) (hx : 1 < x) :
    MeasureTheory.Integrable (poleKernel t x τ) ∧
      (2 * Real.pi)⁻¹ • (∫ y : ℝ, poleKernel t x τ y) =
        ((x : ℂ) ^ (-((t : ℂ) * I)) - (x : ℂ)⁻¹) / (-((t : ℂ) * I) * (-((t : ℂ) * I) + 1)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  obtain ⟨hA, hAI⟩ := poleAux_integral ht hτ hx
  have hfun : poleKernel t x τ = fun y ↦
      (x : ℂ) ^ (-((t : ℂ) * I)) / -((t : ℂ) * I) * poleAux t x τ (y + t) :=
    funext (poleKernel_eq ht hx0 hτ)
  refine ⟨by rw [hfun]; exact (hA.comp_add_right t).const_mul _, ?_⟩
  rw [hfun, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add_right_eq_self (poleAux t x τ) t, ← mul_smul_comm, hAI]
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hv : (x : ℂ) ^ (-((t : ℂ) * I)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hxc)
  have hprod : (x : ℂ) ^ (-((t : ℂ) * I)) * (x : ℂ) ^ (-1 + (t : ℂ) * I) = (x : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ hxc, show -((t : ℂ) * I) + (-1 + (t : ℂ) * I) = -1 by ring,
      Complex.cpow_neg_one]
  have hb : (x : ℂ) ^ (-1 + (t : ℂ) * I) = (x : ℂ)⁻¹ / (x : ℂ) ^ (-((t : ℂ) * I)) := by
    rw [eq_div_iff hv, mul_comm, hprod]
  have hα : -((t : ℂ) * I) ≠ 0 := neg_ne_zero.mpr (tI_ne_zero ht)
  have hβ : -1 + (t : ℂ) * I ≠ 0 := ne_zero_of_re_ne_zero (by rw [beta_re]; norm_num)
  have hα1 : -((t : ℂ) * I) + 1 ≠ 0 := by
    intro h; exact hβ (by linear_combination -h)
  rw [hb]
  field_simp
  ring

/-! ### pointwise decomposition and the exact formula -/

theorem s0_ne_one {t : ℝ} (ht : t ≠ 0) : (1 + (t : ℂ) * I) ≠ 1 := by
  intro h
  exact tI_ne_zero ht (by linear_combination h)

/-- Pointwise decomposition of the arithmetic integrand. -/
theorem arithIntegrand_eq (hRH : RiemannHypothesis) {t x τ : ℝ} (ht : t ≠ 0) (hτ : 0 < τ)
    (y : ℝ) :
    arithIntegrand t x τ y =
      -logDeriv riemannZeta (1 + (t : ℂ) * I) *
          ((x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * ((τ : ℂ) + y * I + 1))) -
        (∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
          reciprocalResolventKernel ((ρ : ℂ) - (1 + (t : ℂ) * I)) x τ y) +
        poleKernel t x τ y -
        ∑' n : ℕ, reciprocalResolventKernel (Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n) x τ y := by
  have hs : 1 < ((1 + (t : ℂ) * I) + ((τ : ℂ) + y * I)).re := by
    rw [Complex.add_re, s0_re, u_re]; linarith only [hτ]
  have h1 := logDeriv_eq_pole_gamma_zeta_of_one_lt_re hs
  have h0 := logDeriv_eq_pole_gamma_zeta_of_regular (s := 1 + (t : ℂ) * I)
    (by rw [s0_re]; norm_num) (s0_ne_one ht) (riemannZeta_ne_zero_of_one_le_re (by rw [s0_re]))
  have hα : -((t : ℂ) * I) ≠ 0 := neg_ne_zero.mpr (tI_ne_zero ht)
  have hαre : (-((t : ℂ) * I)).re ≤ 0 := by rw [Complex.neg_re, tI_re, neg_zero]
  have hP : poleKernel t x τ y =
      (1 / ((τ : ℂ) + y * I - -((t : ℂ) * I)) + 1 / -((t : ℂ) * I)) *
        ((x : ℂ) ^ ((τ : ℂ) + y * I) / (((τ : ℂ) + y * I) * ((τ : ℂ) + y * I + 1))) := by
    rw [resolvent_kernel_algebra hα (u_ne_zero hτ y) (u_add_one_ne_zero hτ y)
      (u_sub_ne_zero hτ y hαre), poleKernel]
  have e1 : (1 + (t : ℂ) * I) + ((τ : ℂ) + y * I) - 1 = (τ : ℂ) + y * I - -((t : ℂ) * I) := by
    ring
  have e2 : (1 + (t : ℂ) * I) - 1 = -(-((t : ℂ) * I)) := by ring
  rw [e1] at h1
  rw [e2] at h0
  rw [zeroKernel_tsum hRH t hτ y, gammaKernel_tsum t hτ y, hP, h1, h0, arithIntegrand]
  simp only [one_div, inv_neg]
  ring

/-- **Exact reciprocal formula at s₀ = 1 + it** (complex form, x > 1, t ≠ 0, under RH). -/
theorem recSum_formula (hRH : RiemannHypothesis) {t x : ℝ} (ht : t ≠ 0) (hx : 1 < x) :
    recSum t x =
      -logDeriv riemannZeta (1 + (t : ℂ) * I) * (1 - (x : ℂ)⁻¹) -
        (∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
          (((x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I)) - (x : ℂ)⁻¹) /
            (((ρ : ℂ) - (1 + (t : ℂ) * I)) * (((ρ : ℂ) - (1 + (t : ℂ) * I)) + 1)))) +
        ((x : ℂ) ^ (-((t : ℂ) * I)) - (x : ℂ)⁻¹) / (-((t : ℂ) * I) * (-((t : ℂ) * I) + 1)) -
        ∑' n : ℕ, Gamma.reciprocalGammaResidue (2 + (t : ℂ) * I) n x := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hτ : (0 : ℝ) < 1 := one_pos
  have hαz : ∀ ρ : Zero, ((ρ : ℂ) - (1 + (t : ℂ) * I)).re < 0 := fun ρ ↦ by
    rw [zeroShift_re hRH t ρ]; norm_num
  have haz : ∀ ρ : Zero, (ρ : ℂ) - (1 + (t : ℂ) * I) ≠ -1 := fun ρ h ↦ by
    have hh := congrArg Complex.re h
    rw [zeroShift_re hRH t ρ, Complex.neg_re, Complex.one_re] at hh
    norm_num at hh
  have hm := summable_power_mass hRH t (p := 3 / 2) (by norm_num)
  obtain ⟨hB, hBI⟩ := General.reciprocalMellin_integrable_and_integral hτ hx
  have hZ := General.integrable_tsum_reciprocalResolventKernel
    (fun ρ : Zero ↦ (ρ : ℂ) - (1 + (t : ℂ) * I)) (fun ρ ↦ analyticOrderNatAt riemannXi (ρ : ℂ))
    hαz hτ hx0 hm
  have hZI := General.reciprocalResolvent_integral_tsum
    (fun ρ : Zero ↦ (ρ : ℂ) - (1 + (t : ℂ) * I)) (fun ρ ↦ analyticOrderNatAt riemannXi (ρ : ℂ))
    hαz haz hτ hx hm
  obtain ⟨hP, hPI⟩ := poleKernel_integral ht hτ hx
  have hG := Gamma.integrable_reciprocalGammaPoleSeries (kappa_re t) hτ hx0
  have hGI := Gamma.integral_tsum_reciprocalGammaPole_eq (kappa_re t) hτ hx
  have hI1 : MeasureTheory.Integrable (fun y : ℝ ↦
      -logDeriv riemannZeta (1 + (t : ℂ) * I) *
          ((x : ℂ) ^ (((1 : ℝ) : ℂ) + y * I) /
            ((((1 : ℝ) : ℂ) + y * I) * (((1 : ℝ) : ℂ) + y * I + 1))) -
        ∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
          reciprocalResolventKernel ((ρ : ℂ) - (1 + (t : ℂ) * I)) x 1 y) :=
    (hB.const_mul (-logDeriv riemannZeta (1 + (t : ℂ) * I))).sub hZ
  have hI2 : MeasureTheory.Integrable (fun y : ℝ ↦
      -logDeriv riemannZeta (1 + (t : ℂ) * I) *
          ((x : ℂ) ^ (((1 : ℝ) : ℂ) + y * I) /
            ((((1 : ℝ) : ℂ) + y * I) * (((1 : ℝ) : ℂ) + y * I + 1))) -
        (∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
          reciprocalResolventKernel ((ρ : ℂ) - (1 + (t : ℂ) * I)) x 1 y) +
        poleKernel t x 1 y) := hI1.add hP
  rw [recSum_eq_integral hx0 hτ]
  simp only [arithIntegrand_eq hRH ht hτ]
  rw [MeasureTheory.integral_sub hI2 hG, MeasureTheory.integral_add hI1 hP,
    MeasureTheory.integral_sub (hB.const_mul (-logDeriv riemannZeta (1 + (t : ℂ) * I))) hZ,
    MeasureTheory.integral_const_mul, smul_sub, smul_add, smul_sub, ← mul_smul_comm, hBI, hZI, hPI,
    hGI]

end LittlewoodZetaOne.Parts.CoreRecB

#print axioms LittlewoodZetaOne.Parts.CoreRecB.recSum_formula
