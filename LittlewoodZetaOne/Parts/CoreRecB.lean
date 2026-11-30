/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are copied or adapted from mizar/PseudoPrimeLean
(https://github.com/mizar/PseudoPrimeLean, commit c6794791eec24f296a3cead936ecf190d997565a),
Copyright (c) 2026 Mizar, Apache License 2.0; source files:
  PseudoPrime/LLS/Extensions/CompletedReciprocalFormula.lean
  PseudoPrime/LLS/Extensions/ReciprocalGammaFormula.lean
(vendored in this repository). Changes made by Touko Ursin on 2026-11-30:
the argument is specialised to `ζ(s+it)`, with the extra term of the pole of `ζ`.
-/
import LittlewoodZetaOne.Parts.CoreRecB.Mellin

/-!
# (Z2): the reciprocal formula at s₀ = 1 + it  (CoreRecB, main file)

From recSum_formula (Mellin.lean):

  recSum t x = -ζ'/ζ(s₀)(1 - 1/x) - Σ_ρ m_ρ (x^a - 1/x)/(a(a+1)) + (x^α - 1/x)/(α(α+1))
               - Σ_n (x^p - 1/x)/(p(p+1)),   a = ρ - s₀, α = -it, p = -(3 + it + 2n).

Under RH a(a+1) = -|a|², so the zero sum is Z/x - S with |S| ≤ Z/√x; the gamma sum is
T - (1/x) D with D = (ψ((3+it)/2) - ψ(1+it/2))/2, Re D = gammaTerm t - gammaTerm₀ t,
|T| ≤ 2/x³; the pole term is bounded by 2/t². Together with (Z0) this is (Z2).

The shape of the argument follows PseudoPrime/LLS/Extensions/CompletedReciprocalFormula.lean
and ReciprocalGammaFormula.lean (mizar/PseudoPrimeLean, Apache-2.0).
-/

open Complex
open PseudoPrime.AnalyticNumberTheory
open PseudoPrime.AnalyticNumberTheory.RiemannXi

namespace LittlewoodZetaOne.Parts.CoreRecB

/-! ### the zero sum -/

theorem mul_add_one_of_re {a : ℂ} (ha : a.re = -(1 / 2)) :
    a * (a + 1) = -((‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      Complex.neg_re, Complex.ofReal_re, ha, add_zero]
    ring
  · simp only [Complex.mul_im, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
      Complex.neg_im, Complex.ofReal_im, ha, add_zero, neg_zero]
    ring

theorem zero_residue_eq {a : ℂ} (ha : a.re = -(1 / 2)) (m : ℝ) (w v : ℂ) :
    (m : ℂ) * ((w - v) / (a * (a + 1))) = ((m / ‖a‖ ^ 2 : ℝ) : ℂ) * (v - w) := by
  rw [mul_add_one_of_re ha, div_neg, Complex.ofReal_div]
  ring

/-- The weight m_ρ / |s₀ - ρ|² of a zero. -/
noncomputable def zeroWeight (t : ℝ) (ρ : Zero) : ℝ :=
  (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2

/-- The oscillating zero sum S = Σ_ρ μ_ρ x^(ρ - s₀). -/
noncomputable def zeroOsc (t x : ℝ) : ℂ :=
  ∑' ρ : Zero, (zeroWeight t ρ : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I))

theorem zeroWeight_nonneg (t : ℝ) (ρ : Zero) : 0 ≤ zeroWeight t ρ :=
  div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem hasSum_zeroWeight (hRH : RiemannHypothesis) (t : ℝ) :
    HasSum (zeroWeight t) (zeroMassAt t) :=
  hasSum_zeroMassAt hRH t

theorem norm_zeroOsc_term (hRH : RiemannHypothesis) (t : ℝ) {x : ℝ} (hx : 0 < x) (ρ : Zero) :
    ‖(zeroWeight t ρ : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I))‖ =
      zeroWeight t ρ * (Real.sqrt x)⁻¹ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zeroWeight_nonneg t ρ),
    Complex.norm_cpow_eq_rpow_re_of_pos hx, zeroShift_re hRH t ρ, Real.rpow_neg hx.le,
    ← Real.sqrt_eq_rpow]

theorem summable_zeroOsc_term (hRH : RiemannHypothesis) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    Summable (fun ρ : Zero ↦
      (zeroWeight t ρ : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I))) :=
  Summable.of_norm_bounded ((hasSum_zeroWeight hRH t).mul_right (Real.sqrt x)⁻¹).summable
    (fun ρ ↦ (norm_zeroOsc_term hRH t hx ρ).le)

/-- |S| ≤ Z/√x. -/
theorem norm_zeroOsc_le (hRH : RiemannHypothesis) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖zeroOsc t x‖ ≤ zeroMassAt t / Real.sqrt x := by
  rw [div_eq_mul_inv]
  exact tsum_of_norm_bounded ((hasSum_zeroWeight hRH t).mul_right (Real.sqrt x)⁻¹)
    (fun ρ ↦ (norm_zeroOsc_term hRH t hx ρ).le)

/-- Under RH the zero residues sum to Z/x - S. -/
theorem tsum_zeroResidue (hRH : RiemannHypothesis) (t : ℝ) {x : ℝ} (hx : 0 < x) :
    (∑' ρ : Zero, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℂ) *
        (((x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I)) - (x : ℂ)⁻¹) /
          (((ρ : ℂ) - (1 + (t : ℂ) * I)) * (((ρ : ℂ) - (1 + (t : ℂ) * I)) + 1)))) =
      (zeroMassAt t : ℂ) * (x : ℂ)⁻¹ - zeroOsc t x := by
  have h1 : HasSum (fun ρ : Zero ↦ (zeroWeight t ρ : ℂ) * (x : ℂ)⁻¹)
      ((zeroMassAt t : ℂ) * (x : ℂ)⁻¹) :=
    (Complex.hasSum_ofReal.mpr (hasSum_zeroWeight hRH t)).mul_right _
  have h2 := (summable_zeroOsc_term hRH t hx).hasSum
  refine Eq.trans (tsum_congr fun ρ ↦ ?_) (h1.sub h2).tsum_eq
  show _ = (zeroWeight t ρ : ℂ) * (x : ℂ)⁻¹ -
    (zeroWeight t ρ : ℂ) * (x : ℂ) ^ ((ρ : ℂ) - (1 + (t : ℂ) * I))
  rw [← Complex.ofReal_natCast, zero_residue_eq (zeroShift_re hRH t ρ), zeroWeight, norm_sub_rev,
    mul_sub]

/-- A real number bounded by Z/sx is θ/sx · Z with |θ| ≤ 1.
(adapted from PseudoPrime/LLS/Extensions/CompletedReciprocalFormula.lean
(mizar/PseudoPrimeLean, Apache-2.0)) -/
theorem exists_theta {Z sx r : ℝ} (hZ : 0 ≤ Z) (hsx : 0 < sx) (h : |r| ≤ Z / sx) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧ r = θ / sx * Z := by
  by_cases hZ0 : Z = 0
  · refine ⟨0, by norm_num, ?_⟩
    rw [hZ0, zero_div] at h
    rw [abs_nonpos_iff.mp h, zero_div, zero_mul]
  · have hZp : 0 < Z := lt_of_le_of_ne hZ (Ne.symm hZ0)
    have hB : 0 < Z / sx := div_pos hZp hsx
    have hsx0 : sx ≠ 0 := hsx.ne'
    refine ⟨r / (Z / sx), ?_, ?_⟩
    · rw [abs_div, abs_of_pos hB]; exact (div_le_one hB).mpr h
    · field_simp

/-! ### the gamma (trivial zero) sum -/

/-- The poles p_n = -(3 + it + 2n). -/
noncomputable abbrev gp (t : ℝ) (n : ℕ) : ℂ := Gamma.reciprocalGammaPole (2 + (t : ℂ) * I) n

theorem gp_re (t : ℝ) (n : ℕ) : (gp t n).re = -((3 + 2 * n : ℕ) : ℝ) := by
  show (-(1 + (2 + (t : ℂ) * I) + 2 * (n : ℂ))).re = _
  simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
    Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero, sub_self]
  push_cast
  ring

theorem gp_re_le (t : ℝ) (n : ℕ) : (gp t n).re ≤ -3 := by
  rw [gp_re]
  push_cast
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

theorem gp_ne_neg_one (t : ℝ) (n : ℕ) : gp t n ≠ -1 := by
  intro h
  have := gp_re_le t n
  rw [h] at this
  norm_num at this

theorem three_le_norm_gp (t : ℝ) (n : ℕ) : 3 ≤ ‖gp t n‖ := by
  have h1 := Complex.abs_re_le_norm (gp t n)
  have h2 := gp_re_le t n
  rw [abs_of_nonpos (by linarith)] at h1
  linarith

theorem two_le_norm_gp_add_one (t : ℝ) (n : ℕ) : 2 ≤ ‖gp t n + 1‖ := by
  have h1 := Complex.abs_re_le_norm (gp t n + 1)
  have h2 := gp_re_le t n
  rw [Complex.add_re, Complex.one_re, abs_of_nonpos (by linarith)] at h1
  linarith

theorem norm_cpow_gp_le {x : ℝ} (hx : 2 ≤ x) (t : ℝ) (n : ℕ) :
    ‖(x : ℂ) ^ gp t n‖ ≤ (x ^ 3)⁻¹ * (1 / 4) ^ n := by
  have hx0 : 0 < x := by linarith
  have h4 : (4 : ℝ) ≤ x ^ 2 := by nlinarith
  have h5 : ((x ^ 2) ^ n)⁻¹ ≤ ((4 : ℝ) ^ n)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) h4 n)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, gp_re, Real.rpow_neg hx0.le, Real.rpow_natCast,
    pow_add, pow_mul, mul_inv, one_div, inv_pow]
  exact mul_le_mul_of_nonneg_left h5 (by positivity)

/-- T = Σ_n x^(p_n)/(p_n(p_n+1)). -/
noncomputable def gammaTail (t x : ℝ) : ℂ :=
  ∑' n : ℕ, (x : ℂ) ^ gp t n / (gp t n * (gp t n + 1))

theorem gammaTail_term_le {x : ℝ} (hx : 2 ≤ x) (t : ℝ) (n : ℕ) :
    ‖(x : ℂ) ^ gp t n / (gp t n * (gp t n + 1))‖ ≤ (x ^ 3)⁻¹ * (1 / 4) ^ n / 6 := by
  have hx0 : 0 < x := by linarith
  rw [norm_div, norm_mul]
  exact div_le_div₀ (by positivity) (norm_cpow_gp_le hx t n) (by norm_num)
    (by nlinarith [three_le_norm_gp t n, two_le_norm_gp_add_one t n])

theorem hasSum_gammaMajorant (x : ℝ) :
    HasSum (fun n : ℕ ↦ (x ^ 3)⁻¹ * (1 / 4 : ℝ) ^ n / 6) ((x ^ 3)⁻¹ * (1 - 1 / 4)⁻¹ / 6) :=
  ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).div_const _

theorem summable_gammaTail_term {x : ℝ} (hx : 2 ≤ x) (t : ℝ) :
    Summable (fun n : ℕ ↦ (x : ℂ) ^ gp t n / (gp t n * (gp t n + 1))) :=
  Summable.of_norm_bounded (hasSum_gammaMajorant x).summable (gammaTail_term_le hx t)

/-- |T| ≤ 2/x³ (in fact (2/9)/x³). -/
theorem norm_gammaTail_le {x : ℝ} (hx : 2 ≤ x) (t : ℝ) : ‖gammaTail t x‖ ≤ 2 / x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have h := tsum_of_norm_bounded (hasSum_gammaMajorant x) (gammaTail_term_le hx t)
  have e : (x ^ 3)⁻¹ * (1 - 1 / 4 : ℝ)⁻¹ / 6 = 2 / 9 * (x ^ 3)⁻¹ := by ring
  have hi : 0 ≤ (x ^ 3)⁻¹ := by positivity
  rw [e] at h
  rw [div_eq_mul_inv]
  exact h.trans (by linarith)

theorem bpt_re (t : ℝ) : (1 + (t : ℂ) * I / 2).re = 1 := by
  simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    zero_div, add_zero]

theorem cpt_re (t : ℝ) : ((3 + (t : ℂ) * I) / 2).re = 3 / 2 := by
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
    add_zero]

theorem partial_fraction {b c : ℂ} (hb : b ≠ 0) (hc : c ≠ 0) (hbc : c = b + 1 / 2) :
    1 / ((-(2 * c)) * (-(2 * b))) = 1 / 2 * (1 / b - 1 / c) := by
  have h : 1 / b - 1 / c = (1 / 2) / (b * c) := by
    rw [div_sub_div _ _ hb hc, hbc]
    congr 1
    ring
  rw [h]
  field_simp

/-- D = (ψ((3+it)/2) - ψ(1+it/2))/2. -/
noncomputable def gammaConst (t : ℝ) : ℂ :=
  1 / 2 * (Complex.digamma ((3 + (t : ℂ) * I) / 2) - Complex.digamma (1 + (t : ℂ) * I / 2))

theorem hasSum_gammaConst (t : ℝ) :
    HasSum (fun n : ℕ ↦ 1 / (gp t n * (gp t n + 1))) (gammaConst t) := by
  have hc : 0 < ((3 + (t : ℂ) * I) / 2).re := by rw [cpt_re]; norm_num
  have hb : 0 < (1 + (t : ℂ) * I / 2).re := by rw [bpt_re]; norm_num
  have h : HasSum (fun n : ℕ ↦ 1 / ((1 + (t : ℂ) * I / 2) + n) - 1 / (((3 + (t : ℂ) * I) / 2) + n))
      (Complex.digamma ((3 + (t : ℂ) * I) / 2) - Complex.digamma (1 + (t : ℂ) * I / 2)) := by
    rw [Gamma.digamma_sub_eq_resolventSeries hc hb]
    exact (Gamma.summable_resolventDifference hb.le hc.le).hasSum
  have hf : (fun n : ℕ ↦ 1 / (gp t n * (gp t n + 1))) = fun n : ℕ ↦
      1 / 2 * (1 / ((1 + (t : ℂ) * I / 2) + n) - 1 / (((3 + (t : ℂ) * I) / 2) + n)) := by
    funext n
    have hbn : (1 + (t : ℂ) * I / 2) + (n : ℂ) ≠ 0 := by
      apply ne_zero_of_re_ne_zero
      rw [Complex.add_re, Complex.natCast_re, bpt_re]
      positivity
    have hcn : ((3 + (t : ℂ) * I) / 2) + (n : ℂ) ≠ 0 := by
      apply ne_zero_of_re_ne_zero
      rw [Complex.add_re, Complex.natCast_re, cpt_re]
      positivity
    have hp : gp t n = -(2 * (((3 + (t : ℂ) * I) / 2) + (n : ℂ))) := by
      show -(1 + (2 + (t : ℂ) * I) + 2 * (n : ℂ)) = _
      ring
    have hp1 : gp t n + 1 = -(2 * ((1 + (t : ℂ) * I / 2) + (n : ℂ))) := by
      rw [hp]; ring
    rw [hp1, hp]
    exact partial_fraction hbn hcn (by ring)
  rw [hf]
  exact h.mul_left (1 / 2)

/-- The gamma residues sum to T - D/x. -/
theorem tsum_gammaResidue {x : ℝ} (hx : 2 ≤ x) (t : ℝ) :
    (∑' n : ℕ, Gamma.reciprocalGammaResidue (2 + (t : ℂ) * I) n x) =
      gammaTail t x - (x : ℂ)⁻¹ * gammaConst t := by
  have hT := (summable_gammaTail_term hx t).hasSum
  have hD := (hasSum_gammaConst t).mul_left ((x : ℂ)⁻¹)
  refine Eq.trans (tsum_congr fun n ↦ ?_) (hT.sub hD).tsum_eq
  show Gamma.reciprocalGammaResidue (2 + (t : ℂ) * I) n x =
    (x : ℂ) ^ gp t n / (gp t n * (gp t n + 1)) - (x : ℂ)⁻¹ * (1 / (gp t n * (gp t n + 1)))
  rw [Gamma.reciprocalGammaResidue, if_neg (gp_ne_neg_one t n)]
  ring

theorem gammaConst_re (t : ℝ) : (gammaConst t).re = gammaTerm t - gammaTerm₀ t := by
  have h2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [gammaConst, h2, Complex.re_ofReal_mul, Complex.sub_re, Complex.digamma_def]
  unfold gammaTerm gammaTerm₀
  ring

/-! ### the pole term -/

/-- P = (x^(-it) - 1/x)/((-it)(1-it)). -/
noncomputable def polePart (t x : ℝ) : ℂ :=
  ((x : ℂ) ^ (-((t : ℂ) * I)) - (x : ℂ)⁻¹) / (-((t : ℂ) * I) * (-((t : ℂ) * I) + 1))

theorem norm_polePart_le {t x : ℝ} (ht : t ≠ 0) (hx : 2 ≤ x) : ‖polePart t x‖ ≤ 2 / t ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h0 : (-((t : ℂ) * I)).re = 0 := by simp
  have h1 : ‖(x : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, h0, Real.rpow_zero]
  have h2 : ‖(x : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx0.le]
    exact inv_le_one_of_one_le₀ (by linarith)
  have h3 : ‖-((t : ℂ) * I)‖ = |t| := by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h4 : |t| ≤ ‖-((t : ℂ) * I) + 1‖ := by
    have h := Complex.abs_im_le_norm (-((t : ℂ) * I) + 1)
    have him : (-((t : ℂ) * I) + 1).im = -t := by simp
    rwa [him, abs_neg] at h
  have htp : 0 < |t| := abs_pos.mpr ht
  have hnum : ‖(x : ℂ) ^ (-((t : ℂ) * I)) - (x : ℂ)⁻¹‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith)
  rw [polePart, norm_div, norm_mul, h3]
  calc ‖(x : ℂ) ^ (-((t : ℂ) * I)) - (x : ℂ)⁻¹‖ / (|t| * ‖-((t : ℂ) * I) + 1‖)
      ≤ 2 / (|t| * |t|) :=
        div_le_div₀ (by norm_num) hnum (mul_pos htp htp) (mul_le_mul_of_nonneg_left h4 htp.le)
    _ = 2 / t ^ 2 := by rw [← sq, sq_abs]

/-! ### assembly -/

/-- The exact reciprocal formula in closed form. -/
theorem recSum_closed (hRH : RiemannHypothesis) {t x : ℝ} (ht : t ≠ 0) (hx : 2 ≤ x) :
    recSum t x =
      -logDeriv riemannZeta (1 + (t : ℂ) * I) * (1 - ((x⁻¹ : ℝ) : ℂ)) -
          ((zeroMassAt t : ℂ) * ((x⁻¹ : ℝ) : ℂ) - zeroOsc t x) + polePart t x -
        (gammaTail t x - ((x⁻¹ : ℝ) : ℂ) * gammaConst t) := by
  rw [recSum_formula hRH ht (by linarith), tsum_zeroResidue hRH t (by linarith),
    tsum_gammaResidue hx t, Complex.ofReal_inv]
  rfl

/-- **(Z2)** for every t ≠ 0. -/
theorem coreZ2_of_ne (hRH : RiemannHypothesis) {t : ℝ} (ht : t ≠ 0) :
    CoreZ2 t (zeroMassAt t) := by
  unfold CoreZ2
  intro x hx
  have hx0 : 0 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hSre : |-(zeroOsc t x).re| ≤ zeroMassAt t / Real.sqrt x := by
    rw [abs_neg]
    exact (Complex.abs_re_le_norm _).trans (norm_zeroOsc_le hRH t hx0)
  obtain ⟨θ, hθ1, hθ⟩ := exists_theta (zeroMassAt_nonneg t) hsx hSre
  refine ⟨θ, -(polePart t x).re + (gammaTail t x).re, hθ1, ?_, ?_⟩
  · have h1 := abs_le.mp ((Complex.abs_re_le_norm (polePart t x)).trans (norm_polePart_le ht hx))
    have h2 := abs_le.mp ((Complex.abs_re_le_norm (gammaTail t x)).trans (norm_gammaTail_le hx t))
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have hre := congrArg Complex.re (recSum_closed hRH ht hx)
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.neg_im,
      mul_zero, zero_mul, sub_zero, sub_self] at hre
    have hR : (logDeriv riemannZeta (1 + (t : ℂ) * I)).re = zeroMassAt t / 2 - gammaTerm t :=
      coreZ0_of_ne hRH ht
    have hD := gammaConst_re t
    rw [hre]
    linear_combination hθ - x⁻¹ * hR - x⁻¹ * hD

/-- **(Z2)** in the form of `CoreZ2` (`Defs.lean`), for t ≥ 1; this is what `Main.lean` uses. -/
theorem coreZ2 (hRH : RiemannHypothesis) {t : ℝ} (ht : 1 ≤ t) : CoreZ2 t (zeroMassAt t) :=
  coreZ2_of_ne hRH (by linarith only [ht])

end LittlewoodZetaOne.Parts.CoreRecB
