/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Parts of this file are copied or adapted from mizar/PseudoPrimeLean
(https://github.com/mizar/PseudoPrimeLean, commit c6794791eec24f296a3cead936ecf190d997565a),
Copyright (c) 2026 Mizar, Apache License 2.0; source files:
  PseudoPrime/AnalyticNumberTheory/RiemannXi/ShiftedZeros.lean
(vendored in this repository). Changes made by Touko Ursin on 2026-11-30:
the lemma on the analytic order of a translate of `ξ` is adapted to the form needed here.
-/
import LittlewoodZetaOne.Parts.CoreRecB.ZeroMass
import PseudoPrime.LLS.Extensions.PaperDefinitions

/-!
# The GeneralLFunction data of ζ(s + it)  (CoreRecB, side file)

The data degree 1, conductor 1, shift 2 + it, L s = ζ(s + it), completed s = ξ(s + it) is not
admissible (pole of L at 1 - it), so the Extensions lemmas are not used in the proofs of
(Z0)/(Z2). This file only records the two identifications
gammaLogDerivativeAtOne = gammaTerm t and (under RH) zeroMass = zeroMassAt t.
-/

open Complex
open PseudoPrime.AnalyticNumberTheory
open PseudoPrime.AnalyticNumberTheory.RiemannXi
open PseudoPrime.LLS.Extensions

namespace LittlewoodZetaOne.Parts.CoreRecB

/-- The general L-function data of s ↦ ζ(s + it). -/
noncomputable def zetaShiftData (t : ℝ) : GeneralLFunction where
  degree := 1
  conductor := 1
  shift := fun _ ↦ 2 + (t : ℂ) * I
  root := fun p _ ↦ twist t p
  coefficient := twist t
  L := fun s ↦ riemannZeta (s + (t : ℂ) * I)
  completed := fun s ↦ riemannXi (s + (t : ℂ) * I)

theorem gammaLogDerivativeAtOne_zetaShiftData (t : ℝ) :
    (zetaShiftData t).gammaLogDerivativeAtOne = gammaTerm t := by
  have h : (1 + (2 + (t : ℂ) * I)) / 2 = (3 + (t : ℂ) * I) / 2 := by ring
  show Real.log (((1 : ℕ) : ℝ) / Real.pi ^ 1) / 2 +
      (∑ _j : Fin 1, (logDeriv Complex.Gamma ((1 + (2 + (t : ℂ) * I)) / 2)).re) / 2 =
    -Real.log Real.pi / 2 + (logDeriv Complex.Gamma ((3 + (t : ℂ) * I) / 2)).re / 2
  rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul, Nat.cast_one,
    pow_one, one_div, Real.log_inv]

/-- Translation preserves the analytic order of ξ.
(adapted from PseudoPrime/AnalyticNumberTheory/RiemannXi/ShiftedZeros.lean
(mizar/PseudoPrimeLean, Apache-2.0)) -/
theorem translated_analyticOrderNatAt (c s : ℂ) :
    analyticOrderNatAt (fun z : ℂ ↦ riemannXi (z + c)) s = analyticOrderNatAt riemannXi (s + c) := by
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ z + c) s := analyticAt_id.add analyticAt_const
  have hd : deriv (fun z : ℂ ↦ z + c) s ≠ 0 :=
    (((hasDerivAt_id s).add_const c).deriv).trans_ne one_ne_zero
  have h : analyticOrderAt (fun z : ℂ ↦ riemannXi (z + c)) s = analyticOrderAt riemannXi (s + c) :=
    analyticOrderAt_comp_of_deriv_ne_zero (f := riemannXi) ha hd
  rw [analyticOrderNatAt, h]
  rfl

theorem norm_one_sub_sq_of_re {z : ℂ} (h : z.re = 1 / 2) : ‖(1 : ℂ) - z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, h]
  ring

/-- Under RH the zero mass of the data is the zero mass at s₀ = 1 + it. -/
theorem zeroMass_zetaShiftData (hRH : RiemannHypothesis) (t : ℝ) :
    (zetaShiftData t).zeroMass = zeroMassAt t := by
  let e : (zetaShiftData t).Zero ≃ Zero :=
    { toFun := fun ρ ↦ ⟨(ρ : ℂ) + (t : ℂ) * I, ρ.property⟩
      invFun := fun ρ ↦ ⟨(ρ : ℂ) - (t : ℂ) * I, by
        show riemannXi ((ρ : ℂ) - (t : ℂ) * I + (t : ℂ) * I) = 0
        rw [sub_add_cancel]
        exact ρ.property⟩
      left_inv := fun ρ ↦ Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun ρ ↦ Subtype.ext (sub_add_cancel _ _) }
  refine Eq.trans (tsum_congr fun ρ ↦ ?_)
    (e.tsum_eq (fun ρ : Zero ↦
      (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2))
  show (analyticOrderNatAt (fun s : ℂ ↦ riemannXi (s + (t : ℂ) * I)) (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 =
    (analyticOrderNatAt riemannXi ((ρ : ℂ) + (t : ℂ) * I) : ℝ) /
      ‖(1 + (t : ℂ) * I) - ((ρ : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hz : riemannXi ((ρ : ℂ) + (t : ℂ) * I) = 0 := ρ.property
  have hre : (ρ : ℂ).re = 1 / 2 := by
    have h := xi_zero_re_eq_half_of_riemannHypothesis hRH hz
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] using h
  rw [translated_analyticOrderNatAt, add_sub_add_right_eq_sub, norm_one_sub_sq_of_re hre]

end LittlewoodZetaOne.Parts.CoreRecB

#print axioms LittlewoodZetaOne.Parts.CoreRecB.gammaLogDerivativeAtOne_zetaShiftData
#print axioms LittlewoodZetaOne.Parts.CoreRecB.zeroMass_zetaShiftData
