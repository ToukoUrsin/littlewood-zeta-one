/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LittlewoodZetaOne.Parts.CoreRec.Final

/-!
# CoreRec: zero mass, (Z0) and the reciprocal formula (Z2), second proof

Not used by the main theorem, which takes (Z0) from `CoreLogA` and (Z2) from `CoreRecB`.

Direct zeta-specific route (no GeneralLFunction / IsAdmissible):

* Mass.lean: summable_zeroMassAt, zeroMassAt_nonneg, re_logDeriv_riemannXi_at, coreZ0.
* Mellin.lean: recSum_eq_residues, the exact residue formula for recSum t x (t nonzero, x > 1),
  by termwise Mellin inversion of xi'/xi = pole + gamma + zeta'/zeta along a vertical line.
* Final.lean: real parts and bounds, coreZ2.

The theorems take hRH : RiemannHypothesis as a hypothesis; the versions below apply the axiom.
-/

namespace LittlewoodZetaOne.Parts.CoreRec

/-- Summability of the zero mass, with RH taken from the upstream axiom. -/
theorem summable_zeroMassAt_rh (t : ℝ) :
    Summable (fun ρ : PseudoPrime.AnalyticNumberTheory.RiemannXi.Zero ↦
      (analyticOrderNatAt PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannXi (ρ : ℂ) : ℝ) /
        ‖(1 + (t : ℂ) * Complex.I) - (ρ : ℂ)‖ ^ 2) :=
  summable_zeroMassAt riemannHypothesis t

/-- (Z0) with RH taken from the upstream axiom. -/
theorem coreZ0_rh {t : ℝ} (ht : 1 ≤ t) : CoreZ0 t (zeroMassAt t) :=
  coreZ0 riemannHypothesis ht

/-- (Z2) with RH taken from the upstream axiom. -/
theorem coreZ2_rh {t : ℝ} (ht : 1 ≤ t) : CoreZ2 t (zeroMassAt t) :=
  coreZ2 riemannHypothesis ht

end LittlewoodZetaOne.Parts.CoreRec

#print axioms LittlewoodZetaOne.Parts.CoreRec.summable_zeroMassAt
#print axioms LittlewoodZetaOne.Parts.CoreRec.zeroMassAt_nonneg
#print axioms LittlewoodZetaOne.Parts.CoreRec.coreZ0
#print axioms LittlewoodZetaOne.Parts.CoreRec.recSum_eq_residues
#print axioms LittlewoodZetaOne.Parts.CoreRec.coreZ2
#print axioms LittlewoodZetaOne.Parts.CoreRec.coreZ0_rh
#print axioms LittlewoodZetaOne.Parts.CoreRec.coreZ2_rh
