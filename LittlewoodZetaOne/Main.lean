/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LittlewoodZetaOne.Defs
import LittlewoodZetaOne.Parts.Numerics
import LittlewoodZetaOne.Parts.TwistSums
import LittlewoodZetaOne.Parts.GammaB
import LittlewoodZetaOne.Parts.LogShape
import LittlewoodZetaOne.Parts.CoreLogA
import LittlewoodZetaOne.Parts.CoreRecB

/-!
# Explicit Littlewood bounds on the 1-line, under RH

For real `t ≥ 10^10`,

  |ζ(1+it)|   ≤ 2e^γ (log log t − log 2 + 1/2 + 1/log log t),
  1/|ζ(1+it)| ≤ (12e^γ/π²)(log log t − log 2 + 1/2 + 1/log log t + 14 log log t / log t).

Source of the statement: Lamzouri–Li–Soundararajan, *Conditional bounds for the least quadratic
non-residue and related problems*, Math. Comp. 84 (2015), arXiv:1309.3595, the unnumbered display
at the end of §1 (stated there without proof).

The Riemann hypothesis enters as the single axiom `riemannHypothesis` of `Upstream.lean`.

Proof map (`s₀ = 1 + it`, `Z = zeroMassAt t = Σ_ρ 1/|s₀ − ρ|²`):
* `Parts.CoreLogA`: (Z0) `Re ζ'/ζ(s₀) = Z/2 − G(t)` and (Z1) the log-value formula;
* `Parts.CoreRecB`: (Z2) the reciprocal formula;
* `Parts.GammaB`: size of the archimedean terms; `Parts.TwistSums`: twisted prime sums;
* `Parts.LogShape`: elimination of `Z` at a cutoff `x`; `Parts.Numerics`: `x = (log t)²/4`.
-/

open Complex

namespace LittlewoodZetaOne

/-- The analytic core at every height `t ≥ 1`, under RH. -/
theorem analyticCore (hRH : RiemannHypothesis) {t : ℝ} (ht : 1 ≤ t) : AnalyticCore t :=
  ⟨zeroMassAt t, Parts.CoreLogA.zeroMassAt_nonneg t,
    Parts.CoreLogA.coreZ0 hRH (ne_of_gt (lt_of_lt_of_le zero_lt_one ht)),
    Parts.CoreLogA.coreZ1 hRH ht, Parts.CoreRecB.coreZ2 hRH ht⟩

/-- Everything except the analytic core: gamma bounds, twisted prime sums, elimination of the zero
mass at the cutoff `x = (log t)²/4`, and the final numerics. -/
theorem mainBounds_of_core (hRH : RiemannHypothesis) {t : ℝ} (ht : 10 ^ 10 ≤ t)
    (hcore : AnalyticCore t) : MainBounds t := by
  obtain ⟨hx, hxt⟩ := Parts.Numerics.cutoff_facts ht
  exact Parts.Numerics.mainBounds_of_shape ht
    (Parts.LogShape.zetaLogShape hRH ht hx hxt hcore (Parts.GammaB.gammaBounds ht)
      (Parts.TwistSums.twistSumBounds t hx))

/-- The bounds as a consequence of Mathlib's `RiemannHypothesis` (no axiom beyond Lean's three). -/
theorem littlewood_zeta_one_line_of_RH (hRH : RiemannHypothesis) (t : ℝ) (ht : 10 ^ 10 ≤ t) :
    ‖riemannZeta (1 + t * Complex.I)‖ ≤
        2 * Real.exp Real.eulerMascheroniConstant *
          (Real.log (Real.log t) - Real.log 2 + 1 / 2 + 1 / Real.log (Real.log t)) ∧
      1 / ‖riemannZeta (1 + t * Complex.I)‖ ≤
        12 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 *
          (Real.log (Real.log t) - Real.log 2 + 1 / 2 + 1 / Real.log (Real.log t) +
            14 * Real.log (Real.log t) / Real.log t) :=
  mainBounds_of_core hRH ht (analyticCore hRH (le_trans (by norm_num) ht))

/-- **Explicit Littlewood bounds on the 1-line** (LLS 2015, end of §1), with the Riemann hypothesis
taken from the axiom `riemannHypothesis` of `Upstream.lean` (a theorem of `lsernau/grh-lean`,
assumed here, not rebuilt). The statement uses Mathlib terms only. -/
theorem littlewood_zeta_one_line (t : ℝ) (ht : 10 ^ 10 ≤ t) :
    ‖riemannZeta (1 + t * Complex.I)‖ ≤
        2 * Real.exp Real.eulerMascheroniConstant *
          (Real.log (Real.log t) - Real.log 2 + 1 / 2 + 1 / Real.log (Real.log t)) ∧
      1 / ‖riemannZeta (1 + t * Complex.I)‖ ≤
        12 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 *
          (Real.log (Real.log t) - Real.log 2 + 1 / 2 + 1 / Real.log (Real.log t) +
            14 * Real.log (Real.log t) / Real.log t) :=
  littlewood_zeta_one_line_of_RH riemannHypothesis t ht

end LittlewoodZetaOne
