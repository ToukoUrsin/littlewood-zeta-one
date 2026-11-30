/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PseudoPrime.LLS.PaperStatements.PaperProofs
import PseudoPrime.AnalyticNumberTheory.RiemannXi.CenteredHadamard
import LittlewoodZetaOne.Upstream

/-!
# Interface definitions

Everything here is a *definition* (no axioms, no theorems to trust). The pieces of the proof meet at
the propositions defined below; the final theorem in `LittlewoodZetaOne/Main.lean` is stated
without any of these definitions.

Notation: `s₀ = 1 + i t`, `ζ = riemannZeta`, `Λ = ArithmeticFunction.vonMangoldt`.
-/

open Complex

namespace LittlewoodZetaOne

/-- The twist `n ↦ n^{-it}` (a completely multiplicative function of modulus one on `n ≥ 1`). -/
noncomputable def twist (t : ℝ) (n : ℕ) : ℂ := (n : ℂ) ^ (-((t : ℂ) * I))

/-- `Σ_{n ≤ x} n^{-it} Λ(n)/(n log n) · log(x/n)/log x` (the twisted sum of LLS Lemma 2.5). -/
noncomputable def logSum (t x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
    twist t n *
      ((ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.log n) *
        (Real.log (x / n) / Real.log x) : ℝ) : ℂ)

/-- `Σ_{n ≤ x} n^{-it} Λ(n)/n · (1 - n/x)` (the twisted sum of LLS Lemma 2.3). -/
noncomputable def recSum (t x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
    twist t n * ((ArithmeticFunction.vonMangoldt n / (n : ℝ) * (1 - (n : ℝ) / x) : ℝ) : ℂ)

/-- `G(t) = -½ log π + ½ Re ψ((3 + it)/2)`: the archimedean term at `s₀ = 1 + it`
(`ψ = Γ'/Γ`; note `(s₀ + 2)/2 = (3 + it)/2`). -/
noncomputable def gammaTerm (t : ℝ) : ℝ :=
  -Real.log Real.pi / 2 + (logDeriv Complex.Gamma ((3 + (t : ℂ) * I) / 2)).re / 2

/-- `G₀(t) = -½ log π + ½ Re ψ(1 + it/2)`: the archimedean term at `s₀ - 1 = it`. -/
noncomputable def gammaTerm₀ (t : ℝ) : ℝ :=
  -Real.log Real.pi / 2 + (logDeriv Complex.Gamma (1 + (t : ℂ) * I / 2)).re / 2

/-- The zero mass at `s₀`: `Σ_ρ m_ρ / |s₀ - ρ|²` over the zeros of `ξ` (= nontrivial zeros of `ζ`),
with multiplicity. Under RH this is `Σ_γ 1/(1/4 + (t - γ)²)`. -/
noncomputable def zeroMassAt (t : ℝ) : ℝ :=
  ∑' ρ : PseudoPrime.AnalyticNumberTheory.RiemannXi.Zero,
    (analyticOrderNatAt PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannXi (ρ : ℂ) : ℝ) /
      ‖(1 + (t : ℂ) * I) - (ρ : ℂ)‖ ^ 2

/-- (Z0) `Re ζ'/ζ(s₀) = Z/2 - G(t)`. -/
def CoreZ0 (t Z : ℝ) : Prop :=
  (logDeriv riemannZeta (1 + (t : ℂ) * I)).re = Z / 2 - gammaTerm t

/-- (Z1) the log-value formula (analogue of LLS Lemma 2.5 at `s₀`). -/
def CoreZ1 (t Z : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∃ θ e : ℝ, |θ| ≤ 1 ∧
    |e| ≤ 2 / (x * (Real.log x) ^ 2) + 2 / (t ^ 2 * (Real.log x) ^ 2) ∧
    Real.log ‖riemannZeta (1 + (t : ℂ) * I)‖ =
      (logSum t x).re + gammaTerm t / Real.log x -
        (1 / (2 * Real.log x) + θ / (Real.sqrt x * (Real.log x) ^ 2)) * Z + e

/-- (Z2) the reciprocal formula (analogue of LLS Lemma 2.3 at `s₀`). -/
def CoreZ2 (t Z : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∃ θ e : ℝ, |θ| ≤ 1 ∧ |e| ≤ 2 / t ^ 2 + 2 / x ^ 3 ∧
    -(logDeriv riemannZeta (1 + (t : ℂ) * I)).re =
      (recSum t x).re + (θ / Real.sqrt x + 1 / (2 * x)) * Z + gammaTerm₀ t / x + e

/-- The analytic core at height `t`: one nonnegative number `Z` satisfying (Z0), (Z1), (Z2). -/
def AnalyticCore (t : ℝ) : Prop :=
  ∃ Z : ℝ, 0 ≤ Z ∧ CoreZ0 t Z ∧ CoreZ1 t Z ∧ CoreZ2 t Z

/-- Crude size of the archimedean terms: both are `½ log(t/π) - ½ log 2 + O(1/t)`. -/
def GammaBounds (t : ℝ) : Prop :=
  gammaTerm t ≤ Real.log (t / Real.pi) / 2 - 1 / 4 ∧
    Real.log (t / Real.pi) / 2 - 1 ≤ gammaTerm₀ t ∧
    gammaTerm₀ t ≤ Real.log (t / Real.pi) / 2 - 1 / 4

/-- Comparison of the twisted sums with the untwisted (zeta) sums of the LLS formalization. -/
def TwistSumBounds (t x : ℝ) : Prop :=
  (logSum t x).re ≤ PseudoPrime.LLS.PaperStatements.logLValueSum x ∧
    |(recSum t x).re| ≤ PseudoPrime.AnalyticNumberTheory.Arithmetic.reciprocalWeightedMangoldtSum x ∧
    -PseudoPrime.LLS.PaperStatements.logLValueSum x -
          PseudoPrime.AnalyticNumberTheory.Arithmetic.reciprocalWeightedMangoldtSum x / Real.log x +
        2 *
          ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊ with m ^ 2 ≤ ⌊x⌋₊,
            ArithmeticFunction.vonMangoldt m *
              (1 / ((m : ℝ) ^ 2 * Real.log ((m : ℝ) ^ 2)) - 1 / (x * Real.log x)) -
        (recSum t x).re / Real.log x ≤
      (logSum t x).re

/-- The two-sided bound for `log |ζ(1+it)|` at cutoff `x`: the conclusion of
`PseudoPrime.LLS.PaperStatements.logLValue_bounds_without_parity` with `q` replaced by `t`
and `L(1,χ)` by `ζ(1+it)`. -/
def ZetaLogShape (t x : ℝ) : Prop :=
  let T :=
    Real.log (Real.log x) + Real.eulerMascheroniConstant - 1 +
      Real.eulerMascheroniConstant / Real.log x +
      2 * PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannZeroMass /
        (Real.sqrt x * (Real.log x) ^ 2) +
      1 / (3 * x ^ 3 * (Real.log x) ^ 2)
  let U :=
    Real.log x - (1 + Real.eulerMascheroniConstant) + Real.log (2 * Real.pi) / x +
      2 * PseudoPrime.AnalyticNumberTheory.RiemannXi.riemannZeroMass / Real.sqrt x
  Real.log ‖riemannZeta (1 + (t : ℂ) * I)‖ ≤
      T + Real.log (t / Real.pi) / (2 * Real.log x) -
        (1 / Real.log x - 2 / (Real.sqrt x * (Real.log x) ^ 2)) *
          ((1 / 2 * (1 - 1 / x) * Real.log (t / Real.pi) - U) / (1 + 1 / Real.sqrt x) ^ 2) ∧
    -T + Real.log (Real.pi ^ 2 / 6) - 3 / (2 * Real.sqrt x) +
          Real.log (t / Real.pi) / (2 * Real.log x) -
        ((1 / Real.log x + 2 / (Real.sqrt x * (Real.log x) ^ 2)) / (1 - 1 / Real.sqrt x) ^ 2) *
          (1 / 2 * (1 - 1 / x) * Real.log (t / Real.pi) + U) ≤
      Real.log ‖riemannZeta (1 + (t : ℂ) * I)‖

/-- `log log t - log 2 + 1/2 + 1/log log t` (the factor of LLS Theorem 1.5, with `q ↦ t`). -/
noncomputable def upperFactor (t : ℝ) : ℝ :=
  Real.log (Real.log t) - Real.log 2 + 1 / 2 + 1 / Real.log (Real.log t)

/-- The target at height `t`: both explicit Littlewood bounds on the 1-line. -/
def MainBounds (t : ℝ) : Prop :=
  ‖riemannZeta (1 + (t : ℂ) * I)‖ ≤
      2 * Real.exp Real.eulerMascheroniConstant * upperFactor t ∧
    1 / ‖riemannZeta (1 + (t : ℂ) * I)‖ ≤
      12 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 *
        (upperFactor t + 14 * Real.log (Real.log t) / Real.log t)

end LittlewoodZetaOne
