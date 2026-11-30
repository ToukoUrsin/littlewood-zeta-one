/-
Copyright 2026 Touko Ursin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The name and type of `riemannHypothesis` are copied from lsernau/grh-lean
(https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/Main.lean), Copyright 2026 Anthropic, PBC, Apache License 2.0. Change made by the
littlewood-zeta-one authors on 2026-11-30: the theorem is declared as an axiom, without its proof.
-/
import Mathlib

/-!
# The upstream theorem (assumed)

The **only** axiom of this project: the Riemann Hypothesis in Mathlib's form.

* Source: `lsernau/grh-lean`, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  `grh/src/Main.lean` (the same statement is in `grh-compact/src/Main.lean`):

      theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh

  The statement below is copied verbatim; the keyword `theorem` is replaced by `axiom` and the
  proof is left out. The upstream proof is not part of this project and is not rebuilt by it.
* `RiemannHypothesis` is Mathlib's definition (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean`):
  every zero of `riemannZeta` other than the trivial zeros `-2 (n + 1)` and other than `s = 1`
  has real part `1 / 2`. It is not redefined here.
* Versions: upstream is built on Lean 4.35.0 and Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`; this project on Lean 4.36.0 and Mathlib
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The upstream proof has not been rebuilt against
  this project's Mathlib. See the README, section "What is assumed".
-/

/-- **The Riemann Hypothesis** (Mathlib's statement), upstream theorem taken as an axiom. -/
axiom riemannHypothesis : RiemannHypothesis
