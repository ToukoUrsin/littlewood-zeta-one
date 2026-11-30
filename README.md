# littlewood-zeta-one

Explicit Littlewood bounds for the Riemann zeta function on the line Re s = 1, under the Riemann
hypothesis, formalized in Lean 4 with Mathlib.

**Status (2026-11-30): complete.** `lake build` succeeds with no `sorry`, and `#print axioms` of
the main theorem shows `[propext, riemannHypothesis, Classical.choice, Quot.sound]`. The only
axiom beyond Lean's three standard ones is the Riemann hypothesis, taken as an axiom from an
existing Lean proof that this project does not rebuild (see "What is assumed").

## Provenance

The Lean code in this repository was written by AI agents (Anthropic's Claude) working under the direction of
Touko Ursin, and checked before release by a separate agent that had no part in writing it. The Lean kernel checks
every proof; no human mathematician has refereed the statements or this write-up. Corrections are welcome as
issues.

## The theorem, in plain mathematics

Assume the Riemann hypothesis. Then for every real t ≥ 10^10,

    |ζ(1+it)|   ≤ 2e^γ · (log log t − log 2 + 1/2 + 1/log log t),
    1/|ζ(1+it)| ≤ (12e^γ/π²) · (log log t − log 2 + 1/2 + 1/log log t + 14·log log t / log t),

where γ is Euler's constant.

## The exact Lean statement

`LittlewoodZetaOne/Main.lean` (Mathlib terms only, no definition of this project):

```lean
theorem LittlewoodZetaOne.littlewood_zeta_one_line (t : ℝ) (ht : 10 ^ 10 ≤ t) :
    ‖riemannZeta (1 + t * Complex.I)‖ ≤
        2 * Real.exp Real.eulerMascheroniConstant *
          (Real.log (Real.log t) - Real.log 2 + 1 / 2 + 1 / Real.log (Real.log t)) ∧
      1 / ‖riemannZeta (1 + t * Complex.I)‖ ≤
        12 * Real.exp Real.eulerMascheroniConstant / Real.pi ^ 2 *
          (Real.log (Real.log t) - Real.log 2 + 1 / 2 + 1 / Real.log (Real.log t) +
            14 * Real.log (Real.log t) / Real.log t)
```

`LittlewoodZetaOne.littlewood_zeta_one_line_of_RH` is the same statement with
`(hRH : RiemannHypothesis)` as a hypothesis instead of the axiom: the implication "RH ⇒ bounds"
uses no axiom beyond Lean's three standard ones.

Since ζ(1+it) ≠ 0, the second inequality bounds a genuine reciprocal, not Lean's `1 / 0 = 0`,
and for t ≥ 10^10 one has log t ≥ 23, so log log t > 0 and nothing on the right is a division by
zero. `LittlewoodZetaOne/Parts/Audit.lean` proves that ζ(1+it) ≠ 0, that both right-hand sides
are positive on the range, and that the two inequalities together give a positive lower bound and
an upper bound for |ζ(1+it)|.

## What is assumed

One axiom, in `LittlewoodZetaOne/Upstream.lean`:

```lean
axiom riemannHypothesis : RiemannHypothesis   -- Mathlib's `RiemannHypothesis`
```

Its name and type are copied from [lsernau/grh-lean](https://github.com/lsernau/grh-lean), commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (`grh/src/Main.lean`, also
`grh-compact/src/Main.lean`), where it is a theorem:

```lean
theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh
```

What a reader should know about this axiom:

- **The upstream proof is not part of this repository and is not rebuilt by it.** Whether that
  proof is right is exactly what this project assumes.
- **What the upstream theorem itself depends on.** For the review of this project, grh-lean's
  `grh-compact` edition was rebuilt from source on 2026-11-30 (Lean 4.35.0, Mathlib `56a0058` from
  its cache: `lake build` exit 0, no `sorry`), and its `scripts/PrintAxioms.lean` reported
  `'riemannHypothesis' depends on axioms: [propext, Classical.choice, Quot.sound]`. So upstream
  declares no axiom of its own for it. The longer `grh/` edition was not rebuilt, and the
  mathematics of the upstream proof was not reviewed.
- **The toolchains differ.** grh-lean is built on Lean 4.35.0 and Mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`; this project on Lean 4.36.0 and Mathlib
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The statement is the same text, and
  `RiemannHypothesis` is Mathlib's definition in both, not redefined in either project.
  `Mathlib/NumberTheory/LSeries/RiemannZeta.lean` is byte-identical in the two Mathlib revisions,
  and in the files underneath it that define ζ (`HurwitzZetaEven`, `AbstractFuncEq`,
  `MellinEqDirichlet`) the only differences are inside proofs or options. Foundational Mathlib
  definitions further down (real numbers, sets, order, topology, measure theory, infinite sums)
  were refactored between the two revisions. The upstream proof has **not** been rebuilt against
  this project's Mathlib. So the axiom is "RH as proved in grh-lean at `72fead1` on Mathlib
  `56a0058`", carried over by identity of the statement, not by a machine check on this Mathlib.
- For judging that gap: [AxiomMath/erh-totally-real](https://github.com/AxiomMath/erh-totally-real),
  commit `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`, pins exactly this project's Lean and Mathlib
  revision and contains a port of the Dirichlet GRH proof
  (`New.grh : DirichletLNonvanishingRightOfHalf`, the theorem from which grh-lean derives
  `riemannHypothesis`). It does not state `riemannHypothesis` itself; nothing from it is used here, and
  we did not build it or check its axioms. (That repository's own main theorems, on totally real fields, assume three
  published theorems as axioms; they play no role in this project.)

## Source of the statement

Y. Lamzouri, X. Li, K. Soundararajan, *Conditional bounds for the least quadratic non-residue and
related problems*, Math. Comp. 84 (2015), 2391–2412, arXiv:1309.3595: the unnumbered display at
the end of §1. The Lean statement is that display: same hypothesis, range, constants and terms.

That paper states the two bounds without proof ("Our methods would also lead to explicit bounds
for more general L-functions. We do not pursue this here, and content ourselves by stating that
for real numbers t ≥ 10^10 we have (assuming RH) …"). The proof here follows the paper's method
for L(1,χ) (its Theorem 1.5, Lemmas 2.3–2.6, §5), carried over to ζ(s+it), which has a pole.

A written proof of bounds of this kind does exist elsewhere: Chirre and Molero Ravines,
arXiv:2602.06199 (2026), Theorem 2, prove under RH, for t ≥ e^18, explicit bounds with smaller
lower-order terms. By our comparison of the formulas, their upper bound implies the one above for
all t ≥ 10^10, and their reciprocal bound implies the one above except roughly for
10^130 < t < e^(3.2·10^12). This project neither uses nor formalizes that paper; as far as we
know nobody has formalized its bounds.

## The proof path

Write s₀ = 1+it, Z = Σ_ρ 1/|s₀−ρ|² over the nontrivial zeros (`zeroMassAt t`),
G = −½log π + ½Re ψ((3+it)/2), G₀ = −½log π + ½Re ψ(1+it/2). The interface is
`LittlewoodZetaOne/Defs.lean`.

| Step | Statement | File (`LittlewoodZetaOne/…`) |
|---|---|---|
| (Z0) | Re ζ'/ζ(s₀) = Z/2 − G | `Parts/CoreLogA/Basic.lean` |
| (Z1) | log\|ζ(s₀)\| = Re Σ_{n≤x} Λ(n)n^{−it}/(n log n)·log(x/n)/log x + G/log x − (1/(2 log x) + θ/(√x log²x))Z + e | `Parts/CoreLogA/Shifted.lean`, `Parts/CoreLogA.lean` |
| (Z2) | −Re ζ'/ζ(s₀) = Re Σ_{n≤x} Λ(n)n^{−s₀}(1−n/x) + (θ/√x + 1/(2x))Z + G₀/x + e | `Parts/CoreRecB/*.lean`, `Parts/CoreRecB.lean` |
| Gamma | G, G₀ = ½log(t/π) − ½log 2 + O(1/t) | `Parts/GammaB.lean` |
| Prime sums | twisted sums against the untwisted sums of LLS Lemmas 2.4, 2.6 (\|n^{−it}\| = 1) | `Parts/TwistSums.lean` |
| Elimination | (Z0)+(Z2) bound Z, insert into (Z1): two-sided bound for log\|ζ(s₀)\| at cutoff x | `Parts/LogShape.lean` |
| Numerics | x = (log t)²/4, t ≥ 10^10 ⇒ the two bounds | `Parts/Numerics.lean` |
| Main | composition | `Main.lean`, `AxiomCheck.lean` |

Here |θ| ≤ 1, and the error e is at most 2/(x log²x) + 2/(t² log²x) in (Z1) and 2/t² + 2/x³ in
(Z2). (Z1) and (Z2) are proved without contour shifts: Hadamard expansion of the entire function
s ↦ ξ(s+it), termwise Mellin inversion of resolvent kernels, digamma partial fractions; the pole
of ζ gives one extra resolvent term, which is where the 1/t² errors come from. The formulas are
proved for every t ≠ 0.

Also built, not used by the main theorem: `Parts/Audit.lean` (sanity lemmas for the definitions:
the target is the Mathlib-only statement by `Iff.rfl`, `zeroMassAt` is the expected sum under RH,
ζ(1+it) ≠ 0, the bounds are two-sided and non-vacuous); `Parts/CoreRec.lean` and
`Parts/CoreRec/*.lean` (an independent second proof of (Z0) and (Z2));
`Parts/CoreRecB/GeneralData.lean`.

The analytic machinery (Hadamard product for ξ, Mellin inversion lemmas, digamma series, the
prime-sum lemmas of the paper) comes from the vendored library `PseudoPrime/`, a subset of
[mizar/PseudoPrimeLean](https://github.com/mizar/PseudoPrimeLean), which formalizes the paper's
results for Dirichlet L-functions.

Numerical illustration (mpmath, 30 digits; not part of the proof): at t = 10^10,
|ζ(1+it)| ≈ 0.835 against the bound 11.62, and 1/|ζ(1+it)| ≈ 1.198 against the bound 11.19. The
bounds are far from attained at such heights, as expected: they are extremal estimates.

## What is new and what is not

Checked on 2026-11-30 (GitHub code and repository search, Lean Zulip public search, arXiv):

- **New, to our knowledge:** a formalization of the *explicit* bounds, with the threshold
  t ≥ 10^10 and all lower-order terms. We found no public formalization of them in any proof
  assistant.
- **Not new: Littlewood's constants.** The asymptotic bounds
  `‖ζ(1+it)‖ ≤ (2e^γ+ε) log log t` and `‖ζ(1+it)‖⁻¹ ≤ (12e^γ/π²+ε) log log t` for t ≥ some
  unspecified T(ε), under RH, were formalized publicly before this project, in
  [ChironTheCentaur/rh-lab-public](https://github.com/ChironTheCentaur/rh-lab-public)
  (`LeanClassics.LittlewoodSharp.zeta_one_line_sharp`, first public on 2026-11-26, Apache-2.0).
  The statement here implies those (the bracket is (1+o(1))·log log t); theirs has no explicit
  threshold or lower-order terms and does not give ours. That repository also proves Ω-results
  (that the constants are sharp), which this project does not have.
- **Not new on paper:** the statement is from 2015, and sharper explicit bounds were proved on
  paper in 2026 (Chirre–Molero Ravines, see above). Those are not formalized here.
- Related formalizations that do not treat ζ(1+it): mizar/PseudoPrimeLean (the paper's Theorem 1.5
  for Dirichlet L(1,χ), q ≥ 10^10, under GRH; vendored here) and senamakel/lls-grh (the paper's
  bounds for L(1,χ); GPL-3.0, not used here).

Limits of the search: X was searched only through web search, private repositories are invisible,
and one large repository (ChironTheCentaur/atlas-lean) was not fully searched. "New" means "not
found in the places listed on that day", not more.

## Licence and reused code

Apache License 2.0, see `LICENSE`; attributions in `NOTICE`.

- `PseudoPrime/` (444 files) is a subset of github.com/mizar/PseudoPrimeLean at commit
  `c6794791eec24f296a3cead936ecf190d997565a`, Apache-2.0, Copyright (c) 2026 Mizar: the import
  closure of `PseudoPrime/LLS/PaperStatements/PaperProofs.lean`. Upstream targets Lean 4.37.0-rc1;
  8 files were changed in 10 proof lines for Lean 4.36.0 (no statement changed) and say so in
  their headers. `PseudoPrime.lean` is this project's root for the subset, not upstream's.
- Ten files under `LittlewoodZetaOne/Parts/` contain lemmas copied or adapted from PseudoPrimeLean
  (restated from characters and general L-functions to ζ(s+it)); each names its sources in its
  header.
- From lsernau/grh-lean (Apache-2.0, Copyright 2026 Anthropic, PBC) only the name and type of
  `riemannHypothesis` are taken.
- Mathlib (Apache-2.0) is a dependency, fetched by Lake, not included. No GPL or CC-licensed code
  was copied.

## Build and verification

Lean 4.36.0 (`lean-toolchain`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
(`lakefile.toml`, `lake-manifest.json`). With [elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get && lake build && lake env lean LittlewoodZetaOne/AxiomCheck.lean
```

`lake exe cache get` fetches Mathlib's compiled files (do not build Mathlib from source).
`lake build` builds both default targets: `LittlewoodZetaOne` (20 files and the root, about 5,000
lines) and `PseudoPrime` (444 vendored files and the root). Every `.lean` file in this repository
is built by it. `LittlewoodZetaOne/AxiomCheck.lean` prints the axioms of the main theorem and of
the three core formulas; the files under `Parts/` also print the axioms of their main results
during the build.

Last clean builds of this tree: 2026-11-30, twice, each from the sources alone on a fresh Linux
x86-64 machine (4 CPUs, 62 GB RAM). Lean 4.36.0 and Lake 5.0.0 were installed by elan from
`lean-toolchain`, Mathlib came from its cache (9,117 files), and `lake build` ran without a job
flag.

- `lake build`: `Build completed successfully (19183 jobs).`, exit 0, in 265 s and 346 s. No
  errors and no `sorry`. 136 warnings, all from linters (line length, unused tactics and simp
  arguments, flexible `simp`, deprecated lemma names, header style) or Lake's note on a file
  that does not use the module system.
- Memory in use on the machine peaked at 16.8 GB and 17.5 GB during `lake build` (sampled every
  5 s; the toolchain and the build directory were on a RAM disk, which may be counted in these
  figures).
- `lake env lean LittlewoodZetaOne/AxiomCheck.lean`: exit 0, output (identical in both runs):

```
'LittlewoodZetaOne.Parts.CoreLogA.coreZ0' depends on axioms: [propext, Classical.choice, Quot.sound]
'LittlewoodZetaOne.Parts.CoreLogA.coreZ1' depends on axioms: [propext, Classical.choice, Quot.sound]
'LittlewoodZetaOne.Parts.CoreRecB.coreZ2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LittlewoodZetaOne.littlewood_zeta_one_line_of_RH' depends on axioms: [propext, Classical.choice, Quot.sound]
'LittlewoodZetaOne.littlewood_zeta_one_line' depends on axioms: [propext,
 riemannHypothesis,
 Classical.choice,
 Quot.sound]
```

Kernel replay on the same builds, with Lean's `leanchecker` (it re-checks every declaration of a
compiled module in the kernel, on top of the module's imports):

- `lake env leanchecker <Module>`, one module per process, for each of the 466 modules: 461
  accepted (exit 0). The other five are the modules whose name is a prefix of other module names
  (`LittlewoodZetaOne`, `LittlewoodZetaOne.Parts.CoreLogA`, `LittlewoodZetaOne.Parts.CoreRec`,
  `LittlewoodZetaOne.Parts.CoreRecB`, `PseudoPrime`): given such a name, leanchecker replays all
  modules with that prefix at once, and on Lean 4.36.0 it ended with a segmentation fault each
  time. This is a crash of the tool, not a rejection by the kernel.
- Those five were then replayed one at a time through the function leanchecker itself uses
  (`replayFromImports` in Lean's `LeanChecker.lean`, called for the single module): all accepted
  (0, 25, 3, 47 and 0 declarations).
- A replay of the whole import closure into an empty environment, Mathlib included
  (`lake env leanchecker --fresh LittlewoodZetaOne`, about an hour, about 10 GB of memory), passed
  on 2026-11-30 on the sources as they were before the last packaging edits (licence headers and
  comments, the renaming of one directory and its namespace, the removal of five unused vendored
  files). It was not repeated on this exact tree.

Text check of all `.lean` files in this repository: no `sorry`, `native_decide`,
`implemented_by`, `unsafe`, `@[extern]`, and exactly one `axiom` declaration
(`LittlewoodZetaOne/Upstream.lean`). All numerical steps are proved in the kernel (`norm_num`,
`linarith`, `nlinarith`, `positivity`); no external computation is taken on trust.

## Not done

The threshold 10^10 and the constant 14 are the paper's; lowering them was not attempted. The
sharper bounds of Chirre–Molero Ravines, the Ω-results, and explicit bounds for ζ'/ζ(1+it) (which
should follow from (Z0) and (Z2)) are not formalized here.
