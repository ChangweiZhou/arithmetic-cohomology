# Genus-three iteration XXXII — extremal-cover algebra and obstructions

Source: `docs/Parshin/sources/iteration-thirty-two/`. The eight original files
are archived unchanged with SHA256 provenance. The ZIP is research material,
not an instruction to assume its geometric or arithmetic conclusions.

## Proved in Lean

`RequestProject/Parshin/IterationThirtyTwo.lean` exposes four modules.

* `ExtremalPolynomial`: constructs U and V recursively over any commutative
  ring. Proves the norm identity `U² − c V² = (X² − c)^d`, the two split
  power identities when `a² = c`, and cross-multiplied power conjugacy.
  Over a field with `2a ≠ 0`, the polynomials have no common zero.
  The actual Wronskian is `d (X² − c)^(d−1)`; in characteristic zero and
  degree greater than one its zero set is exactly `x² = c`.
  Also proves the cleared and rational negative-Pell conic parametrization
  identities. These are all-degree proofs, not finite symbolic sampling.
* `RamificationBudget`: proves the sharp bound `R ≥ 14d + 12` for the
  explicitly defined eight-weight functional with weights 6,6,4,4,2,2,1,1,
  assuming nonnegative deficits and total deficit at most `2d−2`.
  With each deficit at most `d−1`, proves the equality criterion in both
  directions. Exhibits a feasible extremal profile, attaining equality
  for every real `d ≥ 1`.
* `SquareObstruction`: proves the interval and mod-eight square obstructions
  for every integer, including that at most one of
  `2s²−1, s²−1, 2s²−3, 2s²+1` can be a square when `s ≥ 2`.
* `ArithmeticCover`: constructs integral coordinates from the recurrence
  with c=2 and argument 2m. Proves their exact integer norm identity
  `B²−2A² = −2^(d+1)(2m²−1)^d`. Reuses the established distinct-prime
  radical definition to prove invariance under nonzero powers and powers
  of two for thresholds greater than two, and applies it to the actual
  evaluated integer norm for every positive cover degree.

## Explicit boundaries

The weighted optimization is a theorem about a finite profile. It does not
construct a morphism of projective lines or prove Riemann–Hurwitz for that
morphism. Its budget and fibre caps are explicit premises, not fields of a
new structure that asserts the desired conclusion. Likewise, the polynomial
Wronskian is not an already-constructed scheme ramification divisor.

The following paper claims are not certified by this iteration: geometric
fibre cardinalities and reduced boundary for every constructed rational
cover; the integral-coordinate degree/resultant/gcd and projective-height
asymptotics; general-cover radical upper bounds with slopes 14d+12 and
14d+6; the limiting abc-quality implication; and Siegel finiteness.
Some of their supporting algebra is now proved, but these remaining bridges
must be supplied before using those conclusions as Lean theorems.

In particular, a reduced geometric boundary is not an integer-prime radical
lower bound. No actual stable model, Arakelov comparison, uniform coercivity,
or genus-three arithmetic BMY inequality is proved here.

## Verification

The focused gate is `python3 scripts/check_genus3_iteration32.py`. It audits
all declarations (including private/generated ones) of the four new modules,
checks recursive axiom dependencies, scans the local source closure for
proof shortcuts, and freezes source, original bundle, configuration and
compiler-wrapper hashes. Only `propext`, `Classical.choice`, and `Quot.sound`
are allowed. The receipt and raw compiler log are published alongside this
report. No full-repository build is required by this checkpoint.

The supplied dependency-free `verify_obstructions.py` passed (integer range
2 through 49,999, cover-degree range 1 through 99, and rational threshold
arithmetic). This supplementary finite regression is not the Lean proof.
The two supplied SymPy scripts were inspected but could not be rerun: SymPy
is absent from both the system and bundled Python runtimes. Their original
scripts and submitted coverage log remain archived without claiming fresh
verification.

Final focused result: **3,108 Lake jobs succeeded; 67 declarations in four
modules passed the exhaustive kernel audit** (25 polynomial-cover, 18 profile,
16 square-obstruction, 8 integral-cover declarations). Seven local Lean
sources were frozen; all input hashes remained unchanged and the shortcut
scan found no violations. Recursive axiom dependencies were exactly
`propext`, `Classical.choice`, and `Quot.sound`. This is a focused checkpoint,
not a fresh full-repository build.
