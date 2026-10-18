# Faltings 1984 — highest-leverage re-scan and local-producer pivot

Date: 2026-10-11. Repository: `ChangweiZhou/arithmetic-cohomology`.
**Same working branch:** `codex/faltings-branch`. No new branch, no merge to `main`.
Reference paper: *Calculus on arithmetic surfaces*, especially original printed
§2 pp.389–392, §3 Theorem 1 pp.395–397, §4 Theorem 3 pp.405–406,
§5 Hodge pp.408–410, §8 divisor zeta pp.419–424.

## 1. Current state of shared work

At the start of this rescan, head was `ac8556cfa5d9f197`
(289 ahead / 30 behind `main`). Other agents pushed in parallel;
all counts and commits in this note refer to observations on 2026-10-11,
not a claim that branch state is fixed.

* Reverse §8→§1: conditional source endpoints cover all numbered
  terminal sections in various forms; the exact original geometric
  producers are NOT thereby proved.
* Forward §1→§2: `Section1SurfaceGeometryReverse`,
  `Section1SupportDescentReverse`, `ForwardLocalCartierProducer`,
  `ForwardResidueCorrectedCartier`,
  and `ForwardResidueReverseGlue` now attach true arithmetic-surface
  stalks to finite-support Cartier/Green intersections.
* DRR branch/main predecessors already have **actual nonacyclic**
  `DRR.Divisor.arithmeticInsertion` and finite-model coherence,
  with H¹/torsion retained. It is an **integral line equivalence**;
  its metric insertion isometry has NOT been produced.
* `Archimedean.GagaSerreDualityBridge` still assumes the perfect
  algebraic/analytic Serre pairings, their actual naturality, and
  H⁰ rank/algebraization. The actual determinant comparison is not
  complete.
* `ComplexFibreCartierGreenWeightExistence` constructs a smooth
  positive **local** Green/Cartier coefficient at an original complex
  point; its global gluing to O(P), the dualizing-residue isometry,
  and the original determinant norm remain open.

Every uncompiled `WIP` file is source only, not a Lean theorem certificate.
Successful old CI receipts do not validate newer commits.

## 2. Re-ranked mathematical leverage — focus on PRODUCERS

**A — Theorem 1(iii): determinant-of-cohomology point insertion isometry.**
This is the largest single conceptual gate. It supplies Faltings's
horizontal arithmetic Euler-characteristic increment and influences
the true RR, theta/Hodge and Noether stream. Its accepted algebraic side
is `DRR/Divisor/CurveInsertionMaps.arithmeticInsertion`. Its open
geometric side is the actual algebraic-to-analytic determinant comparison
and the Green/residue-induced metric on the quotient point fibre.
**Do not** replace the isometry with a supplied metric field or an
abstract scalar Green recurrence.

**B — Genuine §2 arithmetic pairing, especially finite proper
intersections, geometric diagonal and principal invariance.**
The forward and reverse agents have advanced this path substantially.
Crucial correction: the coefficient at a closed intersection point x is
`length_(O_X,x) O_X,x/(f,g) * log #κ(x)`, NOT
`length * log #κ(v)` without residue-extension degree.
Diagonal A/(f,f) is not usually finite length. The corrected source
`ForwardResidueCorrectedCartier` and its original-height-one gluing
take precedence over the old base-prime-only kernel.

**C — Original theta-height/pairing comparison.** This proves
`(D,D)=-2[K:Q] h_NT(D)` on the original numerical class space,
not just on the generic reverse `AdditiveIntersection` structure.
It unlocks full Hodge, positivity and §8 Gaussian control.

**D — Original divisor-zeta classwise positive pole and uniform
counting.** Needed for Theorems 8–9. Numerical density endpoints and
Tannery assemblies exist conditionally; the real divisor series,
unit orbits and uniform class estimates remain unresolved.

**E — Elliptic eta/Delta and global Mumford boundary/isometry.**
Important for the full-paper register but less central to the shared
immediate RR-to-§8 dependency path.

## 3. High-leverage PRODUCER delivered this iteration

The chosen narrow step is a *genuine missing proof*, not another
conditional final theorem. Previous `ForwardLocalCartierProducer`
passed `hFinite : length_A(A/(f,g)) != infinity` as a hypothesis
at every proper intersection. That finite-length input is now derived
from an honest isolated-intersection condition.

Committed modules on `codex/faltings-branch`:

1. `FiniteCartierIntersectionArtinian.lean` (`d72defc`).
   For a Noetherian ring A and `KrullDimLE 0 (A/(f,g))`,
   prove `length_A A/(f,g) != infinity` by:
   - the pinned Mathlib `IsNoetherianRing.isArtinianRing_of_krullDimLE_zero`;
   - quotient algebra-map surjectivity, restricting Artinianness to A;
   - the existing Noetherian quotient module;
   - pinned `Module.length_ne_top` for Noetherian/Artinian modules.
   Proved source is stated for an arbitrary ring and the ACTUAL
   structure-sheaf stalk of any Scheme.

2. `ForwardCartierIsolatedIntersection.lean` (`9e2afd5`).
   Removes the `hFinite` input from the previously constructed
   **restricted** base-residue kernel symmetry, preserving an explicit
   zero-dimensionality hypothesis.

3. `ForwardResidueIsolatedIntersection.lean` (`5bd702f`).
   The actual source-correct consumer:
   - derives additivity of residue-field-weighted intersection numbers
     from the geometric isolated two-Cartier quotients;
   - derives the three-part `originalSurface_residue_forward_reverse_glue`
     (height-one chart pairing, symmetry, Cartier unit-frame invariance)
     without a separately supplied finite-length premise.
   Finite residue fields, corrected `log #κ(x)` and diagonal self-values
   remain exactly as in the concurrent source.

4. `ForwardProjectiveNoetherianStalk.lean` (`e36a694`,
   narrow imports corrected at `1798790`).
   Eliminates the Noetherian-stalk hypothesis **for any actual
   `ProjectiveFlatRelativeCurve K`**: the number-field integer ring
   O_K is Noetherian; projectivity supplies a proper morphism to
   Spec O_K; proper implies locally finite type; Mathlib's
   `LocallyOfFiniteType.isLocallyNoetherian` transfers the property;
   the original scheme-stalk instance follows.
   `projectiveCurve_cartier_length_ne_top_of_zeroDim` retains only
   the *genuine geometric* zero-dimensionality of the Cartier quotient.

The resulting local critical path is now:

    original projective arithmetic curve
       -> original Noetherian local ring (no hypothesis)
    isolated/proper two-Cartier intersection (geometric input)
       -> zero-dimensional quotient
       -> Artinian intersection algebra
       -> finite A-module length
       -> actual ℕ coefficient (no ∞→0 loss)
       -> corrected length * log #κ(x)
       -> original height-one chart / Green pairing.

The theorem does NOT say any two syntactically different prime labels
meet properly, or claim a finite length for the diagonal `(f,f)`.
Properness/transversality (zero dimensionality), local
Cartier–Weil identification, geometric diagonal adjunction, and
actual Green metric/descent are still independent geometry.

## 4. Verification and next proof

Focused audit source:
`RequestProject/Verification/FaltingsIsolatedCartierAudit.lean`
(`face98e`, updated at `919ba5a`) imports the corrected
residue and geometric Noetherian producers and asks
`#print axioms` for their exact endpoint declarations.

**Status: source committed, not Lean-compiled or kernel-audited.**
The present tool environment has no Lean/Lake binary, and branch
Actions do not report a check for the current commits. Do not import
these files into the accepted `RequestProject/Faltings.lean` umbrella
or claim §2 is closed until a focused pinned-toolchain build succeeds.

Suggested exact-target commands (one task per job, under 280 seconds):

```bash
timeout 280s lake env lean RequestProject/Faltings/Calculus/FiniteCartierIntersectionArtinian.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardProjectiveNoetherianStalk.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardResidueIsolatedIntersection.lean
timeout 280s lake env lean RequestProject/Verification/FaltingsIsolatedCartierAudit.lean
```

**Next highest-leverage local geometric theorem:**
on the original regular dimension-two surface, show distinct
codimension-one irreducible Cartier components WITHOUT a common
component have zero-dimensional two-equation quotients at their
closed intersection points. This supplies `hProper` above
without circularly relying on the arithmetic intersection pairing.
In parallel, attach the already constructed DRR integral point insertion
to the original analytic determinant and Green/residue norm.
That latter point-insertion isometry remains the largest global gate.
