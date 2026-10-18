# Faltings 1984 — forward sweep IV: main reuse and genuine finite Cartier meeting

Date: 2026-10-11. Branch: `codex/faltings-branch` (UNCHANGED);
no PR or merge into `main`, no broad umbrella root import and no
GitHub Actions jobs launched.

## 0. Do not rebuild main

A complete rescan compared `main` (at `bfffb76655da`) and the active
Faltings branch. They diverged after `ac571bfb6787`. The 30 main-only
commits concerned actual Archimedean H⁰/H¹ determinant metrics,
harmonic/Serre identifications, projective cotangent/Kaehler frames,
conormal wedge/adjunction, and sheafified affine Kähler comparison.

WHILE this iteration was running, another Faltings agent selectively
imported 187 original `main` file blobs, commit `8c35220876d8`:
146 Archimedean, 3 FiniteHermitian, 4 Reuse and 34 Verification
modules, retaining the six divergent Faltings Green/analytic files.
This reuse is ALREADY done and should not be repeated as a broad merge
or a second local reimplementation. Its mathematical consequences and
actual Theorem1 H¹ GAGA frontier are recorded at
`docs/FALTINGS_1984_2026-10-11_DETERMINANT_GAGA_LEVERAGE.md`.
The imported files have not thereby received a focused check under the
current branch's COMPLETE import closure.

For §3 and beyond REUSE:
- `ComplexFibreIntegratedCohomologyDeterminantMetric`;
- `ComplexFibreIntegratedDeterminantMetrizedLine`;
- `ComplexFibreAnalyticSerrePerfectPairing`;
- `ComplexFibreIntrinsicAdjunctionCover` and the original Kähler
  affine/conormal modules;
- `ArithCoh.DRR.Divisor.arithmeticInsertion`, preserving H¹ and torsion.

Another agent is actively proving Faltings Theorem 1(iii) insertion
scalar and GAGA comparison against those objects. This §2 forward
sweep did NOT duplicate it.

## 1. New §2 geometric finiteness producer

`ForwardFiniteClosedIntersectionSupport.lean` starts from the
EXISTING `ProjectiveFlatRelativeCurve K` of the original
arithmetic surface, not a fabricated numeric intersection structure.
It proves:
- original projectivity/properness over `Spec(O_K)` ⇒ compact total space;
- the same finite-type original geometry over Noetherian `O_K`
  ⇒ locally Noetherian ⇒ Noetherian scheme;
- for any ACTUAL closed immersion `i : W → C.X` with
  `topologicalKrullDim W ≤ 0`, its scheme is locally Artinian;
- the closed immersion of W into compact C.X makes W compact;
- thus W is Artinian and its point type `Finite W`, with a
  derived finite subset `Set.range i ⊂ C.X` and its exact Finset.

This removes a **free finite point-index hypothesis**, conditional
only on actual closed geometry and the genuine zero-dimensionality
of the source intersection scheme.

## 2. Direct reuse of the DRR Cartier divisor model

`ForwardGeometricCartierMeeting.lean` takes two actual
`DRR.Divisor.RelEffCartierDivisor C.f` instances E,F (not a new
divisor category) and constructs

    W := E.D ×_{C.X} F.D,
    i_W := pullback.fst(E.ι,F.ι) ≫ E.ι : W → C.X.

By the pinned closed-immersion base-change theorem, i_W is
a CLOSED IMMERSION; no arbitrary hClosed hypothesis. If W is
zero-dimensional, the preceding producer proves Finite W and
finite `Set.range i_W`. This construction is not valid as a
zero-dimensional crossing if E and F share a component; the
zero-dimensional condition must be supplied by actual properness
of the intersection.

`ForwardGeometricCartierPairing.lean` then derives the original
residue-normalized finite/Green kernel using precisely points
`z : W` (a Fintype DERIVED from Finite W) and intrinsic ideals
`I_p(z) : Ideal(O_{X,i_W z})`, never a free finite Z.
Its symmetry is derived directly from
`I_p(z) ⊔ I_q(z) = I_q(z) ⊔ I_p(z)` and Green reciprocity.
The final `originalCartierMeeting_forward_reverse_pairing`
deduces compatibility with the EXISTING reverse height-one Weil
pairing under comparisons only of the local prime-pair kernel and
generic degrees on the finite divisor supports. No final pairing
isometry is an assumption.

## 3. Original intrinsic global ideal-sheaf support

`ForwardOriginalCartierIdealSupport.lean` uses the actual
`Scheme.Hom.ker` of a DRR effective Cartier closed immersion as
`C.X.IdealSheafData`. This is an existing Mathlib geometric object,
not a new arbitrary divisor-ideal family.
It derives from `Scheme.Hom.support_ker` that its support is
`Set.range E.ι`, since a closed immersion has closed image;
then `Scheme.IdealSheafData.support_sup` gives:

  support(ker E.ι + ker F.ι) = range(E.ι) ∩ range(F.ι).

If the intersection of those original supports is discrete, its
closed subset of the compact arithmetic surface is finite, and
the code constructs the exact point Finset. This is an alternative
support-level finiteness route to the stronger zero-dimensional
scheme route above.

## 4. Proof acceptance status

New §2 modules:
- `ForwardFiniteClosedIntersectionSupport.lean`
- `ForwardGeometricCartierMeeting.lean`
- `ForwardGeometricCartierPairing.lean`
- `ForwardOriginalCartierIdealSupport.lean`

Narrow import and `#print axioms` drivers:
- `ForwardFiniteClosedIntersectionAudit.lean`
- `ForwardGeometricCartierMeetingAudit.lean`
- `ForwardOriginalCartierIdealSupportAudit.lean`

No new custom `axiom`, `sorry` or `admit` declarations were found
in the implementation files by static scan; but these files have NOT
been executed by `lake env lean` in this runtime. They are
unverified WIP source, not accepted kernel-checked proofs.
Suggested per-file checks (each <=280 s):

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardFiniteClosedIntersectionSupport.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardGeometricCartierMeeting.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardGeometricCartierPairing.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalCartierIdealSupport.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardFiniteClosedIntersectionAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardGeometricCartierMeetingAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalCartierIdealSupportAudit.lean
```

## 5. Actual mathematical frontier after eliminating finite Z

1. Prove the original arithmetic surface REGULAR and establish the
   Weil-to-Cartier comparison for arbitrary height-one primes,
   including intrinsic local ideal stalks and regular generators.
   An effective relative finite-flat Cartier divisor is only a
   special case, not the full divisor group.
2. Prove geometric properness/zero-dimensionality of original
   intersections and the scheme-theoretic identification of global
   support. This cannot follow merely from distinct divisor labels;
   divisors may share a component.
3. Establish the TRUE diagonal self-adjunction/residue metric and
   original Green kernel; global principal-divisor invariance for
   `K(X)^×` remains open.
4. At §3 reuse the ALREADY INTEGRATED main Kähler/GAGA/determinant
   modules and genuine DRR insertion, never replacing them by framed
   artificial metric scalars.

This sweep did not prove unconditional Faltings RR, Noether,
Hodge index or Theorem 1(iii); it discharged a concrete geometric
finite-support bookkeeping barrier without duplicating main.
