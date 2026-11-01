# Faltings 1984 — Forward sweep VII: actual H×V quotient and sheaf base change

Date 2026-10-11, working branch `codex/faltings-branch`, retained.
The repository was rescanned: `main` remains dominated by its
previously imported analytic Kähler, GAGA and conormal work; the
other Faltings agents are focused on §§7–8 zeta/Poisson and on
Theorem 1. This iteration does NOT reimplement those results.

**Verification:** new Lean sources and narrow `#check` /
`#print axioms` drivers are COMMITTED but NOT RUN.
No local `lean` or `lake` executable is available, and no GitHub
Actions jobs, umbrella rebuilds or branch merges were initiated.
A static no-`sorry` scan is not compiler or kernel verification.
Do NOT import these source drafts into the accepted root until
the pinned toolchain accepts them.

## Precisely what was missing at the beginning

The earlier horizontal-versus-vertical source producer had already:
1. constructed actual original vertical-fibre and horizontal
   Cartier ideal SHEAVES from closed immersion kernels;
2. proved that their support intersection consists of finitely
   many original surface points;
3. constructed both local ideal kernels
   `I_E(z), I_v(z) ⊂ A=O_{X,x_z}`;
4. defined the honest local quotient
   `A/(I_E(z)+I_v(z))` and its `ℕ∞` module length;
5. reused DRR to prove an arbitrary finite `O_K` algebra B has
   Artinian quotient `B/vB`.

But an arbitrary finite point set does NOT force finite module
length. The missing bridge was the ACTUAL local quotient
identification between the original surface and the finite
horizontal divisor's vertical fibre.

## New theorem A: true algebraic first + third isomorphism bridge

`ForwardVerticalStalkQuotientComparison.lean` proves for ANY
surjective `f:A→+*B` and ANY ideal J of A:

```
  A/(ker f + J) ≃+* B/(Ideal.map f J).
```

This is an explicit composite of Mathlib's genuine
`RingHom.quotientKerEquivOfSurjective`,
`DoubleQuot.quotQuotEquivQuotSup` and
`Ideal.quotientEquiv`. It does not assume the result as a
`RingEquiv` field and does not require regularity, finite
length or Noetherianity.

Specializing f to the ACTUAL surjective stalk map of the DRR
closed Cartier immersion `E.ι:E.D→C.X` and J to the
actual vertical-fibre ideal gives

```
  O_{X,x}/(I_E+I_v) ≃+*
    O_{E,e}/(image(I_v→O_{E,e})).
```

No equality of global Arakelov intersection numbers or
metric isometry is a premise.

The same file derives finite A-module length of the left
quotient if the right quotient is Artinian, by transporting
Artinianity through the constructed equivalence and
using the original projective arithmetic surface's already
proved Noetherian stalk.

## New theorem B: the real finite horizontal fibre has Artinian stalks

`ForwardVerticalFibreStalkArtinian.lean`:

- uses existing `LocallyQuasiFinite` for the actual FINITE
  morphism `E.D→Spec O_K` and Mathlib's
  `IsLocallyArtinian (e.fiber v)`;
- proves `IsArtinianRing (W.presheaf.stalk z)` from
  Artinian affine sections localized at z, reusing
  `IsAffineOpen.isLocalization_stalk` and
  `IsArtinianRing.localization_artinian`;
- uses the REAL closed immersion
  `W=E_v→E.D` and Mathlib's first isomorphism theorem
  to construct

```
  O_{E,e}/(I_v·O_{E,e}) ≃+* O_{W,z}
```

under ONE explicit geometric identity:

```
  ker((W→E).stalkMap z)
      = Ideal.map ((E→X).stalkMap e) I_v(x).
```

This identity is `originalHorizontalVertical_kernelBaseChangeCondition`.
It is an equality of actual **stalk kernels**, not an
assumption that an intersection number, length or final
Arakelov pairing has a desired value.

The source composes both real ring equivalences to obtain

```
  O_{X,x}/(I_E+I_v) ≃+* O_{W,z}.
```

The Artinianity of O_{W,z} then proves finite ORIGINAL
surface-stalk module length, with NO hArtinian/hFinite/hDimension
hypothesis supplied by the caller.

All this remains conditional only on the exact base-change
stalk-kernel equation.

## New theorem C: remove the local Krull-dimension hypothesis

`ForwardVerticalFibreQuotientDimension.lean` transports the
proved Artinianity back to the original quotient. It derives

```
  Ring.KrullDimLE 0 (O_{X,x}/(I_E+I_v))
```

from hKernel and the actual projective-Noetherian geometry.
It then supplies the previous
`originalHorizontalVertical_finiteContribution` with the
constructed dimension-zero witness: the caller no longer
supplies hDimension, hArtinian or finite local length.
The finite actual residue-field condition is deliberately
still explicit (an infinite residue field must NOT be
silently assigned `Nat.card=0`).

## New theorem D: the GLOBAL sheaf base-change equation is derived

`ForwardVerticalIdealSheafBaseChange.lean` applies two
already-proved Mathlib theorems directly to original geometry:

`pullbackRightPullbackFstIso` gives the canonical iso

```
  E ×_X (X ×_S Spec κ(v)) ≅ E ×_S Spec κ(v) = W,
```

compatible with the actual projections to E.

`Scheme.IdealSheafData.ker_fst_of_isClosedImmersion`
gives the genuine GLOBAL ideal sheaf identity

```
  ker(E ×_X X_v → E)
      = (ker(X_v → X)).comap E.ι.
```

The source derives equality of its support with the ACTUAL
finite base fibre `(E.ι≫C.f)^{-1}{v}`, and finiteness from
the earlier finite-fibre producer. No new global ideal sheaf
is built and no numeric intersection invariance is assumed.

**Exact remaining local bridge**: transport this global
`IdealSheafData.comap` equality to the pointwise
stalk ideal equality `hKernel`. This requires the affine
localization/pullback ideal comparison, or the existing
`Algebra.TensorProduct.quotIdealMapEquivTensorQuot`
plus the canonical fibre-pasting iso. It has NOT been proved
by the global sheaf equation alone.

## Noncircular forward chain at end of VII

Existing DRR finite-flat Cartier divisor E
→ actual finite vertical fibre W
→ true horizontal and vertical immersion-stalk kernels
→ **new** first+third quotient iso to horizontal stalk
→ **new** quotient iso to W.stalk conditional on hKernel
→ genuine Artinian W.stalk from finite geometry
→ **new** finite surface-local quotient length
→ correct residue-weighted arithmetic local sum
→ prior finite/Green Arakelov pairing interface.

In parallel the full GLOBAL ideal sheaf base-change comparison
is now a proved source-level target with the correct canonical
pullback isomorphism. This narrows the hKernel predecessor.

Still open after the exact stalk comparison:
- finite residual field and residue-degree comparison in
  the original finite-fibre geometry;
- individual vertical special-fibre components and multiplicities;
- arbitrary height-one Weil-to-Cartier equivalence on a regular
  arithmetic surface (the effective relative Cartier class is
  not all of the Weil divisor group);
- diagonal adjunction, source-normalized Green residue and
  rational-function principal divisor invariance;
- §3 actual determinant-metric insertion, then full §4
  Faltings RR, §5 Hodge and §6 Noether.

## Focused verification, each job <=280s

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalStalkQuotientComparison.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalStalkQuotientComparisonAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalFibreStalkArtinian.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalFibreStalkArtinianAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalFibreQuotientDimension.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalFibreQuotientDimensionAudit.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalIdealSheafBaseChange.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardVerticalIdealSheafBaseChangeAudit.lean
```

Do not invoke the multi-thousand-task Faltings umbrella rebuild,
duplicate the already imported main branch or trigger GitHub
Actions under the exhausted minutes budget.
