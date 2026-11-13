# Faltings reverse iteration — principal localization to original sheaf frames

Date: 2026-10-14. Existing branch: `codex/faltings-branch`.
Starting commit: `859833ce32a73054f619cef5c9075691302ff4de`.

## Scope and mathematical result

The preceding round gave (under **explicit** integrality, every-stalk
regularity and dimension ≤2 hypotheses) a basis of the native stalk
kernel of the actual original vertical component immersion,
plus finite presentation of its actual affine ideal sections and a
unit ideal off support. This round **reuses these checked/prior-source
producers**, without postulating an effective Cartier divisor or
replacing the component with a finite-flat horizontal divisor.

### New source (uncompiled)

| File | New declaration(s) | New fact |
|---|---|---|
| `OriginalVerticalComponentBasisSpreading.lean` | `originalRegularModel_componentIdeal_existsPrincipalLocalizedBasis`; `originalRegularModel_componentIdeal_existsBasicOpenBasis`; `originalRegularModel_componentIdeal_existsMatchedPrincipalBasis` | The actual original ideal-section module has a **singleton basis after a principal localization** whose denominator avoids the true component point prime; the basic open **contains the original point**; the basis maps to a specified native stalk basis under the original localized germ. |
| `OriginalVerticalComponentPrincipalSpecLineFrame.lean` | `originalVerticalComponent_affineIdealSectionsTildeIso`; `originalVerticalComponent_principalSpecIdealLineFrame`; `originalRegularModel_componentIdeal_existsPrincipalSpecLineFrame` | The existing Mumford/Archimedean quasicoherent-tilde donor and principal-tilde basis theorem convert this SAME ideal-module basis into a **true sheaf isomorphism** with the structure sheaf over the principal localization Spec, using the singleton free sheaf comparison. |
| `OriginalVerticalComponentPrincipalBasicOpenIso.lean` | `originalAffinePrincipalBasicOpenIso`; `originalRegularModel_componentIdeal_existsCanonicalPrincipalChart` | The target principal Spec is canonically isomorphic as a **scheme** to the actual basic open of the original surface; one denominator simultaneously gives point membership, the scheme iso, and the sheaf frame on principal Spec. |
| `OriginalVerticalComponentAwayLineFrame.lean` | `originalVerticalComponent_away_hasCartierEquation`; `originalVerticalComponent_away_hasSheafLineFrame` | Off support, the true component immersion ideal has regular equation `1` on actual basic opens, and existing Vasiu ideal-sheaf frame machinery constructs genuine sheaf line frames there. |

An additional eight localized declarations/definitions and two off-support
theorems are present as source. The four corresponding
`Verification/FaltingsOriginalVerticalComponent{BasisSpreading,PrincipalSpecLineFrame,PrincipalBasicOpenIso,AwayLineFrame}Audit.lean`
files are **unexecuted** `#print axioms` probes. There is no Lean/Lake/kernel/CI acceptance in this run; all new work is U, not R.

## Donor map — exact source APIs, without rebuilding

1. `Mathlib.RingTheory.Localization.Free`:
   `Module.FinitePresentation.exists_basis_localizedModule_powers`
   provides a basis preserving the *specified original localization
   target basis*, not merely a statement that a free locus is open.
2. Prior Faltings `OriginalVerticalComponentStalkRankOne`,
   `ImmersionIdealStalkLocalization`,
   `OriginalVerticalComponentIdealSheafDonor` give the SAME original
   ring-map stalk kernel, exact affine module localization,
   finite presentation and quasicoherence.
3. `ArithCoh.Archimedean.originalIdealAffineTildeIso` constructs the
   actual original ideal sheaf's affine tilde representation, with
   `immersionIdealSectionsIso` preserving the original kernel.
4. `ArithCoh.Archimedean.principalTildeBasisFrame` and
   `ArithCoh.RelativeCanonical.freeOneIso` deliver a genuine line
   frame on canonical principal Spec; no invented trivialization.
5. `IsAffineOpen.isoSpec` and `IsLocalization.algEquiv` (Mathlib)
   show that the canonical principal Spec is the ORIGINAL open
   subscheme, not just its homeomorphic set of points.
6. `IdealSheafData.isFrameOn_regularEquationSection` (Vasiu) and
   `sectionFrameRestrictionUnitIso` (RelativeCanonical) give the
   literal off-support sheaf frame from the original unit equation.

## The exact remaining first leaf (gap 5, vertical Cartier)

The on-support source now contains two canonical descriptions of the
SAME principal neighborhood:

- `W := C.X.basicOpen r`, a genuine original surface open subscheme,
  with `originalAffinePrincipalBasicOpenIso C.X U hU r`;
- `Spec(Localization (.powers r))`, on which the pullback of the
  actual original `immersionIdealSheaf i` through the affine chart
  is source-trivialized.

**Still needed:** prove compatibility of that original basic-open scheme
iso with the composite source immersion
`Spec(Localization (.powers r)) → Spec Γ(C.X,U) → C.X`
and the actual original sheaf restriction, then transport the
principal Spec frame to `(immersionIdealSheaf i).restrict W.ι`.
Using the pre-existing original ideal inclusion comparison, produce the
on-support *regular equation* of `i.ker` on W and its
`Scheme.IdealSheafData.IsInvertible` witness. The off-support side is
now source-written with generator 1.

After these joins, apply the already constructed Vasiu
`invertibleIdeal_toModules_locallyRankOne` and DRR positive-twist
cocycle infrastructure **as a vertical Cartier twist** (not as a
`RelEffCartierDivisor` finite-flat over the number-ring base). Show
that the exact map is the original canonical inclusion.

The remaining downstream original RR obligations are unchanged:
vertical component cohomology with genuine H0/H1, arithmetic Euler
characteristic including torsion and metric, adjunction/global
intersection comparison; horizontal Green same-insertion norm,
infinite-place scaling, divisor generation/principal relations. Terminal
Noether/divisor-zeta/covering-density endpoints remain separate.
Other original parent gaps (4 Green, 3 Sym², 2 nonaffine quotient,
1 arbitrary-open invariant equalizer) were **not** advanced in this
iteration.

## Verification and integration discipline

No `lake`/`lean` binary is available in the working container.
These modules were committed through the connected GitHub repository,
with static source inspection and scoped `#print axioms` probes; a
successful compiler or kernel receipt must not be inferred. No bulk
merge was applied to DRR, Mumford, Jorgenson, Wentworth or main,
and no claims of their independent theorem acceptance are made.
