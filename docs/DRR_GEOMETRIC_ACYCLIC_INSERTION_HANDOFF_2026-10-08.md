# Actual geometric acyclic divisor-insertion determinant maps — 2026-10-08

This round connects the integral exact-row engine to genuine geometric cohomology maps. The implementation is in `RequestProject/DRR/Divisor/AcyclicInsertionMaps.lean` and `CurveAcyclicInsertionMaps.lean`, under `ArithCoh.DRR.Divisor`.

## Actual geometric row

Let `p:X → Spec R`, let `E` be an effective relative Cartier divisor finite flat over the base, and let `N` be a locally rank-one module sheaf on `X`. The explicit acyclicity input is

\[
H^1(X,N(-E))=0.
\]

The injection is the actual `H'mapR` of the geometric kernel inclusion `N(-E) → N`. The restriction is the actual `H'mapR` of the adjunction unit `N → ι_*ι^*N`, followed by the proved all-degree closed-immersion cohomology equivalence. In particular, its target is the actual `H⁰(E,N|_E)`, not an arbitrary replacement module.

`acyclicInsertionRow` constructs

\[
\boxed{0\to H^0(X,N(-E))\to H^0(X,N)\to H^0(E,N|_E)\to0.}
\]

The proof uses the previously constructed geometric insertion sequence and its actual long exact cohomology sequence. Injectivity and exactness are proved for these maps. Surjectivity follows because the actual connecting map has target `H¹(X,N(-E))=0`; it is not a supplied row-exactness or determinant identity.

`acyclicInsertionH1_subsingleton` additionally proves `H¹(X,N)=0`. The supported divisor quotient has vanishing positive cohomology, and exactness of the actual sequence makes the map from the zero source `H¹(X,N(-E))` onto `H¹(X,N)` surjective.

## Integral determinant map

For the generic construction, assume `R` is a Dedekind domain, `K` is its fraction field, and the two H⁰ modules on `X` are finite. Finiteness of the supported H⁰ quotient follows from the actual cohomology sequence and the proved vanishing. Its projectivity follows from finite-flat support and the restricted line bundle, using the earlier geometric torsion-freeness theorem. `acyclicInsertionQuotient_projective` proves this property; it is not a new projectivity assumption.

`acyclicDeterminantData` chooses a generic basis and uses `IntegralDeterminantData.ofBasis` to construct its actual invertible determinant-image lattice. It uses the same coordinate recipe as the existing S6 constructor. There is no chosen free integral generator or assumed comparison scalar.

The projective quotient gives an integral section of the actual row. `acyclicInsertionDeterminant` constructs an integral equivalence

\[
\boxed{
\det_{\rm lat}H^0(X,N(-E))\otimes_R\det_{\rm lat}H^0(E,N|_E)
\xrightarrow{\sim}\det_{\rm lat}H^0(X,N).
}
\]

Here `det_lat` is exactly the determinant lattice of the generic image, fixed by the equality field of the constructed `IntegralDeterminantData`. The map is the actual row-splitting determinant, with its coordinate scalar calculated from the geometric row. `acyclicInsertionDeterminant_eq_of_section` proves that every integral section gives the same map on the full tensor determinant line.

## Arithmetic-curve realization

`CurveAcyclicInsertionMaps` takes a supplied `ProjectiveFlatRelativeCurve K`, a genuine finite-flat relative Cartier divisor on it, and a line bundle `N`. The checked geometric finiteness results supply all three H⁰ finiteness inputs. The checked Cartier-tensor identification proves that `N(-E)` is a line bundle, so curve finiteness applies to that actual sheaf as well. Finite-flat support supplies quotient projectivity.

Thus `curveAcyclicInsertionDeterminant` and `curveAcyclicInsertionDeterminant_eq_of_section` require the geometric curve, divisor and line bundle and the acyclicity condition, without supplied determinant frames, assumed finite/projective H⁰ modules, or an assumed determinant comparison.

The acyclicity condition has not been removed. In particular, applying this construction to an untwisted unit-sheaf insertion on a positive-genus curve requires care: the relevant H¹ vanishing is not automatic. Realizing arbitrary insertion sequences, with their full degree-one cohomology and torsion, still requires compatible finite perfect models.

## Exact declarations

| File | Main declarations (under `ArithCoh.DRR.Divisor`) |
|---|---|
| `AcyclicInsertionMaps.lean` | `acyclicInsertionInjection`, `insertionRestrictionOnX`, `acyclicInsertionRestriction`, `acyclicInsertionRow`, `acyclicInsertionH1_subsingleton`, `acyclicInsertionQuotient_projective`, `acyclicDeterminantData`, `acyclicInsertionDeterminant`, `acyclicInsertionDeterminant_eq_of_section` |
| `CurveAcyclicInsertionMaps.lean` | `curveAcyclicKernelData`, `curveAcyclicMiddleData`, `curveAcyclicQuotientData`, `curveAcyclicQuotient_projective`, `curveAcyclicInsertionDeterminant`, `curveAcyclicInsertionDeterminant_eq_of_section` |

The new exhaustive audit target is `RequestProject.DRR.Divisor.AcyclicInsertionAudit`, which selects all public/private/generated declarations in both implementation modules.

## What is still needed for DRR

The map here acts on the actual H⁰ determinant-image lattices. It has not yet been compared, as an actual normalized line map, with the separately constructed chosen-embedding S6 finite-model determinant. No determinant of the entire derived cohomology complex is inferred for arbitrary schemes or outside the stated acyclic locus.

The next comparison should carry this geometric row into the actual finite model, retain its integral lattices and maps, and prove compatibility with S6 normalization and the new short-filtration coherence theorem. Resolution/roof independence, the normalized Deligne-pairing map, absolute/global Mumford integrality and normalization, node gluing, and Hodge/spectral/Quillen realization remain separate obligations. No full DRR isometry is asserted.

## Verification

The final focused build passed 8,260 Lake jobs. The exhaustive audit kernel-checked all 49 declarations in the two implementation modules (32 generic geometric declarations and 17 arithmetic-curve declarations), including public, private and generated declarations. Their combined axiom closure is exactly `propext`, `Quot.sound` and `Classical.choice`. The source scan covered 235 local Lean files and found no prohibited proof escapes. All frozen source, import, configuration and compiler hashes remained unchanged through verification.

The adjacent `.verification.json` and `.focused-check.txt` record the final focused exhaustive kernel/axiom result, exact declaration counts, frozen local source/import/configuration hashes, compiler execution chain and compiler output. This evidence certifies the stated geometric acyclic construction, not a full shared-tree build or full DRR.
