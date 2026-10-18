# Faltings 1984: reverse §1 original-surface geometry and §2 support descent

Date: 2026-10-11. Working branch: `codex/faltings-branch`. No
new branch, no merge, no broad imports or CI jobs. This is the
next step AFTER the already committed conditional §6 Noether ->
§4 Riemann--Roch -> §3 determinant metrics -> §2 intersection.

**Important:** §1 (pp. 387--389) mainly sets geometric hypotheses
and notation, unlike the numbered theorems in §§3--8. Finishing
this reverse step means making the actual geometry and finite-support
chart realization explicit. It does NOT establish unproved geometric
regularity, semistability, theta isometries, Riemann--Roch, etc.
Those remain conditional earlier INPUTS.

## New §1 geometric producer

`RequestProject/Faltings/Calculus/Section1SurfaceGeometryReverse.lean`

- Starts from the EXISTING `ArithCoh.Curves.ProjectiveFlatRelativeCurve K`:
  an original scheme X with f:X -> Spec(O_K), an actual closed
  immersion into projective space, a proof of flatness and relative
  fibre dimension one.
- Constructs `section1ProperFlatCurve` directly from that input,
  deriving properness through the EXISTING projective-embedding theorem.
  Thus the properness of f is not a newly postulated structure field.
- Derives actual separatedness and torsion-freeness of structure-sheaf
  sections on affine opens by REUSE of the earlier proper-flat curve
  theorem; no new cohomology theory, global Riemann--Roch, or fake
  metadata surface is introduced.
- Defines `section1HeightOnePoint X` as the subtype of actual
  geometric scheme points x where
  `ringKrullDim (X.presheaf.stalk x) = 1`.
  For the ORIGINAL regular integral Noetherian arithmetic surface,
  this is the codimension-one Weil divisor locus. For a general
  projective flat model no such regularity/integrality conclusion
  is asserted.
- Defines `section1ArakelovDivisor C` as the EXISTING
  `FormalArakelovDivisor` on these geometric points, together with
  actual `NumberField.InfinitePlace K`; integer finite
  coefficients, real infinite coefficients, and finite support
  are enforced by the type.

## New finite-support independence / geometric chart theorem

`RequestProject/Faltings/Calculus/Section1SupportDescentReverse.lean`

For divisors D,E of finite Weil support, two independent local
intersection kernels k_1,k_2 and generic-degree assignments d_1,d_2
are only required to agree on supp(D) x supp(E), supp(D), supp(E).
Then the pairing defined in the EXISTING
`ArakelovPairingReverse` is proved to agree exactly.

This is substantially more local than assuming an equality of
globally defined arithmetic intersection functions. There are no
new `hPairingAgrees` / global-symmetry / RR hypotheses.

For any map f:P->Q of prime labels, define actual Weil
pushforward `D.mapDomain f`. Using the PINNED Mathlib
`Finsupp.sum_mapDomain_index` theorem twice, prove

```
finiteKernelPair k (mapDomain f D) (mapDomain f E)
   = finiteKernelPair (fun p q => k (f p) (f q)) D E,

finiteGenericDegree d (mapDomain f D)
   = finiteGenericDegree (d ∘ f) D.
```

Because the infinite fibre coefficients are unchanged, the exact
full arithmetic pairing satisfies

```
pair_{k,d} (push f D) (push f E)
   = pair_{f*k, f*d} D E.
```

In particular `arakelovPairingReverse_chart_refinement` derives
independence under an injective inclusion of a finite prime chart
when the original local kernel and degree match on the two supports.
The end theorem
`section1_arithmeticPairing_of_geometric_chart` instantiates
this on the ACTUAL scheme-theoretic height-one index of X.

The required **source-geometric compatibility of local values**
comes from the earlier §2 finite Cartier quotient-length and
Green/residue theory. It remains a local comparison hypothesis;
the equality of arithmetic pairings is its *proved conclusion*.
In particular a nonproper/self Cartier intersection must still use
the separate self-adjunction and Green-regularized metric, never
a fictitious finite length A/(f,f).

## Where the backwards sweep now stands

| Part of Faltings 1984 | Reverse reduction |
|---|---|
| §8 divisor zeta | Conditional pole/density and Gaussian interfaces, external geometries separate |
| §7 genus one | Independent genus-one branch; not a dependency of general §8 |
| §6 Noether (Thm 6) | Conditional node-correction/powered Mumford metric comparison |
| §5 Hodge index (Thm 4) | Conditional RR/theta height coefficient and vertical sign |
| §4 RR (Thm 3) | Conditional three-insertion induction and Noether constant |
| §3 (Thms 1--2) | Conditional framed determinant metric, uniqueness and theta-smoothing volume bound |
| §2 Arakelov | Conditional explicit finite/Green/infinite pairing, base-principal and sectionwise invariance |
| §1 original geometry | Actual projective-flat -> proper-flat adapter and height-one support/chart-refinement connection |

This reverse map has now REACHED THE START of the paper. Future rounds
should join conditional predecessors with the FORWARD frontier on the
same branch, starting from missing model-specific Cartier/Weil,
global semistable geometry, genuine Green normalization, and the
Theorem 1(iii) determinant insertion isometry, rather than fabricate
an imaginary §0 or re-prove the existing degree/algebra ledgers.

## Accepted versus pending

The new two §1 Lean implementation files and
`Section1ReverseAudit.lean` are SOURCE-COMMITTED. There is no
`sorry`, `admit`, or standalone custom `axiom` declaration in
these new implementation files (static check only). No new modules
were attached to `RequestProject/Faltings.lean`.

**NOT VERIFIED:** neither `lake env lean` nor `#print axioms`
has run on them in this tool runtime; no GitHub Actions job was
triggered. Compiler/kernel success must not be inferred from
source review or from earlier modules' accepted receipts.

Narrow reproducibility gate, in separate jobs <=280s:

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/Section1SurfaceGeometryReverse.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/Section1SupportDescentReverse.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/Section1ReverseAudit.lean
```

Only if these succeed should their transitive axioms be inspected
and the source's real original-geometric hypotheses discharged.
