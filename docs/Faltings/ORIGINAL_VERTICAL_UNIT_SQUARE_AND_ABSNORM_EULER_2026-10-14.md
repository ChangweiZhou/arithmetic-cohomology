# Faltings reverse gap-5 continuation: literal unit square and log absolute norm

**Date:** October 14, 2026 (New York)
**Branch:** `codex/faltings-branch`
**Starting HEAD:** `0f06725921f4fabf8c67aa3f75f1d66e1e5634a7`
**Acceptance:** **U / uncompiled source only.** No Lean/Lake/kernel/CI test ran for
these new modules. The five focused verification files are **unexecuted**
`#print axioms` probes. The checked R baseline has not changed.

## Actual original vertical geometry retained

For the exact original vertical height-one point `x`, finite place `v`,
and true projective flat original surface `C.X`:

- `i := originalVerticalComponentImmersion C x v hx : C_v ⟶ C.X`;
- `I := i.ker` and `j := I.subschemeι : I.subscheme ⟶ C.X`;
- `e := originalVerticalComponent_nativeSubschemeIso C x v hx :
  C_v ≅ I.subscheme`, satisfying `e.hom ≫ j = i`;
- `N` is the genuine line sheaf, `M := N(C_v)` is the SAME previously
  defined original positive vertical twist.
- The actual original restriction units are `η_j(M)` and `η_i(M)`.

All the original integrality, regular-local dimension, height-one and
flat-family hypotheses are stated explicitly in the existing producer
lemmas, not inferred from arbitrary Cartier models.

## New result (source U): restriction-unit-normalized supported isomorphism

`RequestProject/Faltings/Calculus/OriginalVerticalComponentNormalizedRestrictionUnit.lean`

- `originalIso_opensRange_eq_top`: an actual scheme isomorphism
  `e:D≅J` has full opens range, with the pointwise inverse `e.inv`
  providing actual preimages.
- `originalIso_restrictAdjunction_unit_isIso`: the pinned Mathlib
  open-immersion restriction adjunction acts by an invertible restriction
  of every actual open along the same scheme isomorphism.
- `originalIso_pullbackUnit_isIso`: apply the EXISTING
  `SerreLambda.pullbackUnit_restrict` unique-left-adjoint comparison
  to deduce that the genuine module pullback/pushforward unit `η_e(F)`
  is an iso, not a chosen isomorphism.
- `originalOverXIso_unitNormalizedSupportedIso`: specialize the
  existing **DRR.Divisor.exists_unit_factor** theorem for
  `e.hom ≫ j = i`, producing the actual sheaf isomorphism
  `β : j_* j^*M ≅ i_* i^*M` **together with** the original literal
  map equation

  ```lean
  (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫ β.hom =
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M
  ```

- `originalRegularModel_verticalNormalizedSupportedIso` attaches this
  construction to the exact Faltings original component rather than an
  auxiliary substitute. No finite-flat horizontal divisor or quotient
  naturality *hypothesis* is introduced.

This is stronger than the previous abstract over-X supported-sheaf
isomorphism. The unit square is built from the actual scheme morphisms
and their adjunction composition, not guessed from an isomorphism.

## New result (source U): exact row with the LITERAL original component

`RequestProject/Faltings/Calculus/OriginalVerticalComponentLiteralOriginalExactRow.lean`

The native exact row from the previous round,
`0 → N → M → j_*j^* M → 0`, is transported by the new normalized `β`.

- The resulting actual original row is
  ```
  0 → N → N(C_v) → i_* i^* N(C_v) → 0 .
  ```
- Its first arrow is the previously proved-in-source
  `originalRegularModel_verticalCanonicalInsertion`, constructed from
  the SAME original ideal `i.ker` and its literal inclusion.
- Its second arrow is the literal original restriction-unit `η_i(M)`,
  not just any map with isomorphic cokernel.
- Exactness is transported using the pinned
  `ShortComplex.isoMk`/`ShortComplex.shortExact_of_iso` donor.
- The source neither sets H¹(C_v,M|C_v) to zero nor assumes C_v finite
  flat over `Spec O_K`.

The iso construction and its detailed compatibility proofs are NEW
source code and remain U pending typecheck.

## A necessary correction to earlier source (source U)

`OriginalVerticalComponentSupportedCohomology.lean` previously
attempted to compose

```
baseHom (C_v → Spec κ(v))
baseHom (Spec κ(v) → Spec O_K)
```

directly. That was **ill-typed**: the second map's codomain is
`Γ(Spec κ(v), ⊤)`, whereas the first map's domain is `κ(v)`.

The correction introduces the literal original ring homomorphism

```
rho : O_K → Γ(Spec κ(v),⊤) → κ(v)
```

via the pinned `Scheme.ΓSpecIso`. It proves (source U)

```
baseHom (C_v → Spec O_K) = (baseHom (C_v → Spec κ(v))).comp rho
```

using `originalVerticalComponent_overBase`,
`ClosedImmersion.baseHom_comp` and the exact `ΓSpecIso`
inverse/hom identity. This repair is important: without it,
the preceding source claim of a finite-residue scalar action
was not a well-typed Lean assertion.

## New result (source U): finite κ(v)-cohomology and Euler count

`OriginalVerticalCohomologyResidueScalar.lean` is a small,
standalone donor adapter importing no deep Faltings geometric tower:

1. The genuine Ext-derived `HR` actions from
   `R → κ → Γ(C_v,⊤)` obey
   `(rho r) • z = r • z` on the SAME cohomology group.
2. Mathlib `IsScalarTower.of_algebraMap_smul` identifies the actual
   finite-field action with restriction of the original base action.
3. From finite R-cohomology and this exact scalar tower,
   `Module.Finite.of_restrictScalars_finite` yields finite-dimensional
   κ-cohomology, without a supplied finite-dimensionality hypothesis.
4. With the existing FINITE κ(v) from the original finite place:
   `Module.finite_of_finite` proves finite underlying cohomology
   sets; `Module.natCard_eq_pow_finrank` gives exact cardinality.

`OriginalVerticalComponentFiniteResidueEuler.lean` instantiates the
adapter on the ACTUAL original component and original line restriction
`L := i^*N(C_v)` using the already obtained finite O_K-module
structure of both H⁰ and H¹.

The resulting *source-level* statements are

```
#H^q(C_v,L) = (# κ(v))^(dim_κ H^q(C_v,L))  [all q]
log #H⁰(C_v,L) - log #H¹(C_v,L)
  = (dim_κ H⁰ - dim_κ H¹) * log #(O_K / v).
```

`OriginalVerticalComponentAbsoluteNormEuler.lean` applies the
PINNED Mathlib `Ideal.absNorm`, defined from
`Submodule.cardQuot`, to give the expected coefficient

```
log #H⁰ - log #H¹
  = (dim_κ H⁰ - dim_κ H¹) * log (Ideal.absNorm v.asIdeal).
```

Both H¹ (possibly nonzero) and finite-place residue-degree
normalization are preserved. The negative sign for H¹ is explicit.

These are not finite-field geometric RR theorems:
the coefficient `dim H⁰ - dim H¹` has **not yet been identified**
with `deg L + 1 - p_a(C_v)` or the original intersection pairing.
They also do not produce an arithmetically metrized determinant
line, analytic/Green normalization, or numerical Faltings RR.

## Smallest remaining gap-5 leaves, in dependency order

1. **Independent Lean compilation/audit.** The growing source-only
   Cartier → insertion → H⁰/H¹ → determinant and residue Euler
   chain has no fresh compiler receipt. Build the five focused
   modules in dependency order, run their corresponding axiom
   probes and repair the genuine compiler/type errors. Prior
   checked work is not upgraded merely by a no-`sorry` source scan.
2. **Finite-field curve RR:** prove the literal original reduced
   proper component's Euler formula
   `dim_κ H⁰(C_v,L)−dim_κ H¹(C_v,L)=deg(L)+χ(C_v,O_Cv)`
   for its actual line bundle, including potentially singular
   components, rather than assuming a smooth P¹ component.
   The associated `1−p_a(C_v)` expression needs the arithmetic
   genus, not the geometric genus if singular.
3. **Actual vertical adjunction:** identify the original self
   intersection/conormal/canonical restrictions with
   `deg(L)` and `χ(C_v,O_Cv)`, including component
   multiplicities, surface intersection and residue degree.
   Reuse the existing Mumford/DRR surface Cartier intersection
   and conormal machinery; do not rebuild it.
4. **Metrized original arithmetic Euler/determinant:** derive
   the actual Quillen/Green-infinite norm contribution, as
   distinct from a Pic(O_K)-CLASS identity or the finite
   torsion-cardinality logarithm just constructed.
5. **Global RR final assembly:** horizontal same-insertion Green
   normalization, principal-divisor rules, divisor generation,
   archimedean scaling; then Noether/zeta and the independent
   2021 degeneration proof. Reverse parent gaps 4→3→2→1
   remain unchanged by this round.

The current source candidate resolves the previous *map-level
unit square* and *finite-field cardinal/norm normalization* leaves
as mathematical authoring obligations, not as Lean-certified results.
The first unproved **mathematical theorem** downstream is now the
actual finite-field curve RR/adjunction comparison. The first
**validation** blocker is still compilation of the source tree.

## Repo source/audit inventory

New modules:
- `OriginalVerticalComponentNormalizedRestrictionUnit.lean`
- `OriginalVerticalComponentLiteralOriginalExactRow.lean`
- `OriginalVerticalCohomologyResidueScalar.lean`
- `OriginalVerticalComponentFiniteResidueEuler.lean`
- `OriginalVerticalComponentAbsoluteNormEuler.lean`

Source fix:
- `OriginalVerticalComponentSupportedCohomology.lean` repaired
  the ill-typed residue ringhom composition.

Five focused unexecuted `Verification/Faltings...Audit.lean`
files were authored; the old supported-cohomology audit was
updated to include the repaired residue map.

The new modules reuse pinned Mathlib and existing DRR,
SerreLambda, Vasiu and original Faltings interfaces. No
additional branch, bulk donor merge or new numerical
axiom/hypothesis has been created.
