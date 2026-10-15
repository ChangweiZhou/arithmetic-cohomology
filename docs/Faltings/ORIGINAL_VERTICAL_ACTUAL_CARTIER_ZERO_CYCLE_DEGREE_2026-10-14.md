# Faltings reverse gap-5: actual affine Cartier zero-cycle degree

**Iteration:** 2026-10-14 (America/New_York)  
**Branch:** `codex/faltings-branch` (existing; no new branch).  
**Starting HEAD:** `16357af64667188443b61965d86489df3765799c`.

## Acceptance and verification boundary

**All seven new Lean files are source-only U, not kernel-certified R.**
The seven matching verification files contain unexecuted
`#print axioms` commands. There is no local `lean`/`lake`
binary, and no Actions Lean typecheck has been run on this
new source chain. The absence of `sorry` or `axiom` is
a static source check only and is insufficient to establish
successful elaboration. Earlier uncompiled source remains a
dependency and is not retroactively certified.

## Existing input, not rebuilt

The original arithmetic surface is
`C : ProjectiveFlatRelativeCurve K`. Given the genuine
height-one vertical point `x` above `v`, retain
`D := originalVerticalComponentScheme C x v hx` and
`p := originalVerticalComponentToResidueField C x v hx :
  D ⟶ Spec κ(v)`.
The original (D) need not be a smooth curve or
geometrically connected.

For a real affine closed immersion `a : Z ⟶ D`, including
a potentially *nonreduced* Cartier point-thickening,
and a genuine locally rank-one `L : D.Modules`:

1. `originalVerticalComponentToResidueField_isProper` is
   already authored for the **literal original** `D`.
2. The pinned Mathlib equivalence
   `IsFinite.iff_isProper_and_isAffineHom` makes
   `Z → Spec κ(v)` **finite**, from properness of the
   composite and affineness of `Z` and `Spec κ(v)`.
3. The existing `Γ(Spec κ(v))≅κ(v)` and
   `IsFinite.finite_app` (true finite ring map)
   give a finite set of actual structure sections
   `A := Γ(Z,O_Z)`, *without a reducedness hypothesis*.
4. The existing `RelativeCanonical.lineFrameCocycle`
   and `lineFrameIso` identify an actual line sheaf
   with its own transition-cocycle chart sheaf.
   The existing `DRR.Divisor.chartSec_invertible`
   constructs an invertible module of actual chart
   sections. **No independent Picard or projectivity
   proof is reconstructed.**
5. The pinned `IsArtinianRing.of_finite` and
   `Finite (MaximalSpectrum A)`, together with
   `Subsingleton (CommRing.Pic A)`, are already
   packaged in the previous producer
   `originalFiniteField_finiteAlgebraInvertibleLinearEquiv`.
6. `SheafCoh.H0AddEquiv` and its sheaf naturality,
   plus `DRR.Divisor.restrictQuot_linearEquiv`, are
   already checked/source donor APIs for `H⁰`.

## New source — genuinely original zero-cycle geometry

### `OriginalFiniteFieldActualAffineLineSections.lean`

`originalAffine_lineSheafSections_invertible` takes a real affine,
separated scheme `X` and a genuine locally rank-one sheaf `L`,
derives a finite affine atlas from compactness, identifies `L`
with its original chart-cocycle module, and applies
`DRR.Divisor.chartSec_invertible`. It concludes

`Module.Invertible Γ(X,O_X) Γ(X,L)`.

No global basis is supplied. Crucially this applies to
nonreduced zero-cycles; it is a statement about the actual
sheaf and actual section module.

### `OriginalVerticalComponentActualAffineCycle.lean`

Defines no replacement cycle. For the literal `a:Z→D` it gives
the following source candidates:

- `originalVerticalComponent_affineClosedCycle_isFinite`:
  the true map `Z→Spec κ(v)` is finite.
- `originalVerticalComponent_affineClosedCycle_isSeparated`:
  separatedness follows from the true proper composite.
- `originalVerticalComponent_affineClosedCycle_sectionsFinite`:
  `Finite Γ(Z,O_Z)` from the actual finite-ring morphism over
  the actual finite residue field.
- `originalVerticalComponent_affineClosedCycle_lineSections_invertible`:
  `Module.Invertible Γ(Z,O_Z) Γ(Z,a^*L)`.

The corresponding local Cartier assumption is not needed to
deduce invertibility of the **restricted line sheaf**; it
enters the later *insertion exact sequence* `L(-Z)→L→a_*a^*L`.

### `OriginalVerticalComponentActualCycleDegree.lean`

Uses the exact `κ(v)`-algebra structure
`(baseHom (a≫p)).toAlgebra` on `A := Γ(Z,O_Z)`
and the restricted action `Module.compHom` on
`P:=Γ(Z,a^*L)`. The scalar tower compatibility is
proved from their **same** original ring hom, rather
than supplied as a normalization premise.

The existing finite-algebra semilocal Picard donor yields

```
Γ(Z,a^*L) ≃ₗ[κ(v)] Γ(Z,O_Z)
finrank_{κ(v)} Γ(Z,a^*L) = finrank_{κ(v)} Γ(Z,O_Z).
```

The right side is the genuine *scheme-theoretic finite
zero-cycle degree*, independent of the line `L`.
It is **not defined using χ** and is valid for nonreduced
Cartier subschemes as well.

## New source — connect it to the ACTUAL DRR H⁰ term

### `OriginalFiniteFieldDerivedH0Sections.lean`

Promotes the existing
`SheafCoh.H0AddEquiv` (Mathlib Ext-based H⁰ equals
sheaf sections) to the genuine base-linear equivalence

```
HR φ L 0 ≃ₗ[R] Γ(X,L)
```

with the R-action from exactly the same `φ : R→Γ(X,O_X)`.
Linearity follows from the **existing**
`H0AddEquiv_comp_mk₀` applied to `baseAct φ L r`.
This is a narrow generic donor and avoids recreating
cohomology or Čech complexes.

### `OriginalVerticalComponentActualCycleH0Degree.lean`

The genuine original supported quotient has cohomology

```
HR (baseHom p) (a_*a^*L) 0
  ≃ₗ[κ(v)] HR (baseHom (a≫p)) (a^*L) 0
  ≃ₗ[κ(v)] Γ(Z,a^*L)
  ≃ₗ[κ(v)] Γ(Z,O_Z).
```

The first map is the pre-existing all-degree
closed-immersion donor; the second is the above genuine
derived-H⁰ linearization; the third is the real affine
invertible section module/Picard theorem.

Thus the previously missing Euler RHS now has an
**independent** geometric interpretation:

```
degree_{κ(v)} Z := finrank_{κ(v)} Γ(Z,O_Z)
χ(D,L) − χ(D,L(-Z)) = degree_{κ(v)} Z
```

for the **actual affine Cartier** closed `Z⊂D`,
using the previously authored honest six-term
DRR exact sequence, not an assumed RR identity.
The possibly nonzero `H¹(D,L)` remains present;
only `H¹(Z,a^*L)` vanishes by the affineness of `Z`.

## New source — exact finite-place logarithmic and length normalizations

`OriginalVerticalComponentActualCycleLogDegree.lean`
combines that same geometric equality with the existing
`originalVerticalComponent_cartierAffineInsertion_logEuler`:

```
Δ(log |H⁰(D,L)| − log |H¹(D,L)|)
      = (degree_{κ(v)} Z) · log (Ideal.absNorm v.asIdeal).
```

No arbitrary residue cardinal or archimedean metric enters.
The original number-ring ideal norm is the pinned
Mathlib `Ideal.absNorm`.

`OriginalVerticalComponentActualCycleLength.lean`
uses pinned `Module.length_eq_finrank` for vector
spaces to relate that same degree to genuine length:

```
(degree_{κ(v)} Z : ℕ∞) =
  Module.length κ(v) Γ(Z,O_Z).
```

It does **not** yet decompose this global finite-field
length into local stalk lengths multiplied by residue degrees;
that would be an additional geometric theorem needed for
the surface intersection pairing.

## Bisection / remaining first mathematical leaf

The **finite affine Cartier zero-cycle degree step** has reached
the requested original scheme, actual section module, actual
derived H⁰, true κ(v) action, and independent geometric degree
in authored source. No new source-style abstract algebra is
needed for it.

The first remaining *mathematical* theorem to construct is now:

1. **Global divisor-class generation/moving:** every relevant
   line bundle `L` on the literal **possibly singular** reduced
   integral component `D=C_v` must be related to
   `O_D` by a chain of actual Cartier effective
   zero-cycle insertions (including inverses/differences),
   with compatible line-sheaf isomorphisms and scheme-theoretic
   degrees. Do not falsely assume that every singular closed
   point itself is an effective Cartier divisor.
2. **Finite-field RR:** telescoping the genuine Euler
   increment under those actual insertions and using
   `p_a(D)=1−χ(D,O_D)` should give
   `χ(D,L)=deg(L)+1−p_a(D)`, with the degree of
   `L` proved independent of its divisor presentation.
3. **Original surface adjunction:** connect that true curve
   degree and arithmetic genus to the original vertical
   self-intersection, dualizing line and local intersection
   lengths, with residue-degree and component-multiplicity
   normalization. Mumford's smooth-plane local residue
   adjunction is **not by itself** sufficient for arbitrary
   singular components.
4. **Metrized arithmetic comparison/global RR:** the
   earlier Picard-class determinant is not yet the original
   metrized determinant/finite + archimedean arithmetic
   degree; horizontal Green factor, infinite scaling,
   principal relations and final Noether/zeta endpoints
   also remain open.

**Certification blocker:** before promoting even the finite
Cartier-cycle result from U to R, run Lean in dependency order,
repair all elaboration errors, and execute the seven
`Verification/Faltings...Audit.lean` axiom probes.
This iteration did not run or claim those checks. Parent
families 4,3,2,1 remain unadvanced.

## New file inventory

- `OriginalFiniteFieldActualAffineLineSections.lean`
- `OriginalVerticalComponentActualAffineCycle.lean`
- `OriginalVerticalComponentActualCycleDegree.lean`
- `OriginalFiniteFieldDerivedH0Sections.lean`
- `OriginalVerticalComponentActualCycleH0Degree.lean`
- `OriginalVerticalComponentActualCycleLogDegree.lean`
- `OriginalVerticalComponentActualCycleLength.lean`
- Seven corresponding unexecuted `Verification/Faltings...Audit.lean` files.

No new branch; no bulk DRR/Mumford/Mathlib replacement.
