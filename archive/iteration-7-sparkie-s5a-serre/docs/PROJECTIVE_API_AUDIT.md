# Projective finiteness API audit

Audited dependency: Mathlib commit
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`, Lean 4.28.0.
This is a source/API audit, not a theorem proving that no alternative proof exists.

## Existing usable ingredients

- `AlgebraicGeometry/ProjectiveSpectrum/Basic.lean`: actual `Proj`,
  `toSpecZero`, `basicOpenIsoSpec`, `basicOpenIsoAway`, `awayι_toSpecZero`,
  `iSup_basicOpen_eq_top'`, and standard homogeneous affine covers
- `ProjectiveSpectrum/Proper.lean`: properness of `Proj.toSpecZero` for an algebra
  finite-type over the degree-zero part
- `Modules/Tilde.lean`: affine tilde sheaves, the affine adjunction and local
  presentations. This is not graded-module sheafification on Proj
- `Algebra/Category/ModuleCat/Sheaf/Quasicoherent.lean`: actual local presentations,
  `SheafOfModules.IsQuasicoherent`, `SheafOfModules.IsFinitePresentation`
- `Algebra/Category/ModuleCat/Presheaf/Monoidal.lean` and `Sheafification.lean`:
  sectionwise presheaf tensor and sheafification; these can support a genuine
  sheaf tensor after proving the needed local comparison laws
- `RingTheory/MvPolynomial/Homogeneous.lean`:
  `homogeneousSubmodule_one_eq_span_X`, `homogeneousSubmodule_one_pow`
- `RingTheory/Finiteness/Subalgebra.lean`: finite generation of products and powers
  of submodules; together these prove finite polynomial graded pieces
- Covariant Ext long exact sequences and Noetherian finite submodule/quotient
  APIs exist. Their required base-ring linearity and geometric identification
  must still be connected at each use

The adjacent inspected APIs did not supply a general Proj twisting-module sheaf,
Serre twist-generation/vanishing theorem, projective-morphism finiteness theorem,
or proper coherent-cohomology finiteness theorem. The supplied project implements
actual twists on P¹ by two-chart gluing, which is narrower.

## The exact next dependency

For `S = R[X₀,…,X_N]` and every integer `n`, construct an actual sheaf
`PNTwist R N n : (Proj (MvPolynomial.homogeneousSubmodule (Fin (N+1)) R)).Modules`
and prove, naturally under standard-open restriction,

`Γ(D₊(f), PNTwist R N n) ≃ₗ[(S_f)₀] (S_f)_n`

for positive-degree homogeneous `f`, with standard-coordinate local frames and
an `N = 1` isomorphism recovering the existing `P1Twist`.

Here `(S_f)_n` must be constructed as an actual degree-n homogeneous localization
module, with its restriction maps. Neither its definition nor the sheaf's
definition may include any cohomology-finiteness field. Shifted-free graded-module
sheafification suffices for this dependency; general graded-module sheafification
would be a reusable extension.

This is the next dependency, not a claim that its proof alone establishes F1.
The subsequent route requires local-to-global generation and the actual higher
cohomology bounds needed by dimension shifting, as specified in `ROUND4E_SPEC.md`.

## Scoped results and candidates

- Canonical-base-ring-linear P¹ H⁰/H¹ finite-free coordinates
- Finite polynomial graded pieces for any finite variable set
- The finite standard affine cover of actual Pᴺ
- Equivalence between a finite projective geometric model and C7 finiteness,
  with actual derived sheaf cohomology; flatness discharges only torsion-freeness
- Identification of the P¹ gluing-defined base map with the actual Proj structure
  morphism, being prepared separately

Finite polynomial graded pieces, the actual finite affine standard cover of Pᴺ,
and its proper structure morphism are now independently compiled, with 14 fresh
axiom receipts for the corresponding geometry slice. See `ROUND4E_A.md` and
`verification/round4e-geometry/`.

The P¹ base-action/structure-map and actual-HR boundary candidates remain
unverified. General projective-curve F1 and the requested no-finiteness-input
principal endpoint remain unproved.
