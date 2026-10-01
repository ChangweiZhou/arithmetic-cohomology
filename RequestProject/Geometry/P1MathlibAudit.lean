module

public import Mathlib

/-!
# Capability audit of the pinned Mathlib for the `ℙ¹` geometry of Round 2

Every declaration below is actually imported and type-checked by this file (it is part of the full
build).  Declarations that were searched for and **not found** are listed at the end; for these
the search was a case-insensitive `rg` over the installed `Mathlib/` sources.

## Found and type-checked

* Schemes and `Spec`: `AlgebraicGeometry.Scheme`, `AlgebraicGeometry.Spec`.
* Projective spectrum: `AlgebraicGeometry.Proj` (the scheme `Proj 𝒜` of a graded ring),
  `AlgebraicGeometry.Proj.awayι` (the affine charts `Spec A_(f) → Proj 𝒜`),
  `AlgebraicGeometry.Proj.isSeparated`.  Affine space `AlgebraicGeometry.AffineSpace`.
* Sheaves of modules: `AlgebraicGeometry.Scheme.Modules`, `AlgebraicGeometry.tilde` (`M ↦ M~` on
  `Spec R`), `AlgebraicGeometry.Scheme.Modules.pushforward`, `SheafOfModules.IsQuasicoherent`.
* Sheaf cohomology: `CategoryTheory.Sheaf.H` (defined as `Ext` from the constant sheaf `ℤ`),
  the Mayer–Vietoris sequence `CategoryTheory.GrothendieckTopology.MayerVietorisSquare.sequence_exact`.
* Čech complexes: `CategoryTheory.cechComplexFunctor` (abstract, for a family of objects of a
  category with finite products).
* Kähler differentials: `KaehlerDifferential.polynomialEquiv` (`Ω[R[X]/R] ≃ R[X]`),
  `KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale`,
  `Algebra.FormallyEtale.of_isLocalization`, `KaehlerDifferential.isLocalizedModule_map`.
* Laurent polynomials: `LaurentPolynomial`, `LaurentPolynomial.T`, `LaurentPolynomial.invert`,
  `Polynomial.toLaurent`, `LaurentPolynomial.isLocalization` (`R[T;T⁻¹] = R[X]_X`).

## Searched for and not found (no usable API at this Mathlib version)

* projective space `ℙ¹_R` / `ℙⁿ_R` as a named scheme (only the general `Proj`);
* the twisting sheaves `O(n)` on `Proj`, invertible sheaves / line bundles / Picard group of a
  scheme;
* affine vanishing of higher cohomology of quasi-coherent sheaves (`H^i(Spec A, M~) = 0`);
* comparison of Čech cohomology of an affine cover with `Sheaf.H` for quasi-coherent sheaves;
* derived global sections `RΓ` as an object of a derived category of modules;
* locally free / projective direct images, cohomology and base change;
* the sheaf of relative differentials `Ω¹_{X/S}` on a scheme, dualizing sheaves, and
  Serre / Grothendieck duality.

**Consequence (Path B).**  The Round-2 development builds the standard two-affine Čech model of
`ℙ¹_R` explicitly from the chart rings `R[x]`, `R[y]`, `R[x,x⁻¹]` (`P1Cech.lean`) and labels all
cohomology objects `P1Cech.*`.  The missing bridge to actual sheaf cohomology is exactly:
(1) `O(n)` as an object of `(Proj R[X₀,X₁]).Modules`, (2) affine vanishing for quasi-coherent
sheaves, (3) identification of the Mayer–Vietoris / Čech sequence of the standard cover with the
explicit complex.
-/

open AlgebraicGeometry CategoryTheory

#check @AlgebraicGeometry.Scheme
#check @AlgebraicGeometry.Spec
#check @AlgebraicGeometry.Proj
#check @AlgebraicGeometry.Proj.awayι
#check @AlgebraicGeometry.Proj.isSeparated
#check @AlgebraicGeometry.AffineSpace
#check @AlgebraicGeometry.Scheme.Modules
#check @AlgebraicGeometry.tilde
#check @AlgebraicGeometry.Scheme.Modules.pushforward
#check @SheafOfModules.IsQuasicoherent
#check @CategoryTheory.Sheaf.H
#check @CategoryTheory.GrothendieckTopology.MayerVietorisSquare.sequence_exact
#check @CategoryTheory.cechComplexFunctor
#check @KaehlerDifferential.polynomialEquiv
#check @KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale
#check @Algebra.FormallyEtale.of_isLocalization
#check @KaehlerDifferential.isLocalizedModule_map
#check @LaurentPolynomial.T
#check @LaurentPolynomial.invert
#check @Polynomial.toLaurent
#check @LaurentPolynomial.isLocalization
