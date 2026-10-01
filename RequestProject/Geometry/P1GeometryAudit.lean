module

public import Mathlib

/-!
# Round-3A capability audit: actual geometric APIs used for `ℙ¹`

Every declaration below is imported and type-checked by this file (it is part of the build).

## Used by the Round-3A construction (Proj route)

* `AlgebraicGeometry.Proj` — `P1Proj R := Proj (P1Grading R)` for the standard `ℕ`-grading of
  `R[X₀,X₁]` (`MvPolynomial (Fin 2) R`, `MvPolynomial.homogeneousSubmodule`).
* `AlgebraicGeometry.Proj.awayι`, `Proj.opensRange_awayι` — the standard charts `D₊(X₀)`, `D₊(X₁)`.
* `AlgebraicGeometry.Proj.basicOpen`, `Proj.basicOpenIsoAway`, `Proj.basicOpenIsoSpec`,
  `Proj.iSup_basicOpen_eq_top'`, `Proj.basicOpen_mul` — coordinate rings `A_(f)` of the charts,
  covering and intersections.
* `HomogeneousLocalization.Away`, `HomogeneousLocalization.Away.mk`,
  `HomogeneousLocalization.Away.isLocalization_mul`, `HomogeneousLocalization.awayMap` —
  degree-0 localizations and the overlap `A_(X₀X₁)`.
* `AlgebraicGeometry.Scheme.Opens`, `AlgebraicGeometry.Scheme.Hom.appIso`,
  `AlgebraicGeometry.IsOpenImmersion` — open subschemes and their sections.
* `AlgebraicGeometry.Scheme.Modules` (`= SheafOfModules X.ringCatSheaf`),
  `SheafOfModules`, `PresheafOfModules.ofPresheaf`, `SheafOfModules.unit`,
  `AlgebraicGeometry.Scheme.Modules.restrict` — the category where `P1Twist R n` lives.
* `TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing`, `TopCat.Sheaf.existsUnique_gluing'`,
  `TopCat.Sheaf.eq_of_locally_eq'` — used to *prove* the sheaf condition of the glued sheaves.
* `KaehlerDifferential.polynomialEquiv`, `KaehlerDifferential.D` — the ring-level Kähler modules
  `Ω¹_{R[x]/R}` (Round 2), glued into `P1KaehlerSheaf R`.
* `LaurentPolynomial.T`, `LaurentPolynomial.invert`, `LaurentPolynomial.isLocalization`.
* `CategoryTheory.GrothendieckTopology.MayerVietorisSquare.sequence_exact`,
  `CategoryTheory.Sheaf.H'`, `CategoryTheory.ShortComplex.ab_exact_iff` — used for the general
  degree-one Mayer–Vietoris comparison (`MayerVietorisBridge.lean`).

## Present but not used

* `AlgebraicGeometry.tilde` (`M ↦ M~` on `Spec R`), `SheafOfModules.IsQuasicoherent`,
  `AlgebraicGeometry.Scheme.Modules.pushforward`, `AlgebraicGeometry.Scheme.GlueData`,
  `PresheafOfModules.Monoidal` (tensor product of *presheaves* of modules),
  `CategoryTheory.Sheaf.H` (cohomology of the terminal object), `CategoryTheory.cechComplexFunctor`.

## Not found at this Mathlib commit (case-insensitive source search)

* a monoidal structure (tensor product) or internal `Hom`/dual on `X.Modules`
  (hence T5/T6 are proved as bilinear pairings of sections, not as isomorphisms in `X.Modules`);
* twisting sheaves `O(n)` on `Proj`, invertible sheaves, Picard group;
* the sheaf of relative differentials `Ω¹_{X/S}` of a morphism of schemes, and a derivation API for
  sheaves of modules on schemes (hence `P1KaehlerSheaf` is the honest glued sheaf, and its
  universal property is not proved);
* `H⁰(U, F) ≅ F(U)` for `Sheaf.H'`, and `Sheaf.H' n ⊤ ≅ Sheaf.H n`;
* vanishing of higher cohomology of quasi-coherent sheaves on affine schemes;
* comparison of Čech cohomology with sheaf cohomology.
-/

open AlgebraicGeometry CategoryTheory

#check @AlgebraicGeometry.Proj
#check @AlgebraicGeometry.Proj.awayι
#check @AlgebraicGeometry.Proj.opensRange_awayι
#check @AlgebraicGeometry.Proj.basicOpen
#check @AlgebraicGeometry.Proj.basicOpenIsoAway
#check @AlgebraicGeometry.Proj.basicOpenIsoSpec
#check @AlgebraicGeometry.Proj.iSup_basicOpen_eq_top'
#check @AlgebraicGeometry.Proj.basicOpen_mul
#check @HomogeneousLocalization.Away
#check @HomogeneousLocalization.Away.mk
#check @HomogeneousLocalization.Away.isLocalization_mul
#check @HomogeneousLocalization.awayMap
#check @MvPolynomial.homogeneousSubmodule
#check @AlgebraicGeometry.Scheme.Opens
#check @AlgebraicGeometry.Scheme.Hom.appIso
#check @AlgebraicGeometry.IsOpenImmersion
#check @AlgebraicGeometry.Scheme.GlueData
#check @AlgebraicGeometry.Scheme.Modules
#check @AlgebraicGeometry.Scheme.Modules.restrict
#check @AlgebraicGeometry.Scheme.Modules.pushforward
#check @SheafOfModules
#check @SheafOfModules.unit
#check @PresheafOfModules.ofPresheaf
#check @PresheafOfModules.Monoidal.tensorObj
#check @AlgebraicGeometry.tilde
#check @SheafOfModules.IsQuasicoherent
#check @TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
#check @TopCat.Sheaf.existsUnique_gluing'
#check @TopCat.Sheaf.eq_of_locally_eq'
#check @KaehlerDifferential
#check @KaehlerDifferential.D
#check @KaehlerDifferential.polynomialEquiv
#check @LaurentPolynomial.T
#check @LaurentPolynomial.invert
#check @LaurentPolynomial.isLocalization
#check @CategoryTheory.Sheaf.H
#check @CategoryTheory.Sheaf.H'
#check @CategoryTheory.GrothendieckTopology.MayerVietorisSquare.sequence_exact
#check @CategoryTheory.GrothendieckTopology.MayerVietorisSquare.δ
#check @CategoryTheory.ShortComplex.ab_exact_iff
#check @CategoryTheory.cechComplexFunctor
