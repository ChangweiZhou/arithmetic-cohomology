module

public import RequestProject.DRR.Divisor.RelativeCartierCore
public import RequestProject.DRR.Divisor.InsertionKernel
public import RequestProject.DRR.Divisor.ClosedUnitEpi
public import RequestProject.DRR.Divisor.SheafLambdaExact
public import RequestProject.TwistGeneration.KernelLinearSequences
public import RequestProject.ClosedImmersion.DerivedTransport
public import RequestProject.ProjectiveFiniteness.AffineQuasicoherent
public import RequestProject.SerreLambda.FibreCohomologyVanishing
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import RequestProject.DRR.Divisor.InsertionGeometricCore

/-!
# CUBE-H2: divisor insertion for effective relative Cartier divisors finite flat over the base

Let `p : X ⟶ S = Spec R` be a scheme over a Dedekind domain `R`, and let `D ⊂ X` be an effective
relative Cartier divisor which is finite and flat over `S` (`RelEffCartierDivisor p`). For a line
bundle `N` on `X` (`LocallyRankOne N`), put `N(-D) := ker(N ⟶ ι_* ι^* N)`.

* `insertionSequence_shortExact`: `0 ⟶ N(-D) ⟶ N ⟶ ι_* ι^* N ⟶ 0` is short exact. This is the
  actual kernel sequence of the actual unit `N ⟶ ι_* ι^* N`, an epimorphism by
  `closedImmersion_unit_epi`.
* `restrictQuot_linearEquiv`: `H^q(X, ι_* ι^* N) ≃ₗ[R] H^q(D, ι^* N)`, by the existing all-degree
  closed-immersion transport.
* `restrictQuot_H_subsingleton`: `H^q(X, ι_* ι^* N) = 0` for `q > 0`. The divisor `D` is affine,
  being finite over the affine `S`, and `ι^* N` is quasi-coherent.
* `finite_restrict_H0`: `H⁰(D, N|_D)` is a finite `R`-module once `H⁰(X, N)` and `H¹(X, N(-D))` are.
* **`lambdaClass_insertion` (class-level divisor insertion).**
  `λ(N) = λ(N(-D)) · Det_R H⁰(D, N|_D)` in `Pic R`. This is `sheafLambdaClass_exact_of_H1_subsingleton`
  applied to the insertion sequence: no Čech complex and no vanishing of `H²(X, N(-D))` is used.

This is CUBE-H. The identification of `N(-D)` with `𝒪(-D) ⊗ N`, needed to read the cross-effect as a
statement about tensor products of line bundles, is not part of this file.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

section Sequence

variable {X D : Scheme.{u}} (ι : D ⟶ X)

end Sequence

section Quotient

variable {X D : Scheme.{u}} (ι : D ⟶ X) [IsClosedImmersion ι] {R : Type u} [CommRing R]
  (p : X ⟶ Spec (CommRingCat.of R))

end Quotient

section Divisor

variable {R : Type} [CommRing R] {X : Scheme.{0}}

namespace RelEffCartierDivisor

variable {p : X ⟶ Spec (CommRingCat.of R)} (E : RelEffCartierDivisor p)

end RelEffCartierDivisor

end Divisor

section ClassLevel

variable {R : Type} [CommRing R] [IsDomain R] [IsDedekindDomain R] (K : Type) [Field K]
  [Algebra R K] [IsFractionRing R K] {X : Scheme.{0}}

/-- The λ-class `Det H⁰(X, L) · (Det H¹(X, L))⁻¹ ∈ Pic R` of an `𝒪_X`-module over `S = Spec R`. -/
abbrev lambdaClass (p : X ⟶ Spec (CommRingCat.of R)) (L : X.Modules)
    [Module.Finite R (HR (baseHom p) L 0)] [Module.Finite R (HR (baseHom p) L 1)] :
    CommRing.Pic R :=
  sheafLambdaClass K (baseAction (baseHom p) L) ⊤

variable {p : X ⟶ Spec (CommRingCat.of R)} (E : RelEffCartierDivisor p)

omit [IsDomain R] [IsDedekindDomain R] in
omit [IsDomain R] [IsDedekindDomain R] in
/-- **CUBE-H2. Class-level divisor insertion.** For an effective relative Cartier divisor `D`
finite flat over `S = Spec R` and a line bundle `N` on `X` whose `N` and `N(-D)` have finite
`H⁰`, `H¹`,

`λ(N) = λ(N(-D)) · Det_R H⁰(D, N|_D)` in `Pic R`. -/
theorem lambdaClass_insertion (N : X.Modules) (hN : LocallyRankOne N)
    [Module.Finite R (HR (baseHom p) N 0)] [Module.Finite R (HR (baseHom p) N 1)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι N) 0)]
    [Module.Finite R (HR (baseHom p) (twistDown E.ι N) 1)] :
    haveI := finite_restrict_H0 E N hN
    lambdaClass K p N = lambdaClass K p (twistDown E.ι N) *
      modDet K (HR (baseHom (E.ι ≫ p)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
  haveI := finite_restrict_H0 E N hN
  have hS := abelianInsertionSequence_shortExact E.ι N hN
  haveI h31 := E.restrictQuot_H_subsingleton N hN 1 one_pos
  haveI : Module.Finite R (HR (baseHom p) (restrictQuot E.ι N) 0) :=
    Module.Finite.equiv (restrictQuot_linearEquiv E.ι p N 0).symm
  haveI : Module.Finite R (HR (baseHom p) (restrictQuot E.ι N) 1) :=
    module_finite_of_subsingleton
  have h := sheafLambdaClass_exact_of_H1_subsingleton hS
    (baseAction (baseHom p) (twistDown E.ι N)) (baseAction (baseHom p) N)
    (baseAction (baseHom p) (restrictQuot E.ι N)) (insertion_comm₁ E N) (insertion_comm₂ E N)
    ⊤ K h31
  rw [lambdaClass, lambdaClass, h, modDet_congr K (restrictQuot_linearEquiv E.ι p N 0)]

end ClassLevel

end ArithCoh.DRR.Divisor
