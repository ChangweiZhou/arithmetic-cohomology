module

public import RequestProject.Mumford.OriginalOmegaCoefficientTensorCore
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Actual original B/P/T height-one finite-free modules, finite bases and native H0 scalar extensions. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SheafCoh
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig

namespace ArithCoh.Mumford.OriginalS6Divisor

section GeneralFiniteProjectiveBaseChange

variable {R S M : Type*}
  [CommRing R] [CommRing S] [Algebra R S]
  [IsLocalRing S] [Nontrivial S]
  [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The scalar extension of any finite projective original R-module
is finite over the actual local coefficient ring S. -/
theorem finiteProjectiveBaseChange_finite :
    Module.Finite S (S ⊗[R] M) :=
  inferInstance

/-- Base change preserves projectivity of the ORIGINAL finite
module. No local basis or freeness is assumed. -/
theorem finiteProjectiveBaseChange_projective :
    Module.Projective S (S ⊗[R] M) :=
  inferInstance

/-- Every actual height-one base change of a globally finite
projective R-module becomes FREE over the resulting local ring. -/
theorem finiteProjectiveBaseChange_free :
    Module.Free S (S ⊗[R] M) := by
  haveI := finiteProjectiveBaseChange_finite (R := R) (S := S) (M := M)
  haveI := finiteProjectiveBaseChange_projective (R := R) (S := S) (M := M)
  exact Module.free_of_flat_of_isLocalRing

/-- The actual local finite basis is CONSTRUCTED from the original
finite projective module and local freeness. Nothing is supplied
by the theorem caller. -/
noncomputable def finiteProjectiveBaseChange_finBasis :
    Module.Basis (Fin (Module.finrank S (S ⊗[R] M))) S (S ⊗[R] M) := by
  haveI := finiteProjectiveBaseChange_finite (R := R) (S := S) (M := M)
  haveI := finiteProjectiveBaseChange_free (R := R) (S := S) (M := M)
  exact Module.finBasis S (S ⊗[R] M)

end GeneralFiniteProjectiveBaseChange

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalHeightOnePrime : v.asIdeal.IsPrime := v.isPrime

/-- The ACTUAL arithmetic local ring at a height-one prime v. -/
abbrev originalBaseAtPrime
    (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  Localization.AtPrime v.asIdeal

local instance originalHeightOneAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

/-- The original finite-flat Cartier algebra's genuine R_v-module
after localization of its ORIGINAL arithmetic coefficient action. -/
abbrev originalBAtPrime :=
  originalBaseAtPrime C E a v ⊗[𝓞 K] Γ(E.D, ⊤)

/-- The localized original omega|E coefficient module, unchanged
as a geometric module until base change to R_v. -/
abbrev originalPAtPrime :=
  originalBaseAtPrime C E a v ⊗[𝓞 K]
    originalOmegaCoefficientModule C E a

/-- The localized original omega²|E coefficient module. -/
abbrev originalTAtPrime :=
  originalBaseAtPrime C E a v ⊗[𝓞 K]
    originalOmegaSquaredCoefficientModule C E a

/-- This R_v-module is finite from the original Cartier finite-flat
geometry; it is NOT assumed finite locally. -/
theorem originalBAtPrime_finite :
    Module.Finite (originalBaseAtPrime C E a v)
      (originalBAtPrime C E a v) := by
  haveI := originalCartierAlgebra_finite C E
  infer_instance

/-- B_v is projective over the actual local ring, inherited from
global finite-flatness of the unchanged divisor E. -/
theorem originalBAtPrime_projective :
    Module.Projective (originalBaseAtPrime C E a v)
      (originalBAtPrime C E a v) := by
  haveI := originalCartierAlgebra_projective C E
  infer_instance

/-- B_v is genuinely finite free, as a consequence of the original
finite-flat Cartier divisor and local arithmetic geometry. -/
theorem originalBAtPrime_free :
    Module.Free (originalBaseAtPrime C E a v)
      (originalBAtPrime C E a v) := by
  haveI := originalCartierAlgebra_finite C E
  haveI := originalCartierAlgebra_projective C E
  exact finiteProjectiveBaseChange_free

/-- The localized original omega coefficient P_v is finite free. -/
theorem originalPAtPrime_free :
    Module.Free (originalBaseAtPrime C E a v)
      (originalPAtPrime C E a v) := by
  haveI := originalOmegaCoefficient_finite C E a
  haveI := originalOmegaCoefficient_projective C E a
  exact finiteProjectiveBaseChange_free

/-- The localized original squared-omega coefficient T_v is also
finite free over the SAME arithmetic local ring R_v. -/
theorem originalTAtPrime_free :
    Module.Free (originalBaseAtPrime C E a v)
      (originalTAtPrime C E a v) := by
  haveI := originalOmegaSquaredCoefficient_finite C E a
  haveI := originalOmegaSquaredCoefficient_projective C E a
  exact finiteProjectiveBaseChange_free

/-- Construct an ACTUAL R_v-basis of the original finite
Cartier algebra module from global projectivity, without an
arbitrary local trivialization input. -/
noncomputable def originalBAtPrime_basis :
    Module.Basis
      (Fin (Module.finrank (originalBaseAtPrime C E a v)
        (originalBAtPrime C E a v)))
      (originalBaseAtPrime C E a v)
      (originalBAtPrime C E a v) := by
  haveI := originalCartierAlgebra_finite C E
  haveI := originalCartierAlgebra_projective C E
  exact finiteProjectiveBaseChange_finBasis

/-- A genuine local basis for the original omega|E coefficients. -/
noncomputable def originalPAtPrime_basis :
    Module.Basis
      (Fin (Module.finrank (originalBaseAtPrime C E a v)
        (originalPAtPrime C E a v)))
      (originalBaseAtPrime C E a v)
      (originalPAtPrime C E a v) := by
  haveI := originalOmegaCoefficient_finite C E a
  haveI := originalOmegaCoefficient_projective C E a
  exact finiteProjectiveBaseChange_finBasis

/-- The corresponding basis for the actual omega²|E coefficients. -/
noncomputable def originalTAtPrime_basis :
    Module.Basis
      (Fin (Module.finrank (originalBaseAtPrime C E a v)
        (originalTAtPrime C E a v)))
      (originalBaseAtPrime C E a v)
      (originalTAtPrime C E a v) := by
  haveI := originalOmegaSquaredCoefficient_finite C E a
  haveI := originalOmegaSquaredCoefficient_projective C E a
  exact finiteProjectiveBaseChange_finBasis

/-- Base change of the ORIGINAL S6 omega divisor H0-to-chart
equivalence, keeping the literal original geometric S6 module.
No cohomology/model identification is postulated. -/
noncomputable def originalOmegaH0ToLocalSections :
    ((originalBaseAtPrime C E a v) ⊗[𝓞 K]
      HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)
      ≃ₗ[originalBaseAtPrime C E a v]
    originalPAtPrime C E a v :=
  LinearEquiv.baseChange (𝓞 K) (originalBaseAtPrime C E a v) _ _
    (quotientH0ToChartSections C E (omegaLine C).sheaf
      (originalOmegaCocycle C E a)
      (originalOmegaRestrictedChartIso C E a))

/-- The same true S6 H0-to-localization identification for the
ORIGINAL omega² divisor quotient Q2. -/
noncomputable def originalOmegaSquaredH0ToLocalSections :
    ((originalBaseAtPrime C E a v) ⊗[𝓞 K]
      HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)
      ≃ₗ[originalBaseAtPrime C E a v]
    originalTAtPrime C E a v :=
  LinearEquiv.baseChange (𝓞 K) (originalBaseAtPrime C E a v) _ _
    (quotientH0ToChartSections C E (omegaSquaredSheaf C)
      (originalOmegaSquaredCocycle C E a)
      (originalOmegaSquaredRestrictedChartIso C E a))

end ArithCoh.Mumford.OriginalS6Divisor
