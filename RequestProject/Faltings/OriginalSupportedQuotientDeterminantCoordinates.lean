import RequestProject.Faltings.OriginalInsertionMiddleMixedImage
import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! First exact carrier/frame application for the quotient Haar-to-norm-line
calculation. The original supported H0 equivalence is used literally. The
finite determinant image is transported from the retained quotient basis to
the canonical norm-line basis, with its actual scalar exposed.
This is not yet the all-rank covolume formula or the norm-line metric. The
unit determinant denominator is not replaced by the trivial line.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open scoped TensorProduct Classical
local macro "supportQuotientActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "supportQuotientDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private abbrev originalSupportedRestrictionH0 :=
  HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0

/-- The already constructed original closed-immersion cohomology comparison. -/
def originalSupportedQuotientEquiv :
    HR (baseHom C.f) (restrictQuot E.ι N) 0 ≃ₗ[𝓞 K]
      originalSupportedRestrictionH0 C E N :=
  ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv
    E.ι ((Scheme.Modules.pullback E.ι).obj N) 0 C.f

include hN in
private theorem originalSupportedQ_finite :
    Module.Finite (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0) :=
  (supportQuotientActual% actualMiddleQ_finite) C E N hN

include hN in
private theorem originalSupportedH0_finite :
    Module.Finite (𝓞 K) (originalSupportedRestrictionH0 C E N) := by
  letI := originalSupportedQ_finite C E N hN
  exact Module.Finite.equiv (originalSupportedQuotientEquiv C E N)

/-- Integral determinant image in the SAME quotient frame as the checked Haar
readback. It is not replaced by canBasis before the scalar is computed. -/
def originalSupportedQDetData :
    IntegralDeterminantData (𝓞 K) K
      (HR (baseHom C.f) (restrictQuot E.ι N) 0) := by
  letI := originalSupportedQ_finite C E N hN
  letI := (supportQuotientActual% actualMiddleQ_projective) C E N hN
  exact IntegralDeterminantData.ofBasis (𝓞 K) K _
    ((supportQuotientDiagnostic% originalMiddleQbasis) C E N hN)

/-- Exactly the canonical finite frame used by the actual horizontal norm-line
coordinate source, on the original restriction H0 rather than pushforward H0. -/
def originalSupportedCanonicalDetData :
    IntegralDeterminantData (𝓞 K) K (originalSupportedRestrictionH0 C E N) := by
  letI := originalSupportedH0_finite C E N hN
  exact IntegralDeterminantData.ofBasis (𝓞 K) K _
    ((canBasis (𝓞 K) K (originalSupportedRestrictionH0 C E N)).reindex
      (Fintype.equivFin _))

private def originalSupportedGenericEquiv :
    (K ⊗[𝓞 K] HR (baseHom C.f) (restrictQuot E.ι N) 0) ≃ₗ[K]
      K ⊗[𝓞 K] originalSupportedRestrictionH0 C E N :=
  baseChangeEquiv (K := K) (originalSupportedQuotientEquiv C E N)

private theorem originalSupported_rank :
    (originalSupportedQDetData C E N hN).rank =
      (originalSupportedCanonicalDetData C E N hN).rank := by
  have h := Fintype.card_congr
    (((originalSupportedQDetData C E N hN).basis.map
      (originalSupportedGenericEquiv C E N)).indexEquiv
        (originalSupportedCanonicalDetData C E N hN).basis)
  simpa only [Fintype.card_fin] using h

/-- Actual bQ-to-canBasis scalar, not a supplied normalization. -/
def originalSupportedBasisChangeScalar : K :=
  determinantScalar
    ((originalSupportedQDetData C E N hN).basis.reindex
      (finCongr (originalSupported_rank C E N hN)))
    (originalSupportedCanonicalDetData C E N hN).basis
    (originalSupportedGenericEquiv C E N)

theorem originalSupportedBasisChangeScalar_ne_zero :
    originalSupportedBasisChangeScalar C E N hN ≠ 0 :=
  determinantScalar_ne_zero _ _ _

/-- The literal determinant-image equality needed before any Haar or degree
readback. The underlying scalar-extension map and both frames are fixed. -/
theorem originalSupportedCanonicalDetData_lattice :
    ((originalSupportedCanonicalDetData C E N hN).lattice : Submodule (𝓞 K) K) =
      Submodule.span (𝓞 K) {originalSupportedBasisChangeScalar C E N hN} *
        ((originalSupportedQDetData C E N hN).lattice : Submodule (𝓞 K) K) := by
  have h := detIdeal_map_normalized
    ((originalSupportedQDetData C E N hN).basis.reindex
      (finCongr (originalSupported_rank C E N hN)))
    (originalSupportedCanonicalDetData C E N hN).basis
    (baseChangeEquiv (K := K) (originalSupportedQuotientEquiv C E N))
    (canLattice (𝓞 K) K (HR (baseHom C.f) (restrictQuot E.ι N) 0))
  rw [canLattice_map_baseChangeEquiv] at h
  simpa only [originalSupportedBasisChangeScalar, originalSupportedGenericEquiv,
    detIdeal_reindex, ← (originalSupportedQDetData C E N hN).lattice_eq,
    ← (originalSupportedCanonicalDetData C E N hN).lattice_eq] using h

#print axioms originalSupportedCanonicalDetData_lattice
#print axioms originalSupportedBasisChangeScalar_ne_zero
end ArithCoh.Faltings.RiemannRochConstruction
