module

public import RequestProject.DRR.ModuleDet
public import Mathlib.LinearAlgebra.Prod

/-!
# Torsion quotient determinants from the actual projective resolution

For any ideal I in a Dedekind domain R, the original exact sequence
  0 -> I -> R -> R/I -> 0
is a projective presentation of the ACTUAL torsion module R/I.
The existing determinant-of-cohomology construction therefore assigns
  modDet_K(R/I) = St_K(R) * St_K(I)^(-1).

This is the correct inverse-ideal orientation for the Mumford/Deligne
singular-fibre correction; it does not assume that I is principal.
Two torsion modules combine by the existing exact-sequence determinant
functor. These are honest module-level producers, not classes assigned
from the desired discriminant formula.

Remaining geometry: identify the global torsion cokernel omega/Omega on
an actual semistable surface with its local node presentations, and
upgrade class-level determinants to canonically trivialized K-lines.
-/

@[expose] public section
noncomputable section

universe u

namespace ArithCoh.DRR.Noether

variable {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A quotient by an arbitrary (possibly nonprincipal) ideal has a
canonical two-term projective presentation: the genuine inclusion
of the ideal into the ring, followed by the quotient projection. -/
noncomputable def idealQuotientPresentation (I : Ideal R) :
    ArithCoh.DRR.Presentation R (R ⧸ I) where
  A := I
  B := R
  i := I.subtype
  π := Submodule.mkQ I
  inj := Subtype.val_injective
  surj := Submodule.mkQ_surjective I
  exact := LinearMap.exact_subtype_mkQ I

/-- The existing determinant construction applied to the *actual*
quotient R/I, not a formal discriminant class or a free coefficient. -/
theorem modDet_idealQuotient (I : Ideal R) :
    ArithCoh.DRR.modDet (R := R) K (R ⧸ I) =
      ArithCoh.DRR.stClass R K R * (ArithCoh.DRR.stClass R K I)⁻¹ := by
  simpa only [ArithCoh.DRR.Presentation.cls] using
    (ArithCoh.DRR.modDet_eq K (idealQuotientPresentation (R := R) I))

/-- For two finite modules, multiplication of their determinant
classes is a consequence of the ORIGINAL exact-sequence functor. -/
theorem modDet_binaryProduct
    (X Y : Type u) [AddCommGroup X] [Module R X] [Module.Finite R X]
    [AddCommGroup Y] [Module R Y] [Module.Finite R Y] :
    ArithCoh.DRR.modDet (R := R) K (X × Y) =
      ArithCoh.DRR.modDet (R := R) K X * ArithCoh.DRR.modDet (R := R) K Y := by
  apply ArithCoh.DRR.modDet_exact (R := R) K (LinearMap.inl R X Y) (LinearMap.snd R X Y)
  · exact LinearMap.inl_injective
  · exact LinearMap.snd_surjective
  · exact LinearMap.exact_iff.mpr (by rw [LinearMap.range_inl])

/-- The first nontrivial finite-support regression: two real quotient
modules at possibly equal or different bad primes. -/
theorem modDet_twoIdealQuotients (I J : Ideal R) :
    ArithCoh.DRR.modDet (R := R) K ((R ⧸ I) × (R ⧸ J)) =
      (ArithCoh.DRR.stClass R K R * (ArithCoh.DRR.stClass R K I)⁻¹) *
      (ArithCoh.DRR.stClass R K R * (ArithCoh.DRR.stClass R K J)⁻¹) := by
  rw [modDet_binaryProduct (K := K), modDet_idealQuotient (K := K),
    modDet_idealQuotient (K := K)]

end ArithCoh.DRR.Noether
