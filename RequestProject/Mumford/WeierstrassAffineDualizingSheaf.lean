module

public import RequestProject.Mumford.WeierstrassInfinityAdjunctionResidue

/-!
# The ORIGINAL affine Z-chart dualizing line, integral and singular-fibre safe

This is the complement to the previously constructed infinity-chart
adjunction line. For the ACTUAL affine Z-chart A=R[x,y]/(F),
where F=x^3+a2*x^2+a4*x+a6-y^2-a1*x*y-a3*y, use the
original regular principal conormal module (F)/(F)^2 and the
original exterior determinant of ambient differentials to construct
the true relative plane-adjunction line

  J_Z = det_A(Forms) tensor_A Hom_A((F)/(F)^2,A).

The original F was already proved monic and regular over any
commutative coefficient ring, including at singular fibres.
Thus J_Z is an actual globally free rank-one A-module, with a
specific frame and a quasi-coherent tilde sheaf.

IMPORTANT SIGN: the original plane residue map uses
F_y=-(2y+a1*x+a3), so its normalized generator corresponds
to dx/F_y, which is the NEGATIVE of the conventional invariant
differential dx/(2y+a1*x+a3). We orient J_Z by -1 in the
original conormal/exterior coordinate, rather than smuggling this
sign into the projective overlap transition.

Under formal smoothness of the original Z-chart, the ACTUAL
conormal/residue comparison sends the distinguished dualizing
generator to the previously constructed intrinsic affine
Weierstrass Kähler differential. No isomorphism is supplied
as a premise. Integral singular-fibre dualizing lines remain
defined, while the comparison to Kähler is intentionally
restricted to the smooth case.

The proper projective curve and its determinant cohomology remain open.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory
open ArithCoh.Mumford.PlaneSmoothResidue

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)
private abbrev F := affineEquation a
private abbrev A := affineRing a

/-- Genuine regular-principal plane-adjunction line on the ORIGINAL
Z chart, with no smoothness or discriminant hypothesis. -/
abbrev affineAdjunctionLine :=
  (⋀[A a]^2 (Forms R (F a))) ⊗[A a]
    Module.Dual (A a)
      (PrincipalConormalFrame.EquationIdeal (F a)).Cotangent

/-- Frame from the two ACTUAL original constructions:
ambient exterior determinant and the normal dual of (F)/(F)^2. -/
noncomputable def affineAdjunctionCoordinate :
    affineAdjunctionLine a ≃ₗ[A a] A a :=
  (TensorProduct.congr
    (ArithCoh.RelativeCanonical.determinantFrame
      (formsBasis R (F a)))
    (PrincipalConormalFrame.normalFrame (F a)
      (affineEquation_regular a))).trans
    (TensorProduct.lid (A a) (A a))

/-- Conventional Weierstrass sign: the original F was taken as
the NEGATIVE of y^2+a1*x*y+a3*y - x^3-..., so the residue
generator with coordinate 1 is dx/F_y=-omega. -/
noncomputable def affineDualizingGenerator : affineAdjunctionLine a :=
  (affineAdjunctionCoordinate a).symm (-1)

theorem affineDualizingGenerator_coordinate :
    affineAdjunctionCoordinate a (affineDualizingGenerator a) = -1 :=
  (affineAdjunctionCoordinate a).apply_symm_apply (-1)

/-- The everywhere-defined true dualizing sheaf on the original
affine Z scheme; it remains invertible on singular fibers. -/
abbrev affineDualizingSheaf :=
  tilde (ModuleCat.of (A a) (affineAdjunctionLine a))

/-- The actual free-line trivialization of this quasicoherent
sheaf, given by the conormal/exterior coordinate. -/
noncomputable def affineDualizingSheafTrivialization :
    affineDualizingSheaf a ≅
      SheafOfModules.unit (Spec (.of (A a))).ringCatSheaf :=
  ((tilde.functor (A a)).mapIso
    ((affineAdjunctionCoordinate a).toModuleIso)).trans
    (tildeSelf (R := A a))

section SmoothComparison

variable [Algebra.FormallySmooth R (A a)]

/-- The ACTUAL smooth-plane residue compares original adjunction
with original Kahler differentials; no arbitrary line map. -/
noncomputable def affineAdjunctionToKaehler :
    affineAdjunctionLine a ≃ₗ[A a] Ω[A a⁄R] :=
  (affineAdjunctionCoordinate a).trans
    (PlaneSmoothAdjunction.residueEquiv R (F a)
      (affineEquation_regular a)).symm

/-- The residue of the original dualizing generator is exactly -1. -/
theorem affineDualizingGenerator_residue :
    (PlaneSmoothAdjunction.residueEquiv R (F a)
      (affineEquation_regular a))
      (affineAdjunctionToKaehler a (affineDualizingGenerator a)) = -1 := by
  unfold affineAdjunctionToKaehler
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    affineDualizingGenerator_coordinate]

/-- The genuine dualizing generator maps EXACTLY to the SAME
intrinsic Weierstrass differential constructed earlier on A:

  omega = dx/(2y+a1*x+a3).

The sign is derived from the original equation orientation. -/
theorem affineDualizingGenerator_toWeierstrassDifferential :
    affineAdjunctionToKaehler a (affineDualizingGenerator a) =
      smoothAffineWeierstrassDifferential a := by
  apply (PlaneSmoothAdjunction.residueEquiv R (F a)
    (affineEquation_regular a)).injective
  rw [affineDualizingGenerator_residue]
  change (-1 : A a) =
    (PlaneSmoothAdjunction.residueEquiv R (F a)
      (affineEquation_regular a))
      (-invariantDifferential a (affineEquation_regular a))
  rw [map_neg, invariantDifferential_residue]

end SmoothComparison
end ArithCoh.Mumford.WeierstrassChart
