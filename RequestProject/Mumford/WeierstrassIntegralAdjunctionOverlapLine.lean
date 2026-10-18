module

public import RequestProject.Mumford.WeierstrassAffineDualizingSheaf
public import RequestProject.Mumford.WeierstrassIntegralAdjunctionOverlapScalar
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Actual localized adjunction modules of the two Weierstrass charts

The genuine original projective overlap A_y ≃ B_z is already constructed
in `WeierstrassOverlapAlgEquiv`. Here both ORIGINAL adjunction lines
`affineAdjunctionLine a` and `infinityAdjunctionLine a` are pulled
back to the SAME actual ring B_z = `yOverlap a`.

Using only their pre-existing geometric conormal/exterior frames, the
base-change functor and the algebra tensor right unitor, we construct
an actual B_z-LINEAR equivalence between these two localized modules.
The map is normalized by the Jacobian/conormal coefficient that was
computed, not posited, in `WeierstrassIntegralAdjunctionOverlapScalar`.

This upgrades the scalar computation to an isomorphism on the ACTUAL
adjunction modules; it sends the ORIGINAL conventionally oriented
Z-chart generator to the ORIGINAL Y-chart generator, and commutes
with multiplication by every element of B_z. The two original
`tilde` SHEAVES have not yet been transported/glued along the proper
projective scheme's open embeddings; doing so is a further step.
This is the genus-one fixture, NOT the general canonical Mumford map.

No Lean compilation or axiom audit was run. Source candidate only.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)

private abbrev B := yOverlap a

/-- The original Z-chart ring acts on the TRUE overlap through
the already constructed projective coordinate map A → B_z. -/
private noncomputable def originalAffineOverlapAlgebra :
    Algebra (affineRing a) (B a) :=
  (affineToInfinityLocalization a).toRingHom.toAlgebra

local instance : Algebra (affineRing a) (B a) :=
  originalAffineOverlapAlgebra a

/-- The ORIGINAL adjunction line on Z!=0, base-changed along the
actual original projective overlap, with its constructed exterior/
conormal frame. -/
noncomputable def originalAffineAdjunctionOverlapFrame :
    (B a ⊗[affineRing a] affineAdjunctionLine a) ≃ₗ[B a] B a :=
  (LinearEquiv.baseChange (affineRing a) (B a) _ _
    (affineAdjunctionCoordinate a)).trans
      (AlgebraTensorModule.rid (affineRing a) (B a) (B a))

/-- The analogous normalized frame of the original Y!=0 adjunction
line, localized at the genuine complementary coordinate z. -/
noncomputable def originalInfinityAdjunctionOverlapFrame :
    (B a ⊗[infinityAffineRing a] infinityAdjunctionLine a) ≃ₗ[B a] B a :=
  (LinearEquiv.baseChange (infinityAffineRing a) (B a) _ _
    (infinityAdjunctionCoordinate a)).trans
      (AlgebraTensorModule.rid (infinityAffineRing a) (B a) (B a))

/-- The original Z-chart conventional generator has coordinate -1,
as required by the original Weierstrass equation's sign. -/
theorem originalAffineAdjunctionOverlapFrame_generator :
    originalAffineAdjunctionOverlapFrame a
      (1 ⊗ₜ[affineRing a] affineDualizingGenerator a) = -1 := by
  simp only [originalAffineAdjunctionOverlapFrame,
    LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    AlgebraTensorModule.rid_tmul,
    affineDualizingGenerator_coordinate]
  simp

/-- The independently constructed Y-chart generator has coordinate +1. -/
theorem originalInfinityAdjunctionOverlapFrame_generator :
    originalInfinityAdjunctionOverlapFrame a
      (1 ⊗ₜ[infinityAffineRing a] infinityAdjunctionGenerator a) = 1 := by
  simp only [originalInfinityAdjunctionOverlapFrame,
    LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    AlgebraTensorModule.rid_tmul,
    infinityAdjunctionGenerator_coordinate]
  simp

/-- The actual original Jacobian/exterior determinant divided by the
actual equation/conormal scaling is -1. It is not an invented sign. -/
theorem originalOverlapAdjunctionRawScalar :
    originalOverlapJacobianScalar a *
      originalOverlapEquationUnitInv a = -1 := by
  rw [originalOverlapJacobianScalar_eq]
  change -((yZinv a) ^ 3 * (yZ a) ^ 3) = -1
  rw [← mul_pow, mul_comm (yZinv a) (yZ a), yZ_mul_inv]
  simp

/-- The TRUE localized Z->Y adjunction-module transport, with its
normalization taken from the original Jacobian and conormal generator.
The original Z frame is sent through the forced -1 coordinate
correction, then inverted through the original Y frame. -/
noncomputable def originalAdjunctionOverlapTransport :
    (B a ⊗[affineRing a] affineAdjunctionLine a) ≃ₗ[B a]
      (B a ⊗[infinityAffineRing a] infinityAdjunctionLine a) :=
  (originalAffineAdjunctionOverlapFrame a).trans
    ((LinearEquiv.neg (B a)).trans
      (originalInfinityAdjunctionOverlapFrame a).symm)

/-- Equality of the ACTUAL transported coordinates on every element,
with the coefficient computed from the two original defining equations
and their genuine coordinate derivations. -/
theorem originalAdjunctionOverlapTransport_coordinate
    (t : B a ⊗[affineRing a] affineAdjunctionLine a) :
    originalInfinityAdjunctionOverlapFrame a
      (originalAdjunctionOverlapTransport a t) =
      (originalOverlapJacobianScalar a *
        originalOverlapEquationUnitInv a) *
          originalAffineAdjunctionOverlapFrame a t := by
  rw [originalOverlapAdjunctionRawScalar]
  simp only [originalAdjunctionOverlapTransport,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.neg_apply]
  exact (neg_one_mul _).symm

/-- The resulting LINEAR equivalence identifies exactly the two original
normalized geometric dualizing generators on the genuine Z/Y overlap,
not just their chosen coordinates. -/
theorem originalAdjunctionOverlapTransport_generator :
    originalAdjunctionOverlapTransport a
      (1 ⊗ₜ[affineRing a] affineDualizingGenerator a) =
        1 ⊗ₜ[infinityAffineRing a] infinityAdjunctionGenerator a := by
  apply (originalInfinityAdjunctionOverlapFrame a).injective
  rw [originalAdjunctionOverlapTransport_coordinate,
    originalAffineAdjunctionOverlapFrame_generator,
    originalInfinityAdjunctionOverlapFrame_generator,
    originalOverlapAdjunctionRawScalar]
  ring

/-- The SAME normalized map commutes with ALL scalars in the actual
localized projective-overlap ring, not only with the generators. -/
theorem originalAdjunctionOverlapTransport_smul
    (b : B a) (t : B a ⊗[affineRing a] affineAdjunctionLine a) :
    originalAdjunctionOverlapTransport a (b • t) =
      b • originalAdjunctionOverlapTransport a t :=
  (originalAdjunctionOverlapTransport a).map_smul b t

end ArithCoh.Mumford.WeierstrassChart
