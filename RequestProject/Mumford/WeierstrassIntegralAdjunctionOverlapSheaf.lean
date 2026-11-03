module

public import RequestProject.Mumford.WeierstrassIntegralAdjunctionOverlapLine
public import RequestProject.Archimedean.ExtensionAffineConormal

/-!
# Genuine sheaf-level gluing square on the original Weierstrass overlap

The original Z- and Y-chart adjunction line SHEAVES are independently
constructed as `tilde` of their ACTUAL conormal/exterior modules.
The original coordinate homomorphisms to B_z (the true projective overlap
ring) induce actual morphisms of affine schemes Spec B_z → Spec A, Spec B_z
→ Spec B. We pull back those ORIGINAL SHEAVES along these original
maps, use the existing canonical `affineTildePullbackIso`, and identify
their scalar-extended modules by the already constructed integral
`originalAdjunctionOverlapTransport`.

The result is an actual isomorphism of O_(Spec B_z)-module SHEAVES,
not merely a scalar equation or a Picard-class identity. The map
inherits the generator normalization proved on the ORIGINAL two
adjunction modules: it has no arbitrary comparison unit. The intended
proper genus-one curve's scheme pushout/gluing and its Hodge
cohomology/determinant are still separate geometric constructions.
Nothing here asserts general-genus Mumford or Quillen normalization.

No Lean compilation or axiom audit was run. Source candidate only.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open ArithCoh.Archimedean ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)

private abbrev A := affineRing a
private abbrev Y := infinityAffineRing a
private abbrev T := yOverlap a

private noncomputable def sourceOverlapAlgebra :
    Algebra (A a) (T a) :=
  (affineToInfinityLocalization a).toRingHom.toAlgebra

local instance : Algebra (A a) (T a) := sourceOverlapAlgebra a

/-- Actual spectrum map of the original projective-coordinate pullback
from the Y-localization to the original affine Z chart. -/
noncomputable def affineAdjunctionOverlapSpecMap :
    Spec (.of (T a)) ⟶ Spec (.of (A a)) :=
  Spec.map (CommRingCat.ofHom (affineToInfinityLocalization a).toRingHom)

/-- Actual localization spectrum map into the original infinity chart. -/
noncomputable def infinityAdjunctionOverlapSpecMap :
    Spec (.of (T a)) ⟶ Spec (.of (Y a)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Y a) (T a)))

/-- Actual sheaf-pullback comparison for the original affine Z-chart
adjunction sheaf. Its codomain is the genuine scalar-extended module
on the original overlap ring (not a chosen rank-one presentation). -/
noncomputable def originalAffineAdjunctionOverlapSheafIso :
    (Scheme.Modules.pullback (affineAdjunctionOverlapSpecMap a)).obj
      (affineDualizingSheaf a) ≅
        tilde (ModuleCat.of (T a)
          (T a ⊗[A a] affineAdjunctionLine a)) :=
  (affineTildePullbackIso
    (CommRingCat.ofHom (affineToInfinityLocalization a).toRingHom)).app
      (ModuleCat.of (A a) (affineAdjunctionLine a)) ≪≫
    (tilde.functor (CommRingCat.of (T a))).mapIso
      (algebraExtendScalarsTensorIso (A := T a)
        (ModuleCat.of (A a) (affineAdjunctionLine a)))

/-- The equally genuine comparison for the original Y-chart sheaf.
The map to the overlap is the original localization homomorphism. -/
noncomputable def originalInfinityAdjunctionOverlapSheafIso :
    (Scheme.Modules.pullback (infinityAdjunctionOverlapSpecMap a)).obj
      (infinityAdjunctionSheaf a) ≅
        tilde (ModuleCat.of (T a)
          (T a ⊗[Y a] infinityAdjunctionLine a)) :=
  (affineTildePullbackIso
    (CommRingCat.ofHom (algebraMap (Y a) (T a)))).app
      (ModuleCat.of (Y a) (infinityAdjunctionLine a)) ≪≫
    (tilde.functor (CommRingCat.of (T a))).mapIso
      (algebraExtendScalarsTensorIso (A := T a)
        (ModuleCat.of (Y a) (infinityAdjunctionLine a)))

/-- A constructed sheaf ISOMORPHISM on the actual original overlap:
the pullback of the genuine Z-chart dualizing sheaf is identified
with the pullback of the genuine Y-chart dualizing sheaf.

Every arrow is an actual module-sheaf pullback, scalar extension, or
the integral and generator-normalized line equivalence from
`WeierstrassIntegralAdjunctionOverlapLine`. -/
noncomputable def originalWeierstrassAdjunctionSheafOverlapIso :
    (Scheme.Modules.pullback (affineAdjunctionOverlapSpecMap a)).obj
      (affineDualizingSheaf a) ≅
    (Scheme.Modules.pullback (infinityAdjunctionOverlapSpecMap a)).obj
      (infinityAdjunctionSheaf a) :=
  originalAffineAdjunctionOverlapSheafIso a ≪≫
    (tilde.functor (CommRingCat.of (T a))).mapIso
      (originalAdjunctionOverlapTransport a).toModuleIso ≪≫
    (originalInfinityAdjunctionOverlapSheafIso a).symm

end ArithCoh.Mumford.WeierstrassChart
