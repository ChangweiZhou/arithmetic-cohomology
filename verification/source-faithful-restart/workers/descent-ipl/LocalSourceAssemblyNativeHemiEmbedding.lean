import Iut.Anabelian.Genuine.Punctured
import Pi1.Orbicurve.EllipticSubfield

/-!+# The original global and local hemi cores in one actual function closure

The coordinate-ring map of the SAME Weierstrass curve is injective under field
base change. Its fraction-field lift and the original local `Genuine.ιF` embed
the global function field into the ORIGINAL local generic function closure.
Both x and y are the actual local generic coordinates. This provides the marked
common ambient field needed to apply the existing `HemiTY.multTY_bc` theorem;
no arbitrary replacement function field, common t/y, or ramification equality
is assumed.

The short fraction-map proof is the exact elementary beginning of the existing
EllipticCurves FunctionFieldBaseChange proof, avoiding that file's unrelated
MulByTwo/Three imports. UNVERIFIED; no owner compiler launched.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyNativeHemiEmbedding

open WeierstrassCurve Polynomial Iut.Anabelian

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  (E : WeierstrassCurve k)
local notation "EK" => E.map (algebraMap k K)

private def coordinateMap : E.toAffine.CoordinateRing →+* (EK).toAffine.FunctionField :=
  (algebraMap (EK).toAffine.CoordinateRing (EK).toAffine.FunctionField).comp
    (Affine.CoordinateRing.map E.toAffine (algebraMap k K))

private theorem coordinateMap_injective : Function.Injective (coordinateMap (K := K) E) := by
  change Function.Injective
    ((algebraMap (EK).toAffine.CoordinateRing (EK).toAffine.FunctionField).comp
      (Affine.CoordinateRing.map E.toAffine (algebraMap k K)))
  intro a b hab
  have hc : Affine.CoordinateRing.map E.toAffine (algebraMap k K) a =
      Affine.CoordinateRing.map E.toAffine (algebraMap k K) b :=
    (IsFractionRing.injective (EK).toAffine.CoordinateRing (EK).toAffine.FunctionField) hab
  exact Affine.CoordinateRing.map_injective (W' := E.toAffine)
    (f := algebraMap k K) (algebraMap k K).injective hc

/-- Actual fraction-field extension of the original Weierstrass coordinate map. -/
def functionFieldMap : E.toAffine.FunctionField →+* (EK).toAffine.FunctionField :=
  IsFractionRing.lift (A := E.toAffine.CoordinateRing)
    (g := coordinateMap (K := K) E) (coordinateMap_injective (K := K) E)

theorem functionFieldMap_coordinate (a : E.toAffine.CoordinateRing) :
    functionFieldMap (K := K) E (algebraMap E.toAffine.CoordinateRing _ a) =
      coordinateMap (K := K) E a :=
  IsFractionRing.lift_algebraMap (g := coordinateMap (K := K) E)
    (coordinateMap_injective (K := K) E) a

theorem functionFieldMap_x :
    functionFieldMap (K := K) E (Genuine.xF E) = Genuine.xF EK := by
  rw [Genuine.xF, functionFieldMap_coordinate]
  change algebraMap (EK).toAffine.CoordinateRing (EK).toAffine.FunctionField
    (Affine.CoordinateRing.map E.toAffine (algebraMap k K)
      (Affine.CoordinateRing.mk E.toAffine (C X))) = _
  rw [Affine.CoordinateRing.map_mk]
  simp only [Polynomial.map_C, Polynomial.map_X, Polynomial.coe_mapRingHom] <;> rfl

theorem functionFieldMap_y :
    functionFieldMap (K := K) E (Genuine.yF E) = Genuine.yF EK := by
  rw [Genuine.yF, functionFieldMap_coordinate]
  change algebraMap (EK).toAffine.CoordinateRing (EK).toAffine.FunctionField
    (Affine.CoordinateRing.map E.toAffine (algebraMap k K)
      (Affine.CoordinateRing.mk E.toAffine X)) = _
  rw [Affine.CoordinateRing.map_mk, Polynomial.map_X] <;> rfl

theorem functionFieldMap_constants (a : k) :
    functionFieldMap (K := K) E (algebraMap k E.toAffine.FunctionField a) =
      algebraMap K (EK).toAffine.FunctionField (algebraMap k K a) := by
  change functionFieldMap (K := K) E
    (algebraMap E.toAffine.CoordinateRing E.toAffine.FunctionField
      (Affine.CoordinateRing.mk E.toAffine (C (C a)))) = _
  rw [functionFieldMap_coordinate]
  change algebraMap (EK).toAffine.CoordinateRing (EK).toAffine.FunctionField
    (Affine.CoordinateRing.map E.toAffine (algebraMap k K)
      (Affine.CoordinateRing.mk E.toAffine (C (C a)))) = _
  rw [Affine.CoordinateRing.map_mk]
  simp only [Polynomial.map_C, Polynomial.coe_mapRingHom] <;> rfl

/-- The same fraction map as a k-algebra map, with constants square proved. -/
def functionFieldAlgHom : E.toAffine.FunctionField →ₐ[k] (EK).toAffine.FunctionField where
  toRingHom := functionFieldMap (K := K) E
  commutes' a := by
    rw [IsScalarTower.algebraMap_apply k K (EK).toAffine.FunctionField]
    exact functionFieldMap_constants (K := K) E a

/-- The global function field inside the ORIGINAL local function closure. -/
def globalEmbedding : E.toAffine.FunctionField →ₐ[k] Genuine.Ω EK :=
  ((Genuine.ιF EK).restrictScalars k).comp (functionFieldAlgHom (K := K) E)

theorem globalEmbedding_x : globalEmbedding (K := K) E (Genuine.xF E) = Genuine.xG EK := by
  change Genuine.ιF EK (functionFieldMap (K := K) E (Genuine.xF E)) = _
  rw [functionFieldMap_x] <;> rfl

theorem globalEmbedding_y : globalEmbedding (K := K) E (Genuine.yF E) = Genuine.yG EK := by
  change Genuine.ιF EK (functionFieldMap (K := K) E (Genuine.yF E)) = _
  rw [functionFieldMap_y] <;> rfl

/-- The existing subfield-orbicurve API's marking is the SAME native x. -/
theorem globalEmbedding_tE : AffOrbicurve.tE (globalEmbedding (K := K) E) = Genuine.xG EK :=
  globalEmbedding_x (K := K) E

/-- The existing subfield-orbicurve API's marking is the SAME native y. -/
theorem globalEmbedding_yE : AffOrbicurve.yE (globalEmbedding (K := K) E) = Genuine.yG EK :=
  globalEmbedding_y (K := K) E

end Iut.SourceFaithful.LocalSourceAssemblyNativeHemiEmbedding

#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeHemiEmbedding.functionFieldMap_constants
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeHemiEmbedding.functionFieldMap_x
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeHemiEmbedding.functionFieldMap_y
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeHemiEmbedding.globalEmbedding
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeHemiEmbedding.globalEmbedding_tE
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeHemiEmbedding.globalEmbedding_yE
