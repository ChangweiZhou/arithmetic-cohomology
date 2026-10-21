import LocalSourceAssemblyCoricLocalization
import Iut.Anabelian.Genuine.Punctured

/-!+# Constructing the original core coordinate-ring base change

Use the checked original `isoHemi` on the literal native cores, not an
independently chosen local coordinate. The original descended-core base change
`S.baseChange` is then tensored along the ACTUAL global-to-completion field
tower. This constructs the ring component `CoreCoordinateBaseChange` used by
CoricLocalization, rather than retaining it as another input.

The native coarse coordinate is the original Weierstrass x-coordinate on each
original hemi core. Full root-stack stabilizer base change, geometric canonical
marking beyond this ring map, and the whole source poly-Lambda remain separate.
UNVERIFIED draft; no owner compiler launched.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyNativeCoreBaseChange

open NumberField Polynomial Iut.Anabelian
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open LocalSourceAssemblyCoricLocalization
open scoped TensorProduct

section NativeCoordinate
variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic]

/-- The original native hemi core's coordinate, from the actual checked
orbicurve isomorphism. This is not a new abstract polynomial replacement. -/
def nativeCoordinate : (Genuine.realize E 1 ⊥ true).A ≃ₐ[k] Polynomial k :=
  AlgEquiv.ofAlgHom (Genuine.isoHemi E).inv.f (Genuine.isoHemi E).hom.f
    (Genuine.isoHemi E).inv_hom (Genuine.isoHemi E).hom_inv

end NativeCoordinate

section TowerCoordinate
variable {M F K R : Type*} [Field M] [Field F] [Field K]
  [Algebra M F] [Algebra F K] [Algebra M K] [IsScalarTower M F K]
  [CommRing R] [Algebra M R]

/-- Ordinary tensor transitivity, retaining a specified actual descent map. -/
def descendCoordinate (s : F ⊗[M] R ≃ₐ[F] Polynomial F) :
    K ⊗[M] R ≃ₐ[K] Polynomial K :=
  (Algebra.TensorProduct.cancelBaseChange M F K K R).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) s).trans
      (polyEquivTensor' F K).symm)

theorem descendCoordinate_right (s : F ⊗[M] R ≃ₐ[F] Polynomial F) (x : R) :
    descendCoordinate s (1 ⊗ₜ[M] x) =
      (s (1 ⊗ₜ[M] x)).map (algebraMap F K) := by
  change (polyEquivTensor' F K).symm
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) s)
      ((Algebra.TensorProduct.cancelBaseChange M F K K R).symm (1 ⊗ₜ[M] x))) = _
  rw [Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change (polyEquivTensor' F K).symm (1 ⊗ₜ[F] s (1 ⊗ₜ[M] x)) = _
  simp only [coe_polyEquivTensor'_symm,
    polyEquivTensor_symm_apply_tmul_eq_smul, one_smul]

end TowerCoordinate

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27
local notation "Kw" => Iut.localCompletion (D.V.sectFin w)

/-- The ORIGINAL initial-field inclusion followed through the chosen torsion
place into its completion. No independent scalar action is introduced. -/
def initialCompletionValue : D.F →+* Kw :=
  (FinitePlace.embedding (D.V.sectFin w).maximalIdeal).comp (algebraMap D.F D.Kt)

private abbrev completionAlgebra : Algebra (WholeField D) Kw := (finiteValue D w).toAlgebra
private abbrev initialAlgebra : Algebra D.F Kw := (initialCompletionValue h27 D w).toAlgebra

local instance : Algebra (WholeField D) Kw := completionAlgebra h27 D w
local instance : SMul (WholeField D) Kw := (completionAlgebra h27 D w).toSMul
local instance : Module (WholeField D) Kw := (completionAlgebra h27 D w).toModule
local instance : Algebra D.F Kw := initialAlgebra h27 D w
local instance : SMul D.F Kw := (initialAlgebra h27 D w).toSMul
local instance : Module D.F Kw := (initialAlgebra h27 D w).toModule

theorem initialCompletionValue_constants (a : WholeField D) :
    initialCompletionValue h27 D w (algebraMap (WholeField D) D.F a) =
      finiteValue D w a := by
  change (FinitePlace.embedding (D.V.sectFin w).maximalIdeal)
    (algebraMap D.F D.Kt (algebraMap (WholeField D) D.F a)) = _
  rw [← IsScalarTower.algebraMap_apply (WholeField D) D.F D.Kt]
  rfl

local instance : IsScalarTower (WholeField D) D.F Kw :=
  IsScalarTower.of_algebraMap_eq (fun a =>
    (initialCompletionValue_constants h27 D w a).symm)

private theorem originalLocalCore_M : (originalLocalCore D w).M = ⊥ := by
  classical
  simp only [originalLocalCore, Iut.localize, Orbicurve.baseChange,
    Iut.OrbicurveDataSection.CK, Iut.OrbicurveDataSection.CF,
    Orbicurve.pmQuotient, Orbicurve.oncePunctured, AddSubgroup.map_bot]

/-- On the literal localized C_K, the genuine native hemi-core coordinate. -/
def localNativeCoordinate : LocalCoreRing D w ≃ₐ[Kw] Polynomial Kw := by
  change (Genuine.realize (originalLocalCore D w).E
    (originalLocalCore D w).level (originalLocalCore D w).M
    (originalLocalCore D w).pm).A ≃ₐ[Kw] Polynomial Kw
  rw [originalLocalCore_M]
  exact nativeCoordinate (originalLocalCore D w).E

/-- The required ring base change is CONSTRUCTED from the actual native core
coordinates and the existing original global descent. No extra BC input. -/
def coreCoordinateBaseChange : CoreCoordinateBaseChange h27 D S w :=
  (descendCoordinate (S.baseChange.trans (nativeCoordinate D.E))).trans
    (localNativeCoordinate h27 D w).symm

/-- The constructed map agrees with original global descent and original
initial-field completion on EVERY coordinate, not only the chosen variable. -/
theorem coreCoordinateBaseChange_original (x : S.core.A) :
    localNativeCoordinate h27 D w
      (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w) x) =
      (nativeCoordinate D.E (S.baseChange (1 ⊗ₜ[WholeField D] x))).map
        (initialCompletionValue h27 D w) := by
  change localNativeCoordinate h27 D w
    ((localNativeCoordinate h27 D w).symm
      (descendCoordinate (S.baseChange.trans (nativeCoordinate D.E))
        (1 ⊗ₜ[WholeField D] x))) = _
  rw [AlgEquiv.apply_symm_apply]
  exact descendCoordinate_right (S.baseChange.trans (nativeCoordinate D.E)) x

end Iut.SourceFaithful.LocalSourceAssemblyNativeCoreBaseChange

#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeCoreBaseChange.nativeCoordinate
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeCoreBaseChange.descendCoordinate_right
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeCoreBaseChange.initialCompletionValue_constants
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeCoreBaseChange.localNativeCoordinate
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeCoreBaseChange.coreCoordinateBaseChange
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeCoreBaseChange.coreCoordinateBaseChange_original
