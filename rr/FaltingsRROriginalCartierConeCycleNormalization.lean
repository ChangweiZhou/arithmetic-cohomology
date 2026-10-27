import FaltingsRROriginalCartierConeHomologyPairing
import FaltingsRROriginalCartierFiniteHR

/-! SOURCE ONLY / UNCOMPILED. The original explicit kernel/range cone
classes and the ordinary homology-pi classes are literally the same.
The retained isoSc' has identity middle component, so this comparison
introduces no scalar or shift sign and changes no homology receiver. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CochainComplex
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
local macro "coneClass%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierConeHomologyPairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coneClassData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The only coordinate calculation needed by the two original cones.
Naturality of homology-pi is followed by the existing module quotient
coordinate. The middle component of isoSc' is the identity. -/
private theorem cartierConeCoordinates_cycle {R : Type} [CommRing R]
    (A : CochainComplex (ModuleCat R) ℤ) (i k j : ℤ)
    (hi : (ComplexShape.up ℤ).prev k = i) (hj : (ComplexShape.up ℤ).next k = j)
    (x : A.X k) (hx : A.d k (k+1) x = 0) :
    ((ShortComplex.homologyMapIso (A.isoSc' i k j hi hj) ≪≫
      (A.sc' i k j).moduleCatHomologyIso).toLinearEquiv)
      (originalCartierTotalCycleClass A k x hx) =
    Submodule.Quotient.mk (⟨x, by
      have hj' : j = k+1 := by simpa using hj.symm
      simpa only [hj'] using hx⟩ : LinearMap.ker (A.d k j).hom) := by
  let S := A.sc' i k j
  let e := A.isoSc' i k j hi hj
  change S.moduleCatHomologyIso.hom
    (ShortComplex.homologyMap e.hom ((A.sc k).homologyπ
      ((A.sc k).moduleCatCyclesIso.inv ⟨x, _⟩))) = _
  rw [← ModuleCat.comp_apply, ShortComplex.homologyπ_naturality,
    ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    ShortComplex.π_moduleCatCyclesIso_hom, ModuleCat.comp_apply]
  apply congrArg S.moduleCatLeftHomologyData.π
  apply Subtype.ext
  change S.moduleCatLeftHomologyData.i
    (S.moduleCatCyclesIso.hom (ShortComplex.cyclesMap e.hom
      ((A.sc k).moduleCatCyclesIso.inv ⟨x, _⟩))) = x
  rw [← ModuleCat.comp_apply, ShortComplex.moduleCatCyclesIso_hom_i,
    ModuleCat.comp_apply, ← ModuleCat.comp_apply, ShortComplex.cyclesMap_i,
    ModuleCat.comp_apply]
  change (A.sc k).iCycles ((A.sc k).moduleCatCyclesIso.inv ⟨x, _⟩) = x
  rw [← ModuleCat.comp_apply, ShortComplex.moduleCatCyclesIso_inv_iCycles]
  rfl

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance : FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E
local notation "r" => (coneClassData% originalPointCommonRightPolyHom) C E σ
local notation "CP" => originalCartierTotalPrimalCone C E σ
local notation "CD" => originalCartierTotalDualCone C E σ
local notation "n" => (C.dimension : ℤ)

/-- Literal equality of the original primal cone class with the canonical
homology-pi class used by all actual HR receivers. -/
theorem originalCartierPrimalConeCycleClass_eq_totalCycleClass
    (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :
    originalCartierPrimalConeCycleClass C E σ x hx =
      originalCartierTotalCycleClass CP 0 x hx := by
  apply ((coneClass% cartierPrimalHomologyCoordinates) r).injective
  change ((coneClass% cartierPrimalHomologyCoordinates) r)
    (((coneClass% cartierPrimalHomologyCoordinates) r).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (cartierConeCoordinates_cycle CP (-1) 0 1 (by simp) (by simp) x hx).symm

/-- Literal equality for the original dual cone, keeping its actual
retained degree n-1 rather than inserting a formal shift. -/
theorem originalCartierDualConeCycleClass_eq_totalCycleClass
    (z : (CD).X (n-1)) (hz : (CD).d (n-1) n z = 0) :
    originalCartierDualConeCycleClass C E σ z hz =
      originalCartierTotalCycleClass CD (n-1) z
        (by simpa only [show n-1+1=n by omega] using hz) := by
  apply ((coneClass% cartierDualHomologyCoordinates) r).injective
  change ((coneClass% cartierDualHomologyCoordinates) r)
    (((coneClass% cartierDualHomologyCoordinates) r).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  exact (cartierConeCoordinates_cycle CD (n-2) (n-1) n
    (by simp; omega) (by simp) z
    (by simpa only [show n-1+1=n by omega] using hz)).symm

/-- The existing descended cone pairing evaluated on the SAME standard
classes consumed by the original primal and dual quotient HR receivers. -/
theorem originalCartierConeHomologyPairing_totalCycle
    (z : (CD).X (n-1)) (hz : (CD).d (n-1) n z = 0)
    (x : (CP).X 0) (hx : (CP).d 0 1 x = 0) :
    originalCartierConeHomologyPairing C E σ
      (originalCartierTotalCycleClass CD (n-1) z
        (by simpa only [show n-1+1=n by omega] using hz))
      (originalCartierTotalCycleClass CP 0 x hx) =
    originalCartierTotalConePairing C E σ z x := by
  rw [← originalCartierDualConeCycleClass_eq_totalCycleClass,
    ← originalCartierPrimalConeCycleClass_eq_totalCycleClass]
  exact originalCartierConeHomologyPairing_cycle C E σ z hz x hx

end ArithCoh.Faltings.RiemannRochConstruction
