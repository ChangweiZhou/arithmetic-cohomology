import RequestProject.Faltings.OriginalSupportedQuotientDeterminantCoordinates
import RequestProject.Faltings.OriginalSupportedUnitH0

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! The unit denominator has its own retained quotient frame and its own
actual change-of-frame scalar. Its determinant lattice is not discarded. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open scoped TensorProduct Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

private theorem originalSupportedUnitLine :
    LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf) := by
  intro x
  refine ⟨⊤, by trivial, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorIsoPullback (⊤ : C.X.Opens).ι).app _ ≪≫
    pullbackUnitIso (⊤ : C.X.Opens).ι

/-- The exact bQ determinant image used when the original quotient is the unit. -/
def originalSupportedUnitQDetData :=
  originalSupportedQDetData C E (SheafOfModules.unit C.X.ringCatSheaf)
    (originalSupportedUnitLine C)

private def originalSupportedUnitGenericEquiv :=
  baseChangeEquiv (K := K) (originalSupportedUnitQuotientEquiv C E)

private theorem originalSupportedUnit_rank :
    (originalSupportedUnitQDetData C E).rank = (originalSupportedUnitDetData C E).rank := by
  have h := Fintype.card_congr
    (((originalSupportedUnitQDetData C E).basis.map
      (originalSupportedUnitGenericEquiv C E)).indexEquiv
        (originalSupportedUnitDetData C E).basis)
  simpa only [Fintype.card_fin] using h

/-- Its scalar is computed through the checked pullback-unit H0 map. -/
def originalSupportedUnitBasisChangeScalar : K :=
  determinantScalar
    ((originalSupportedUnitQDetData C E).basis.reindex
      (finCongr (originalSupportedUnit_rank C E)))
    (originalSupportedUnitDetData C E).basis
    (originalSupportedUnitGenericEquiv C E)

theorem originalSupportedUnitBasisChangeScalar_ne_zero :
    originalSupportedUnitBasisChangeScalar C E ≠ 0 :=
  determinantScalar_ne_zero _ _ _

/-- Literal unit determinant-image transport into the geometry's denominator. -/
theorem originalSupportedUnitDetData_lattice :
    ((originalSupportedUnitDetData C E).lattice : Submodule (𝓞 K) K) =
      Submodule.span (𝓞 K) {originalSupportedUnitBasisChangeScalar C E} *
        ((originalSupportedUnitQDetData C E).lattice : Submodule (𝓞 K) K) := by
  have h := detIdeal_map_normalized
    ((originalSupportedUnitQDetData C E).basis.reindex
      (finCongr (originalSupportedUnit_rank C E)))
    (originalSupportedUnitDetData C E).basis
    (baseChangeEquiv (K := K) (originalSupportedUnitQuotientEquiv C E))
    (canLattice (𝓞 K) K
      (HR (baseHom C.f) (restrictQuot E.ι (SheafOfModules.unit C.X.ringCatSheaf)) 0))
  rw [canLattice_map_baseChangeEquiv] at h
  simpa only [originalSupportedUnitBasisChangeScalar, originalSupportedUnitGenericEquiv,
    detIdeal_reindex, ← (originalSupportedUnitQDetData C E).lattice_eq,
    ← (originalSupportedUnitDetData C E).lattice_eq] using h

#print axioms originalSupportedUnitBasisChangeScalar_ne_zero
#print axioms originalSupportedUnitDetData_lattice
end ArithCoh.Faltings.RiemannRochConstruction
