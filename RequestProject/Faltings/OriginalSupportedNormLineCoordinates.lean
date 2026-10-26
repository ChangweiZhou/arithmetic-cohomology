import RequestProject.Faltings.OriginalSupportedUnitDeterminantCoordinates

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! Actual numerator and unit denominator, in the retained quotient frames and
in the geometry's canonical frames. Only their explicit finite coordinate
change is evaluated here; no Haar or product-fibre norm identity is assumed. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open scoped Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The literal determinant ratio used by the horizontal norm-line coordinate. -/
def originalSupportedNormLineCanonicalLattice : (Submodule (𝓞 K) K)ˣ :=
  (originalSupportedCanonicalDetData C E N hN).lattice *
    (originalSupportedUnitDetData C E).lattice⁻¹

/-- The same numerator and denominator before changing the retained bQ frames. -/
def originalSupportedNormLineQuotientLattice : (Submodule (𝓞 K) K)ˣ :=
  (originalSupportedQDetData C E N hN).lattice *
    (originalSupportedUnitQDetData C E).lattice⁻¹

def originalSupportedNormLineBasisChangeScalar : K :=
  originalSupportedBasisChangeScalar C E N hN /
    originalSupportedUnitBasisChangeScalar C E

/-- The unit denominator contributes the inverse of its own actual scalar. -/
theorem originalSupportedNormLineCanonicalLattice_eq :
    (originalSupportedNormLineCanonicalLattice C E N hN : Submodule (𝓞 K) K) =
      Submodule.span (𝓞 K) {originalSupportedNormLineBasisChangeScalar C E N hN} *
        (originalSupportedNormLineQuotientLattice C E N hN : Submodule (𝓞 K) K) := by
  have hU := originalSupportedUnitBasisChangeScalar_ne_zero C E
  have hQ := originalSupportedBasisChangeScalar_ne_zero C E N hN
  have hspan : Submodule.span (𝓞 K) {originalSupportedNormLineBasisChangeScalar C E N hN} *
      Submodule.span (𝓞 K) {originalSupportedUnitBasisChangeScalar C E} =
        Submodule.span (𝓞 K) {originalSupportedBasisChangeScalar C E N hN} := by
    change Submodule.spanSingleton (𝓞 K)
        (originalSupportedBasisChangeScalar C E N hN / originalSupportedUnitBasisChangeScalar C E) *
      Submodule.spanSingleton (𝓞 K) (originalSupportedUnitBasisChangeScalar C E) =
        Submodule.spanSingleton (𝓞 K) (originalSupportedBasisChangeScalar C E N hN)
    rw [← map_mul, div_mul_cancel₀ _ hU]
  apply cancelDeterminantProduct
    (originalSupportedQDetData C E N hN).lattice
    (originalSupportedUnitQDetData C E).lattice
    (originalSupportedCanonicalDetData C E N hN).lattice
    (originalSupportedUnitDetData C E).lattice
    (originalSupportedNormLineBasisChangeScalar C E N hN) (div_ne_zero hQ hU)
  rw [originalSupportedCanonicalDetData_lattice, originalSupportedUnitDetData_lattice,
    ← hspan]
  ac_rfl

#print axioms originalSupportedNormLineCanonicalLattice_eq
end ArithCoh.Faltings.RiemannRochConstruction
