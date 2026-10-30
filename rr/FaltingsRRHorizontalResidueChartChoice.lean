import FaltingsRRActualResidueJacobianAtlas
import FaltingsRRHorizontalSupportedTraceAdapter

/-! N1 of FRR_ARCH_HALF_PLAN (Phase A1): ONE fixed residue chart per horizontal
divisor E, chosen by `Classical.choice` from the produced nonzero-Jacobian
principal chart at the generic point of E (`actualHorizontalResidue_exists_nonzeroJacobianChart`).
The trace scalar c′ (`originalSupportedResidueTraceScalar`) and the Archimedean
frame norm QW are evaluated at this chart only. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- A residue chart of E: the data (k, V, hV, hj, ha) of
`originalSupportedResidueTraceScalar`, with a point z of E in V. -/
structure FRRResidueChart where
  k : actualResidueFrameIndex C
  V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens
  hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k
  hj : V.1 ≤ C.regularImmersion.U k.1
  ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1
  z : E.D
  hz : (E.ι ≫ C.embedding) z ∈ V.1

variable {C E} in
instance FRRResidueChart.instNonempty (ch : FRRResidueChart C E) :
    Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ ch.V.1) :=
  ⟨⟨ch.z, ch.hz⟩⟩

variable [IsIntegral E.D]

/-- Residue charts exist (at the generic point of the integral divisor). -/
theorem frrResidueChart_nonempty : Nonempty (FRRResidueChart C E) := by
  obtain ⟨k, f, hz, hV, hj, ha, -⟩ :=
    actualHorizontalResidue_exists_nonzeroJacobianChart C E (genericPoint E.D)
  exact ⟨⟨k, _, hV, hj, ha, genericPoint E.D, hz⟩⟩

/-- THE fixed residue chart of E. -/
def frrResidueChart : FRRResidueChart C E :=
  Classical.choice (frrResidueChart_nonempty C E)

/-- c′ at the fixed chart. -/
def frrTraceScalar : K :=
  originalSupportedResidueTraceScalar C E (frrResidueChart C E).k (frrResidueChart C E).V
    (frrResidueChart C E).hV (frrResidueChart C E).hj (frrResidueChart C E).ha

theorem frrTraceScalar_eq :
    frrTraceScalar C E =
      originalSupportedResidueTraceScalar C E (frrResidueChart C E).k (frrResidueChart C E).V
        (frrResidueChart C E).hV (frrResidueChart C E).hj (frrResidueChart C E).ha := rfl

theorem frrTraceScalar_ne_zero : frrTraceScalar C E ≠ 0 :=
  originalSupportedResidueTraceScalar_ne_zero C E _ _ _ _ _

end ArithCoh.Faltings.RiemannRochConstruction
