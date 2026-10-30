import FaltingsRRActualResidueFrame
import FaltingsRRActualHorizontalTraceOrder
import Mathlib.AlgebraicGeometry.FunctionField

/-! Actual rational coefficients of the genuine omegaAdj(E)|E frame. This is
an immediate input of the residue/Jacobian map for the finite norm consumer,
not a trace-dual or residue-lattice hypothesis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical
open scoped TensorProduct nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance : Nonempty (⊤ : E.D.Opens) := ⟨⟨genericPoint E.D, trivial⟩⟩
local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := coordinateAlgebra C.toProjectiveFlatRelativeCurve E
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance : Algebra Γ(E.D, ⊤)
    (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  Algebra.TensorProduct.rightAlgebra

/-- The original K-tensor generic field is also the fraction field of the
SAME original divisor coordinate ring. -/
theorem actualHorizontalGenericField_isFractionRing :
    IsFractionRing Γ(E.D, ⊤) (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) := by
  let B := Γ(E.D, ⊤)
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let M := Algebra.algebraMapSubmonoid B (𝓞 K)⁰
  letI : IsLocalization M L := inferInstance
  letI : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).mpr
    (actualHorizontalCoordinateToGeneric_injective C.toProjectiveFlatRelativeCurve E)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨⟨a,s⟩,h⟩ := IsLocalization.surj M z
  refine ⟨a,s,?_⟩
  exact (eq_div_iff (IsLocalization.map_units L s).ne_zero).mpr h

/-- The generic field used by trace duality is canonically the function field
of the ORIGINAL divisor scheme. The equivalence respects original global scalars. -/
def actualHorizontalGenericFunctionFieldEquiv :
    primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E ≃ₐ[Γ(E.D, ⊤)] E.D.functionField := by
  letI := actualHorizontalGenericField_isFractionRing C E
  letI := functionField_isFractionRing_of_isAffineOpen E.D ⊤ (isAffineOpen_top E.D)
  exact IsLocalization.algEquiv Γ(E.D, ⊤)⁰ _ _

/-- Actual scalar sections on each nonempty divisor open are sent to the
original generic field by the genuine germ map and the canonical field equivalence. -/
def actualHorizontalOpenToGeneric (V : E.D.Opens) [Nonempty V] :
    Γ(E.D,V) →+* primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E :=
  (actualHorizontalGenericFunctionFieldEquiv C E).symm.toRingHom.comp
    (E.D.germToFunctionField V).hom

theorem actualHorizontalOpenToGeneric_injective (V : E.D.Opens) [Nonempty V] :
    Function.Injective (actualHorizontalOpenToGeneric C E V) :=
  (actualHorizontalGenericFunctionFieldEquiv C E).symm.injective.comp
    (Scheme.germToFunctionField_injective E.D V)

/-- Rational scalars are unchanged by genuine restriction to a nonempty
smaller divisor open; this is the original generic germ's naturality. -/
theorem actualHorizontalOpenToGeneric_restrict (V V' : E.D.Opens)
    [Nonempty V] [Nonempty V'] (h : V' ≤ V) (s : Γ(E.D,V)) :
    actualHorizontalOpenToGeneric C E V'
      (E.D.presheaf.map (homOfLE h).op s) = actualHorizontalOpenToGeneric C E V s := by
  apply congrArg (actualHorizontalGenericFunctionFieldEquiv C E).symm
  exact E.D.presheaf.germ_res_apply (homOfLE h) (genericPoint E.D) _ s

/-- Original frame coordinates on every subopen of the actual divisor frame. -/
def actualHorizontalResidueRestrictionCoordinates (k : actualResidueFrameIndex C) :
    ModuleTrivialOn (actualHorizontalResidueRestriction C E)
      (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :=
  lineCoordinatesOfRestrictionIso (actualHorizontalResidueRestrictionFrame C E k)

/-- The actual frame's rational coefficient on a nonempty smaller divisor open. -/
def actualHorizontalResidueGenericCoefficientOn (k : actualResidueFrameIndex C)
    (V : E.D.Opens) [Nonempty V] (hV : V ≤ E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)
    (s : Γ(actualHorizontalResidueRestriction C E,V)) :
    primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E :=
  actualHorizontalOpenToGeneric C E V
    ((actualHorizontalResidueRestrictionCoordinates C E k).e V hV s)

/-- The rational frame coefficient descends by actual restriction maps,
preparing local residue/Jacobian lattice descent. -/
theorem actualHorizontalResidueGenericCoefficientOn_restrict (k : actualResidueFrameIndex C)
    (V V' : E.D.Opens) [Nonempty V] [Nonempty V']
    (hV : V ≤ E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) (h : V' ≤ V)
    (s : Γ(actualHorizontalResidueRestriction C E,V)) :
    actualHorizontalResidueGenericCoefficientOn C E k V' (h.trans hV)
      ((actualHorizontalResidueRestriction C E).presheaf.map (homOfLE h).op s) =
      actualHorizontalResidueGenericCoefficientOn C E k V hV s := by
  unfold actualHorizontalResidueGenericCoefficientOn
  rw [(actualHorizontalResidueRestrictionCoordinates C E k).res V V' hV h]
  exact actualHorizontalOpenToGeneric_restrict C E V V' h _

/-- On the SAME original global coordinate ring the geometric rational map
is exactly the tensor inclusion used by the checked trace-order lattice. -/
theorem actualHorizontalOpenToGeneric_top (b : Γ(E.D,⊤)) :
    actualHorizontalOpenToGeneric C E ⊤ b =
      (Algebra.TensorProduct.includeRight : Γ(E.D,⊤) →ₐ[𝓞 K]
        primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) b :=
  (actualHorizontalGenericFunctionFieldEquiv C E).symm.commutes b

/-- The original trace-order scalar remains the SAME scalar on every
nonempty geometric divisor open. -/
theorem actualHorizontalOpenToGeneric_global_restriction
    (V : E.D.Opens) [Nonempty V] (b : Γ(E.D,⊤)) :
    actualHorizontalOpenToGeneric C E V
      (E.D.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op b) =
      (Algebra.TensorProduct.includeRight : Γ(E.D,⊤) →ₐ[𝓞 K]
        primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) b :=
  (actualHorizontalOpenToGeneric_restrict C E ⊤ V le_top b).trans
    (actualHorizontalOpenToGeneric_top C E b)

/-- The actual restricted frame coordinate, named to retain its original
carrier and coefficient ring during subsequent residue calculations. -/
def actualHorizontalResidueRestrictionCoordinate (k : actualResidueFrameIndex C) :
    Γ(actualHorizontalResidueRestriction C E, E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) ≃ₗ[
      Γ(E.D, E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)]
      Γ(E.D, E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :=
  (actualHorizontalResidueRestrictionCoordinates C E k).e _ le_rfl

/-- Rational coefficient of a genuine restricted residue-line section, in the
produced original frame. The Jacobian division is the next geometric input. -/
def actualHorizontalResidueGenericCoefficient (k : actualResidueFrameIndex C)
    [Nonempty (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)] :
    Γ(actualHorizontalResidueRestriction C E, E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) →
      primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E :=
  actualHorizontalOpenToGeneric C E _ ∘ actualHorizontalResidueRestrictionCoordinate C E k

/-- The rational coefficient is faithful on the actual frame domain. -/
theorem actualHorizontalResidueGenericCoefficient_injective (k : actualResidueFrameIndex C)
    [Nonempty (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)] :
    Function.Injective (actualHorizontalResidueGenericCoefficient C E k) := by
  unfold actualHorizontalResidueGenericCoefficient
  apply Function.Injective.comp
  · exact actualHorizontalOpenToGeneric_injective C E _
  · exact LinearEquiv.injective _

end ArithCoh.Faltings.RiemannRochConstruction
