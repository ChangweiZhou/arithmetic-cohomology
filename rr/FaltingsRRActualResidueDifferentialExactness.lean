import FaltingsRRActualResidueGenericCoordinates
import RequestProject.Reuse.AnthropicKaehlerModule
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Unramified.Field

/-! Actual arithmetic-surface input to nonvanishing of the local residue
Jacobian. The original finite horizontal divisor's generic field is the
fraction field of each original nonempty affine divisor open. This is an
application of the existing scheme function-field theorem, not a new arbitrary-
base localization framework. Immediate consumer: actual local residue determinant,
then the minimal finite norm in actualRRHorizontalConstant_canonical_restriction. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open scoped nonZeroDivisors
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance actualResidueDifferentialInstance1 : Algebra (𝓞 K) Γ(E.D,⊤) := coordinateAlgebra C.toProjectiveFlatRelativeCurve E
local instance actualResidueDifferentialInstance2 : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

local instance actualResidueDifferentialInstance3 : Algebra Γ(E.D,⊤) (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  Algebra.TensorProduct.rightAlgebra
local instance actualResidueDifferentialInstance4 : Nonempty (⊤ : E.D.Opens) := ⟨⟨genericPoint E.D,trivial⟩⟩

/-- The original ambient arithmetic scalar diagram equals the restricted
original divisor scalar diagram, using the actual surface's overBase equation. -/
theorem actualHorizontalAmbientScalarMap_restriction
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).Opens) :
    (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).constToPresheaf.app
        (Opposite.op V) ≫ (E.ι ≫ C.embedding).app V =
    (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫ (E.ι ≫ C.f).appTop ≫
      E.D.presheaf.map (homOfLE
        (le_top : (E.ι ≫ C.embedding) ⁻¹ᵁ V ≤ ⊤)).op := by
  let π := ArithCoh.Projective.structureMap (𝓞 K) C.dimension
  let i := E.ι ≫ C.embedding
  let q := E.ι ≫ C.f
  have hi : i ≫ π = q := by dsimp [i,π,q]; rw [Category.assoc,C.overBase]
  change (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫
      π.appLE ⊤ V le_top ≫ i.app V = _
  rw [i.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, hi]
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]

/-- The original actual germ map makes the SAME horizontal generic field the
fraction field of each nonempty original affine divisor open. -/
theorem actualHorizontalOpenToGeneric_isFractionRing
    (V : E.D.Opens) (hV : IsAffineOpen V) [Nonempty V] :
    letI := (actualHorizontalOpenToGeneric C E V).toAlgebra
    IsFractionRing Γ(E.D,V) (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) := by
  letI := (actualHorizontalOpenToGeneric C E V).toAlgebra
  letI := functionField_isFractionRing_of_isAffineOpen E.D V hV
  let e : E.D.functionField ≃ₐ[Γ(E.D,V)]
      primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E :=
    { __ := (actualHorizontalGenericFunctionFieldEquiv C E).symm.toRingEquiv
      commutes' := fun _ => rfl }
  exact IsLocalization.isLocalization_of_algEquiv _ e

/-- The original horizontal generic field has zero arithmetic differentials:
separability is derived from the actual finite field over the number field. -/
theorem actualHorizontalGenericDifferentials_subsingleton :
    Subsingleton (KaehlerDifferential (𝓞 K)
      (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E)) := by
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  letI : FiniteDimensional K L := primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
  letI : Algebra.IsSeparable K L := inferInstance
  letI : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  letI : Algebra.FormallyUnramified (𝓞 K) K :=
    Algebra.FormallyUnramified.of_isLocalization ((𝓞 K)⁰)
  letI : Algebra.FormallyUnramified (𝓞 K) L := Algebra.FormallyUnramified.comp (𝓞 K) K L
  infer_instance

end ArithCoh.Faltings.RiemannRochConstruction
