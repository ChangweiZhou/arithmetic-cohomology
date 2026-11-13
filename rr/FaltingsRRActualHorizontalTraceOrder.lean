import FaltingsPrimeHorizontalField
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The actual prime-horizontal coordinate order in its genuine generic field

The order is the literal image of Γ(E,O_E) in K ⊗ Γ(E,O_E), with the original
arithmetic structure map. Its finiteness, injectivity and generic span are
produced from the original finite-flat integral divisor, rather than supplied
as residue-duality hypotheses. No CI presentation or residue-lattice equality
is asserted here.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct nonZeroDivisors

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D]

local instance actualTraceCoordinateAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  coordinateAlgebra C E
local instance actualTraceCoordinateFinite : Module.Finite (𝓞 K) Γ(E.D, ⊤) :=
  coordinateFinite C E
local instance actualTraceGenericField : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E

/-- The genuine integral coordinate ring embeds in its actual generic field,
using the non-zero-divisor denominators derived from the original flat map. -/
theorem actualHorizontalCoordinateToGeneric_injective :
    Function.Injective
      (Algebra.TensorProduct.includeRight : Γ(E.D, ⊤) →ₐ[𝓞 K]
        primeHorizontalGenericField C E) := by
  letI : Algebra Γ(E.D, ⊤) (primeHorizontalGenericField C E) :=
    Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization (Algebra.algebraMapSubmonoid Γ(E.D, ⊤) (𝓞 K)⁰)
      (primeHorizontalGenericField C E) := inferInstance
  exact IsLocalization.injective _ (primeHorizontalCoordinate_denominators C E)

/-- The order used by trace duality is the literal image of the original
horizontal divisor's coordinate ring in its original generic field. -/
def actualHorizontalTraceOrder : Subalgebra (𝓞 K) (primeHorizontalGenericField C E) :=
  (Algebra.TensorProduct.includeRight : Γ(E.D, ⊤) →ₐ[𝓞 K]
    primeHorizontalGenericField C E).range

/-- The image order retains the whole original coordinate ring. -/
noncomputable def actualHorizontalTraceOrderEquiv :
    Γ(E.D, ⊤) ≃ₐ[𝓞 K] actualHorizontalTraceOrder C E :=
  AlgEquiv.ofBijective
    (Algebra.TensorProduct.includeRight : Γ(E.D, ⊤) →ₐ[𝓞 K]
      primeHorizontalGenericField C E).rangeRestrict
    ⟨fun _ _ h => actualHorizontalCoordinateToGeneric_injective C E
      (congrArg Subtype.val h), AlgHom.rangeRestrict_surjective _⟩

/-- Finiteness is inherited from the actual finite arithmetic divisor. -/
theorem actualHorizontalTraceOrder_finite :
    Module.Finite (𝓞 K) (actualHorizontalTraceOrder C E) :=
  Module.Finite.of_surjective
    (Algebra.TensorProduct.includeRight : Γ(E.D, ⊤) →ₐ[𝓞 K]
      primeHorizontalGenericField C E).rangeRestrict.toLinearMap
    (AlgHom.rangeRestrict_surjective _)

/-- The original order spans its genuine generic field over K. -/
theorem actualHorizontalTraceOrder_span :
    Submodule.span K (actualHorizontalTraceOrder C E : Set (primeHorizontalGenericField C E)) =
      ⊤ := by
  rw [eq_top_iff]
  intro z hz
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul k b =>
    have hb : (1 : K) ⊗ₜ[𝓞 K] b ∈
        Submodule.span K (actualHorizontalTraceOrder C E : Set (primeHorizontalGenericField C E)) :=
      Submodule.subset_span ⟨b, rfl⟩
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      Submodule.smul_mem _ k hb
  | add x y hx hy => exact Submodule.add_mem _ hx hy

end ArithCoh.Faltings.RiemannRochConstruction
