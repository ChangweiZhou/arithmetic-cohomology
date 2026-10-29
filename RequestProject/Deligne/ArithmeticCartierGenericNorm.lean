import RequestProject.Deligne.ArithmeticCartierGenericKSections
import RequestProject.Mumford.FiniteNormMultiplicationCore

/-! Deligne6.1/7.4: norm square on the ORIGINAL arithmetic Cartier divisor's
actual generic coefficient sections. Height-one/native descent is subsequent. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.PairingMaps
open ArithCoh.Mumford.OriginalS6Divisor ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct
namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
private local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := originalCartierAlgebra C E
attribute [local instance] RestrictScalars.moduleOrig
abbrev arithmeticCartierGenericAlgebra := K ⊗[𝓞 K] Γ(E.D, ⊤)
private local instance genericAlgebraRing : CommRing (arithmeticCartierGenericAlgebra C E) :=
  Algebra.TensorProduct.instCommRing
private local instance genericAlgebraSemiring : Semiring (arithmeticCartierGenericAlgebra C E) :=
  (genericAlgebraRing C E).toSemiring
private local instance genericAlgebraCommSemiring : CommSemiring (arithmeticCartierGenericAlgebra C E) :=
  (genericAlgebraRing C E).toCommSemiring
private local instance genericAlgebraRight : Algebra Γ(E.D, ⊤) (arithmeticCartierGenericAlgebra C E) :=
  Algebra.TensorProduct.rightAlgebra
private local instance genericAlgebraLeft : Algebra K (arithmeticCartierGenericAlgebra C E) :=
  Algebra.TensorProduct.leftAlgebra
private local instance genericAlgebraSelf : Module (arithmeticCartierGenericAlgebra C E)
    (arithmeticCartierGenericAlgebra C E) := Semiring.toModule
private local instance genericAlgebraSelfTower : IsScalarTower K
    (arithmeticCartierGenericAlgebra C E) (arithmeticCartierGenericAlgebra C E) where
  smul_assoc r a b := Algebra.smul_mul_assoc r a b
abbrev arithmeticCartierGenericSections (N : C.X.Modules) :=
  arithmeticCartierGenericAlgebra C E ⊗[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤)
private local instance genericSectionsModule (N : C.X.Modules) :
    Module (arithmeticCartierGenericAlgebra C E) (arithmeticCartierGenericSections C E N) :=
  TensorProduct.leftModule
private local instance genericSectionsBaseModule (N : C.X.Modules) :
    Module K (arithmeticCartierGenericSections C E N) := TensorProduct.leftModule
private local instance genericSectionsTower (N : C.X.Modules) : IsScalarTower K
    (arithmeticCartierGenericAlgebra C E) (arithmeticCartierGenericSections C E N) :=
  TensorProduct.isScalarTower_left

/-- Original coefficient lines stay invertible on the genuine generic algebra. -/
theorem arithmeticCartierGenericSections_invertible (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Invertible (arithmeticCartierGenericAlgebra C E) (arithmeticCartierGenericSections C E N) := by
  haveI := arithmeticCartierSections_invertible C E N hN
  infer_instance

/-- Finite-flat original geometry produces the generic algebra basis. -/
def arithmeticCartierGenericBasis : Module.Basis
    (Fin (Module.finrank K (arithmeticCartierGenericAlgebra C E))) K
      (arithmeticCartierGenericAlgebra C E) := by
  haveI := originalCartierAlgebra_finite C E
  exact Module.finBasis _ _

/-- SAME original geometric tensor multiplication on genuine generic sections. -/
def arithmeticCartierGenericTensor (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :
    arithmeticCartierGenericSections C E L ⊗[arithmeticCartierGenericAlgebra C E]
      arithmeticCartierGenericSections C E M ≃ₗ[arithmeticCartierGenericAlgebra C E]
      arithmeticCartierGenericSections C E (sheafTensor L M) :=
  extendedInsertion (arithmeticCartierGenericAlgebra C E)
    (arithmeticCartierTensorSections C.toProjectiveFlatRelativeCurve E L M hL hM)

/-- Canonical norm square on the original generic Cartier sections. Every
module, basis and multiplication arrow comes from actual original geometry. -/
def arithmeticCartierGenericNormSquareInBasis (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (b : Module.Basis (Fin (Module.finrank K (arithmeticCartierGenericAlgebra C E)))
      K (arithmeticCartierGenericAlgebra C E)) := by
  haveI := originalCartierAlgebra_finite C E
  haveI := arithmeticCartierGenericSections_invertible C E L hL
  haveI := arithmeticCartierGenericSections_invertible C E M hM
  exact localNormSquareAlongMultiplication b
    (arithmeticCartierGenericTensor C E L M hL hM)

/-- The generic original norm square with its geometric basis produced. -/
def arithmeticCartierGenericNormSquare (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M) :=
  arithmeticCartierGenericNormSquareInBasis C E L M hL hM (arithmeticCartierGenericBasis C E)

/-- WHOLE map independence of the original generic algebra's auxiliary basis. -/
theorem arithmeticCartierGenericNormSquare_eq_basis (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (b : Module.Basis (Fin (Module.finrank K (arithmeticCartierGenericAlgebra C E)))
      K (arithmeticCartierGenericAlgebra C E)) :
    arithmeticCartierGenericNormSquare C E L M hL hM =
      arithmeticCartierGenericNormSquareInBasis C E L M hL hM b := by
  haveI := originalCartierAlgebra_finite C E
  haveI := arithmeticCartierGenericSections_invertible C E L hL
  haveI := arithmeticCartierGenericSections_invertible C E M hM
  exact localNormSquareAlongMultiplication_basis_independent b (arithmeticCartierGenericBasis C E)
    (arithmeticCartierGenericTensor C E L M hL hM)

/-- Exact generator coefficient1 for EVERY genuine coefficient frame. -/
theorem arithmeticCartierGenericNormSquare_generator (L M : C.X.Modules)
    (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (e : arithmeticCartierGenericSections C E L ≃ₗ[arithmeticCartierGenericAlgebra C E]
      arithmeticCartierGenericAlgebra C E)
    (f : arithmeticCartierGenericSections C E M ≃ₗ[arithmeticCartierGenericAlgebra C E]
      arithmeticCartierGenericAlgebra C E) :
    arithmeticCartierGenericNormSquare C E L M hL hM
      (detVector ((frameBasis (arithmeticCartierGenericBasis C E) (tensorFrame e f)).map
        ((arithmeticCartierGenericTensor C E L M hL hM).restrictScalars K)) ⊗ₜ[K]
        detVector (arithmeticCartierGenericBasis C E)) =
      detVector (frameBasis (arithmeticCartierGenericBasis C E) e) ⊗ₜ[K]
        detVector (frameBasis (arithmeticCartierGenericBasis C E) f) := by
  haveI := originalCartierAlgebra_finite C E
  haveI := arithmeticCartierGenericSections_invertible C E L hL
  haveI := arithmeticCartierGenericSections_invertible C E M hM
  exact localNormSquareAlongMultiplication_generator (arithmeticCartierGenericBasis C E)
    (arithmeticCartierGenericTensor C E L M hL hM) e f

end ArithCoh.Deligne
