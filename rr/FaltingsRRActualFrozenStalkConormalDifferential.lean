import FaltingsRRActualOriginalEquationConormal
import FaltingsRRActualFrozenPointDifferential
import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! SOURCE ONLY / UNCOMPILED. The canonical differential of the ACTUAL
closed-embedding stalk kernel. The quotient equivalence is induced by the
same surjective stalk map, and the original atlas basis is not replaced. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus
open scoped Classical TensorProduct

local macro "atlasStalkLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "atlasStalkOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
  (p : (atlasStalkLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal = ⊥)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (atlasStalkLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (atlasStalkLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((atlasStalkLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (atlasStalkOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "πσ" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj

variable (k : C.regularImmersion.ι)
  (hk : (complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding) ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) (((atlasStalkOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
local notation "ac" => (⟨k,hk⟩ : {a : C.regularImmersion.ι // πσ yj ∈ C.regularImmersion.U a})

local notation "U" => C.regularImmersion.U ac.1
local notation "hU" => C.regularImmersion.affine ac.1
local notation "rs" => C.regularImmersion.equations ac.1


local notation "φ" => actualRRFrozenOriginalAtlasStalkMapAt C hregular hdim w p hp j k hk
local notation "f₀" => actualRRFrozenOriginalAtlasEquationsAt C hregular hdim w p hp j k hk
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "I₀" => C.regularImmersion.ideal k
local notation "J" => RingHom.ker ((iσ).stalkMap xj).hom


local notation "A₀" => (Xσ).presheaf.stalk xj
local notation "β" => ((iσ).stalkMap xj).hom
local instance : IsClosedImmersion iσ :=
  complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding
local instance : Algebra ℂ B :=
  actualRRFrozenAmbientComplexAlgebra C hregular hdim w p hp j
local instance : Algebra B A₀ := (β).toAlgebra
local instance : Algebra ℂ A₀ := ((β).comp (algebraMap ℂ B)).toAlgebra
local instance : IsScalarTower ℂ B A₀ := IsScalarTower.of_algebraMap_eq' rfl

/-- The genuine first-isomorphism-theorem comparison, with no alternate
quotient or choice of scalar normalization. -/
def actualRRFrozenStalkQuotientEquiv : (B ⧸ J) ≃+* A₀ :=
  (β).quotientKerEquivOfSurjective ((iσ).stalkMap_surjective xj)

theorem actualRRFrozenStalkQuotientEquiv_mk (z : B) :
    actualRRFrozenStalkQuotientEquiv C hregular hdim w p hp j
      (Ideal.Quotient.mk J z) = β z :=
  RingHom.quotientKerEquivOfSurjective_apply_mk ((iσ).stalkMap_surjective xj) z

/-- The canonical stalk presentation underlying that quotient equivalence. -/
def actualRRFrozenEmbeddingStalkExtension : Algebra.Extension ℂ A₀ :=
  Algebra.Extension.ofSurjective (IsScalarTower.toAlgHom ℂ B A₀)
    ((iσ).stalkMap_surjective xj)

/-- The quotient conormal differential, expressed on the literal kernel
cotangent carrier. This is the canonical kernel-to-tensor construction,
not a linear map defined by a choice of equation basis. -/
def actualRRFrozenStalkConormalDifferential :
    (J).Cotangent →ₗ[B] A₀ ⊗[B] KaehlerDifferential ℂ B :=
  KaehlerDifferential.kerCotangentToTensor ℂ B A₀

/-- Explicit identification with the original cotangent-complex construction.
The domain synonym is the only carrier change. -/
theorem actualRRFrozenStalkConormalDifferential_eq_cotangentComplex
    (z : (J).Cotangent) :
    actualRRFrozenStalkConormalDifferential C hregular hdim w p hp j z =
      (actualRRFrozenEmbeddingStalkExtension C hregular hdim w p hp j).cotangentComplex
        (Algebra.Extension.Cotangent.of z) := by
  obtain ⟨z,rfl⟩ := (J).toCotangent_surjective z
  rw [actualRRFrozenStalkConormalDifferential,
    KaehlerDifferential.kerCotangentToTensor_toCotangent]
  exact (Algebra.Extension.cotangentComplex_mk
    (actualRRFrozenEmbeddingStalkExtension C hregular hdim w p hp j) z).symm

/-- Literal ideal-class readback of the canonical differential. -/
theorem actualRRFrozenStalkConormalDifferential_toCotangent (z : J) :
    actualRRFrozenStalkConormalDifferential C hregular hdim w p hp j
      ((J).toCotangent z) = (1 : A₀) ⊗ₜ[B] KaehlerDifferential.D ℂ B z.1 :=
  KaehlerDifferential.kerCotangentToTensor_toCotangent ℂ B A₀ z

/-- The ORIGINAL atlas basis goes to the differential of the ORIGINAL
stalk equation, using the independently constructed raw ideal map. -/
theorem actualRRFrozenOriginalConormalMap_differential_basis
    (v : Fin C.codimension) :
    letI : Algebra Γ(P₀,U) B := (φ).toAlgebra
    actualRRFrozenStalkConormalDifferential C hregular hdim w p hp j
      (actualRRFrozenOriginalConormalMap C hregular hdim w p hp j k hk
        (C.regularImmersion.conormalBasis k v)) =
      (1 : A₀) ⊗ₜ[B] KaehlerDifferential.D ℂ B (f v) := by
  letI : Algebra Γ(P₀,U) B := (φ).toAlgebra
  rw [actualRRFrozenOriginalConormalMap_basis,
    actualRRFrozenStalkConormalDifferential_toCotangent]

end ArithCoh.Faltings.RiemannRochConstruction
