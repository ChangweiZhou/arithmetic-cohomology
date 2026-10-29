import FaltingsRRActualHorizontalLocalTraceOrder
import RequestProject.RelativeCanonical.LCIAtlasCore
import FaltingsRRResidueDualityUniformizer
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Localization.Ideal

/-! Immediate input to localized Tate primitivity for the actual horizontal
residue/trace-dual norm comparison. A genuine principal-open localization of
an original finite horizontal order need not be finite over the arithmetic
DVR. Its uniformizer fibre is nevertheless Artinian, by localization of the
original finite fibre. No finite-over-DVR assertion for that open is made. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (P : Ideal (𝓞 K)) [P.IsPrime]
local instance actualResidueLocalFibreCoordinateAlgebra : Algebra (𝓞 K) Γ(E.D,⊤) :=
  coordinateAlgebra C.toProjectiveFlatRelativeCurve E
local instance actualResidueLocalFibreCoordinateFinite : Module.Finite (𝓞 K) Γ(E.D,⊤) :=
  coordinateFinite C.toProjectiveFlatRelativeCurve E

local instance actualResiduePrincipalOrderCommRing
    (s : Localization.AtPrime P ⊗[𝓞 K] Γ(E.D,⊤)) :
    CommRing (Localization.Away s) := inferInstance

/-- Private implementation of the actual principal-order fibre step below:
quotient/localization compatibility and the existing Artinian-localization theorem. -/
private theorem principalQuotient_isArtinian {R : Type} [CommRing R]
    (s : R) (I : Ideal R) [IsArtinianRing (R ⧸ I)] :
    IsArtinianRing (Localization.Away s ⧸ I.map (algebraMap R (Localization.Away s))) := by
  let T := Localization.Away s
  let J : Ideal T := I.map (algebraMap R T)
  let q : R ⧸ I →+* T ⧸ J :=
    Ideal.quotientMap J (algebraMap R T) Ideal.le_comap_map
  have hq : q.comp (Ideal.Quotient.mk I) =
      (Ideal.Quotient.mk J).comp (algebraMap R T) :=
    Ideal.quotientMap_comp_mk Ideal.le_comap_map
  letI : Algebra (R ⧸ I) (T ⧸ J) := q.toAlgebra
  letI : IsLocalization.Away (Ideal.Quotient.mk I s) (T ⧸ J) := by
    simp only [IsLocalization.Away, ← Submonoid.map_powers]
    refine IsLocalization.of_surjective _ _ _ Ideal.Quotient.mk_surjective _
      Ideal.Quotient.mk_surjective ?_ ?_
    · exact hq.symm
    · rw [Ideal.mk_ker, Ideal.mk_ker]
  exact IsArtinianRing.localization_artinian (.powers (Ideal.Quotient.mk I s)) _

/-- The actual principal-open arithmetic order still has Artinian special
fibre, without a false finiteness claim for the principal-open order itself. -/
theorem actualHorizontalPrincipalOrder_uniformizerFibre_isArtinian
    (hP : P ≠ ⊥)
    (s : Localization.AtPrime P ⊗[𝓞 K] Γ(E.D,⊤))
    (π : Localization.AtPrime P) (hπ : Irreducible π) :
    IsArtinianRing ((Localization.Away s) ⧸
      (Ideal.span {algebraMap (Localization.AtPrime P) (Localization.Away s) π} : Ideal (Localization.Away s))) := by
  let A := Localization.AtPrime P
  let B := A ⊗[𝓞 K] Γ(E.D,⊤)
  let I : Ideal B := Ideal.span {algebraMap A B π}
  letI : IsDiscreteValuationRing A := actualHorizontalLocalBase_isDVR P hP
  letI : IsArtinianRing (B ⧸ I) :=
    ArithCoh.Faltings.ResidueDuality.uniformizerQuotient_isArtinian π hπ
  have hJ : Ideal.span {algebraMap A (Localization.Away s) π} =
      I.map (algebraMap B (Localization.Away s)) := by
    dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply A B (Localization.Away s)]
  rw [hJ]
  exact principalQuotient_isArtinian s I

end ArithCoh.Faltings.RiemannRochConstruction
