import FaltingsRRActualGlobalFibrePointRestriction
import FaltingsRRActualGlobalJacobianPointMatrix
import FaltingsRRActualGlobalPointCotangent

/-! Jacobian-annihilating ambient point derivations descend through the
ORIGINAL equation ideal, then extend along the ACTUAL complex-fibre pushout
and principal localization. Their values on every original ambient section
are retained. No adjunction nondegeneracy or isomorphism is an input. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Archimedean.AffineSchemePoint
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V)

/-! These are literal original section-ring abbreviations, not new carriers. -/
abbrev AmbientSectionRing := Γ(space (𝓞 K) C.dimension, V)
abbrev CurveSectionRing := Γ(C.X, curveOpen C V)
abbrev FibreSectionRing := Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, fibreOpen C σ V)
variable (g : FibreSectionRing C σ V)
abbrev PrincipalSectionRing := Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,
  (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g)
variable (q : AffineSchemePoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
  ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g))
local instance ambientExtensionBase : Algebra (𝓞 K) (AmbientSectionRing C V) := ambientAlgebra C V
local instance ambientExtensionClosed : IsClosedImmersion C.embedding := C.closed

/-- The original ambient section ring acts on the genuine point residue
field via the actual curve quotient and complex-fibre point. -/
def ambientPointEvaluation : AmbientSectionRing C V →+* ℂ :=
  letI := curvePointAlgebra C.toProjectiveFlatRelativeCurve σ (curveOpen C V)
    (hV.preimage C.embedding) g q
  (algebraMap (CurveSectionRing C V) ℂ).comp (C.embedding.app V).hom

/-- Construct the point derivation on the genuine complex fibre from a
functional annihilating the actual equation differential rows. -/
def extendAmbientPointDerivation (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    (hj : V ≤ C.regularImmersion.U j) (ha : V ≤ standardOpen (𝓞 K) C.dimension a)
    (ℓ : Module.Dual ℂ (Fin C.dimension → ℂ))
    (hℓ : ∀ k : Fin C.codimension, ℓ (fun i => ambientPointEvaluation C σ V hV g q
      ((ambientDifferentialBasis C hV a ha).repr
        (KaehlerDifferential.D (𝓞 K) (AmbientSectionRing C V)
          (ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates.residueAtlasEquationFamilyOn C j hj k)) i)) = 0) :
    letI := affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g)
    letI := pointSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      _ ((fibreOpen_isAffine C σ V hV).basicOpen g) q
    {δ : Derivation ℂ (PrincipalSectionRing C σ V g) ℂ //
      ∀ r : AmbientSectionRing C V,
        δ (ambientToFibre C σ V ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) r) =
          ℓ (fun i => ambientPointEvaluation C σ V hV g q
            ((ambientDifferentialBasis C hV a ha).repr
              (KaehlerDifferential.D (𝓞 K) (AmbientSectionRing C V) r) i))} := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI := affineScalarAlgebra C.toProjectiveFlatRelativeCurve (curveOpen C V)
  letI := curveSectionAlgebra C V
  letI := curvePointAlgebra C.toProjectiveFlatRelativeCurve σ (curveOpen C V)
    (hV.preimage C.embedding) g q
  letI : Algebra (AmbientSectionRing C V) ℂ := (ambientPointEvaluation C σ V hV g q).toAlgebra
  haveI := curve_isScalarTower C V
  haveI := curvePointAlgebra_arithmeticTower C.toProjectiveFlatRelativeCurve σ (curveOpen C V)
    (hV.preimage C.embedding) g q
  haveI : IsScalarTower (AmbientSectionRing C V) (CurveSectionRing C V) ℂ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (𝓞 K) (AmbientSectionRing C V) ℂ :=
    IsScalarTower.to₁₂₄ (𝓞 K) (AmbientSectionRing C V) (CurveSectionRing C V) ℂ
  let f := ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates.residueAtlasEquationFamilyOn C j hj
  let b := ambientDifferentialBasis C hV a ha
  let dA := basisPointDerivation b ℓ
  have hI : Ideal.span (Set.range f) = RingHom.ker (C.embedding.app V).hom :=
    ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates.residueAtlasEquationFamilyOn_ideal C j hV hj
  have hf : ∀ k, algebraMap (AmbientSectionRing C V) ℂ (f k) = 0 := by
    intro k
    have hk : (C.embedding.app V).hom (f k) = 0 := by
      change f k ∈ RingHom.ker (C.embedding.app V).hom
      rw [← hI]
      exact Ideal.subset_span ⟨k, rfl⟩
    change algebraMap (CurveSectionRing C V) ℂ ((C.embedding.app V).hom (f k)) = 0
    rw [hk, map_zero]
  have hdf : ∀ k, dA (f k) = 0 := hℓ
  have hker : ∀ r : AmbientSectionRing C V,
      algebraMap (AmbientSectionRing C V) (CurveSectionRing C V) r = 0 → dA r = 0 := by
    intro r hr
    have hrI : r ∈ Ideal.span (Set.range f) := by
      rw [hI]
      exact hr
    exact (pointDerivation_zero_on_equation_ideal dA f hf hdf hrI).2
  let hs : Function.Surjective (algebraMap (AmbientSectionRing C V) (CurveSectionRing C V)) :=
    C.embedding.app_surjective V hV
  let dS := quotientDerivation hs dA hker
  let e := extendCurvePointDerivation C.toProjectiveFlatRelativeCurve σ (curveOpen C V)
    (hV.preimage C.embedding) g q dS
  refine ⟨e.val, fun r => ?_⟩
  have he := e.property ((C.embedding.app V).hom r)
  change e.val (ambientToFibre C σ V
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) r) =
      dS (algebraMap (AmbientSectionRing C V) (CurveSectionRing C V) r) at he
  rw [quotientDerivation_algebraMap] at he
  exact he

/-- Restrict a genuine fibre point derivation to the original ambient
section ring through the actual closed-immersion quotient. -/
def restrictAmbientPointDerivation
    (δ :
      letI := affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
        ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g)
      letI := pointSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
        _ ((fibreOpen_isAffine C σ V hV).basicOpen g) q
      Derivation ℂ (PrincipalSectionRing C σ V g) ℂ) :
    letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
    letI : Algebra (AmbientSectionRing C V) ℂ := (ambientPointEvaluation C σ V hV g q).toAlgebra
    {d : Derivation (𝓞 K) (AmbientSectionRing C V) ℂ //
      ∀ r : AmbientSectionRing C V, d r = δ (ambientToFibre C σ V
        ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g) r)} := by
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI := affineScalarAlgebra C.toProjectiveFlatRelativeCurve (curveOpen C V)
  letI := curveSectionAlgebra C V
  letI := curvePointAlgebra C.toProjectiveFlatRelativeCurve σ (curveOpen C V)
    (hV.preimage C.embedding) g q
  letI : Algebra (AmbientSectionRing C V) ℂ := (ambientPointEvaluation C σ V hV g q).toAlgebra
  haveI := curve_isScalarTower C V
  haveI := curvePointAlgebra_arithmeticTower C.toProjectiveFlatRelativeCurve σ (curveOpen C V)
    (hV.preimage C.embedding) g q
  haveI : IsScalarTower (AmbientSectionRing C V) (CurveSectionRing C V) ℂ :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (𝓞 K) (AmbientSectionRing C V) ℂ :=
    IsScalarTower.to₁₂₄ (𝓞 K) (AmbientSectionRing C V) (CurveSectionRing C V) ℂ
  let dS := restrictCurvePointDerivation C.toProjectiveFlatRelativeCurve σ
    (curveOpen C V) (hV.preimage C.embedding) g q δ
  refine ⟨dS.val.compAlgebraMap (AmbientSectionRing C V), fun r => ?_⟩
  exact dS.property ((C.embedding.app V).hom r)

end ArithCoh.Jorgenson.OmegaAdjKaehler
