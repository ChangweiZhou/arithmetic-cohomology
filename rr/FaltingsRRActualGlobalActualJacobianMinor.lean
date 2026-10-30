import FaltingsRRActualGlobalAmbientPointDetection
import FaltingsRRActualGlobalPointDerivationCross

/-! Detection of an actual fibre point tangent by original ambient coordinates. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Archimedean.AffineSchemePoint
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
  (σ : K →+* ℂ) (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V)
  (g : FibreSectionRing C σ V)
  (q : AffineSchemePoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g))
local instance minorComplexAlgebra : Algebra ℂ (PrincipalSectionRing C σ V g) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g)
/-- The original equation Jacobian has a nonzero cofactor at a genuine
complex point with its actual rank-one differential frame. The tangent
annihilator hypothesis is derived through actual quotient/base extension. -/
theorem exists_actual_jacobian_minor_ne_zero
    (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    (hj : V ≤ C.regularImmersion.U j) (ha : V ≤ standardOpen (𝓞 K) C.dimension a)
    (b₁ : Module.Basis (Fin 1) (PrincipalSectionRing C σ V g)
      (KaehlerDifferential ℂ (PrincipalSectionRing C σ V g)))
    (φ : PrincipalSectionRing C σ V g) (hb₁ : b₁ 0 = KaehlerDifferential.D ℂ _ φ) :
    letI := pointSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      _ ((fibreOpen_isAffine C σ V hV).basicOpen g) q
    ∃ i : Fin C.dimension, ambientPointEvaluation C σ V hV g q
      (ambientJacobian C j a hj ha
        (resO ha (coordinateSection (𝓞 K) C.dimension a (a.succAbove i)))) ≠ 0 := by
  classical
  letI := pointSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    _ ((fibreOpen_isAffine C σ V hV).basicOpen g) q
  haveI := pointSectionAlgebra_scalarTower (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    _ ((fibreOpen_isAffine C σ V hV).basicOpen g) q
  letI := ambientAlgebra C V
  let d₀ := basisPointDerivation b₁ (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)
  have hφ : d₀ φ = 1 := by
    rw [basisPointDerivation_apply, ← hb₁]
    simp [Module.Basis.repr_self]
  have hd₀ : d₀ ≠ 0 := by
    intro h
    have hz : d₀ φ = 0 := by rw [h]; rfl
    exact one_ne_zero (hφ.symm.trans hz)
  obtain ⟨i₀, hi₀⟩ := exists_ambient_coordinate_derivative_ne_zero C σ V hV g q a ha d₀ hd₀
  let F : Fin C.codimension → Fin C.dimension → ℂ := fun k i =>
    ambientPointEvaluation C σ V hV g q ((ambientDifferentialBasis C hV a ha).repr
      (KaehlerDifferential.D (𝓞 K) (AmbientSectionRing C V)
        (ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates.residueAtlasEquationFamilyOn C j hj k)) i)
  have H : ∀ ℓ : Module.Dual ℂ (Fin C.dimension → ℂ), (∀ k, ℓ (F k) = 0) →
      ℓ (Pi.single i₀ 1) = 0 → ℓ = 0 := by
    intro ℓ hℓ hi
    let e := extendAmbientPointDerivation C σ V hV g q j a hj ha ℓ hℓ
    have he : ∀ i, e.val (ambientToFibre C σ V
        ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g)
        (resO ha (coordinateSection (𝓞 K) C.dimension a (a.succAbove i)))) =
        ℓ (Pi.single i 1) := by
      intro i
      rw [e.property, ← ambientDifferentialBasis_apply C hV a ha i]
      congr 1
      funext k
      by_cases h : k = i <;> simp [Module.Basis.repr_self, Pi.single_apply, h]
    have hez : e.val = 0 := pointDerivation_eq_zero_of_detecting_function b₁ φ hb₁ d₀ e.val
      _ hi₀ ((he i₀).trans hi)
    apply (Pi.basisFun ℂ (Fin C.dimension)).ext
    intro i
    have hx : ℓ (Pi.single i 1) = 0 := by
      rw [← he, hez]
      rfl
    simpa using hx
  obtain ⟨i, hi⟩ := exists_consRowMatrix_det_ne_zero C.codimension_add_one F i₀ H
  refine ⟨i, ?_⟩
  rw [ambientJacobian_coordinate_evaluation C j a hV hj ha]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hi

end ArithCoh.Jorgenson.OmegaAdjKaehler
