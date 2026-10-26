import RequestProject.Archimedean.ComplexFibreExtendedConormal
import RequestProject.Archimedean.NormalDeterminantFrameChange
import Mathlib.RingTheory.Extension.Cotangent.Basic

/-!
# The ordered ambient differential basis of the actual complex presentation

The basis consists of the differentials of the actual complementary projective
coordinates, in their original `Fin` order. Its determinant coordinate carries
the projective sign `(-1)^i`, the normalization of the original canonical twist.
No basis or comparison is supplied as data.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance chartAlgebra_ComplexFibreAmbientDifferentialFrame : Algebra ℂ (chartRing C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

local instance presentationAlgebra_ComplexFibreAmbientDifferentialFrame :
    Algebra (MvPolynomial (Fin C.dimension) ℂ) (chartRing C σ i) :=
  (complexFibreCoordinatePolynomialExtension C σ i).algebra₂

abbrev polynomialAmbientModule : ModuleCat (chartRing C σ i) :=
  ModuleCat.of (chartRing C σ i)
    (complexFibreCoordinatePolynomialExtension C σ i).CotangentSpace

/-- The literal ordered polynomial differentials, extended to the actual
complex-curve chart through its original coordinate presentation. -/
def polynomialAmbientBasis :
    Module.Basis (Fin C.dimension) (chartRing C σ i)
      (polynomialAmbientModule C σ i) :=
  (KaehlerDifferential.mvPolynomialBasis ℂ (Fin C.dimension)).baseChange (chartRing C σ i)

@[simp]
theorem polynomialAmbientBasis_apply (a : Fin C.dimension) :
    polynomialAmbientBasis C σ i a =
      (1 : chartRing C σ i) ⊗ₜ[MvPolynomial (Fin C.dimension) ℂ]
        KaehlerDifferential.D ℂ (MvPolynomial (Fin C.dimension) ℂ) (MvPolynomial.X a) := by
  exact (Module.Basis.baseChange_apply (chartRing C σ i)
    (KaehlerDifferential.mvPolynomialBasis ℂ (Fin C.dimension)) a).trans
    (congrArg (fun x => (1 : chartRing C σ i) ⊗ₜ[MvPolynomial (Fin C.dimension) ℂ] x)
      (KaehlerDifferential.mvPolynomialBasis_apply ℂ (Fin C.dimension) a))

/-- The basis maps to the differential of the actual original coordinate
section, so its coordinate meaning is fixed independently of the frame. -/
theorem polynomialAmbientBasis_toKaehler (a : Fin C.dimension) :
    (complexFibreCoordinatePolynomialExtension C σ i).toKaehler
        (polynomialAmbientBasis C σ i a) =
      KaehlerDifferential.D ℂ (chartRing C σ i)
        (complexFibreCurveCoordinateSection C σ i (i.succAbove a)) := by
  rw [polynomialAmbientBasis_apply]
  change KaehlerDifferential.mapBaseChange ℂ (MvPolynomial (Fin C.dimension) ℂ)
    (chartRing C σ i)
      ((1 : chartRing C σ i) ⊗ₜ[MvPolynomial (Fin C.dimension) ℂ]
        KaehlerDifferential.D ℂ (MvPolynomial (Fin C.dimension) ℂ) (MvPolynomial.X a)) = _
  rw [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D]
  change (1 : chartRing C σ i) •
    KaehlerDifferential.D ℂ (chartRing C σ i)
      (complexFibreCoordinatePolynomialMap C σ i (MvPolynomial.X a)) = _
  rw [one_smul, complexFibreCoordinatePolynomialMap_variable]

variable {T : CommRingCat} (f : chartRing C σ i ⟶ T)

abbrev extendedAmbientModule : ModuleCat T :=
  (ModuleCat.extendScalars f.hom).obj (polynomialAmbientModule C σ i)

/-- The same ordered basis on the actual affine refinement. -/
def extendedAmbientBasis :
    Module.Basis (Fin C.dimension) T (extendedAmbientModule C σ i f) := by
  letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
  exact (polynomialAmbientBasis C σ i).baseChange T

@[simp]
theorem extendedAmbientBasis_apply (a : Fin C.dimension) :
    letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
    extendedAmbientBasis C σ i f a =
      (1 : T) ⊗ₜ[chartRing C σ i]
        ((1 : chartRing C σ i) ⊗ₜ[MvPolynomial (Fin C.dimension) ℂ]
          KaehlerDifferential.D ℂ (MvPolynomial (Fin C.dimension) ℂ) (MvPolynomial.X a)) := by
  letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
  exact (Module.Basis.baseChange_apply T (polynomialAmbientBasis C σ i) a).trans
    (congrArg (fun x => (1 : T) ⊗ₜ[chartRing C σ i] x)
      (polynomialAmbientBasis_apply C σ i a))

/-- The fixed projective canonical sign, applied to the actual ordered
coordinate-differential determinant frame. -/
def signedAmbientDeterminantFrame :
    (⋀[T]^C.dimension (extendedAmbientModule C σ i f)) ≃ₗ[T] T :=
  (determinantFrame (extendedAmbientBasis C σ i f)).trans
    (LinearEquiv.smulOfUnit ((-1 : Tˣ) ^ i.val))

theorem signedAmbientDeterminantFrame_apply
    (x : ⋀[T]^C.dimension (extendedAmbientModule C σ i f)) :
    signedAmbientDeterminantFrame C σ i f x =
      (-1 : T) ^ i.val * determinantFrame (extendedAmbientBasis C σ i f) x := by
  change (↑((-1 : Tˣ) ^ i.val) : T) •
    determinantFrame (extendedAmbientBasis C σ i f) x = _
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, smul_eq_mul]

/-- The unit of the canonical twist is the signed ordered ambient wedge.
This is the same `(-1)^i` normalization as the actual projective top-form map. -/
theorem signedAmbientDeterminantFrame_symm_one :
    (signedAmbientDeterminantFrame C σ i f).symm 1 =
      (-1 : T) ^ i.val • exteriorPower.ιMulti T C.dimension
        (extendedAmbientBasis C σ i f) := by
  apply (signedAmbientDeterminantFrame C σ i f).injective
  rw [LinearEquiv.apply_symm_apply, signedAmbientDeterminantFrame_apply,
    map_smul, determinantFrame_ιMulti_self]
  have hs : (-1 : T) ^ i.val * (-1 : T) ^ i.val = 1 := by
    rw [← mul_pow]
    simp only [neg_one_mul, neg_neg, one_pow]
  simpa only [smul_eq_mul, mul_one] using hs.symm

end ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
