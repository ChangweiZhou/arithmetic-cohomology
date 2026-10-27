import FaltingsRRCanonicalDualInsertionRow
import FaltingsRRPrimeSupportedPointSection
import FaltingsRROriginalQuotientH0Construction07Check
import RequestProject.Archimedean.ComplexFibreOriginalPrincipalAdjunction
import RequestProject.Archimedean.CanonicalAmbientSectionAdjunction
import RequestProject.Archimedean.OriginalTensorPullbackNormalization
import RequestProject.DRR.Divisor.AffineCommonFramesCore

/-! SOURCE ONLY. The literal original equation vector d(t)/t on a retained
principal adjunction refinement. Neither its differential nor inverse factor
is chosen by a trace condition. The supported global section is obtained by
feeding its actual point-fibre value to PrimeSupportedPointSection.
A trace-one theorem is NOT claimed here. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped TensorProduct Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (σ : K →+* ℂ) (i : Fin (C.dimension + 1))
  (a : chartRing C.toProjectiveFlatRelativeCurve σ i) (r : principalRing C σ i a)
  (k : C.regularImmersion.ι)
  (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
    (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))
local notation "T" => localizedRing C σ i a r
local notation "H" => refinedChartMap C.toProjectiveFlatRelativeCurve σ i
  (principalRestriction C σ i a ≫ localizationMap C σ i a r)
local notation "πσ" => complexFibreι C.toProjectiveFlatRelativeCurve σ
local notation "f" => H ≫ πσ
local notation "I" => immersionIdealSheaf E.ι
local notation "Iinv" => lineInverse I E.cartier
local notation "ω" => omegaAdj C
local notation "W" => arithmeticSerreTarget C I E.cartier
local instance : Algebra ℂ (principalRing C σ i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _
local instance : Algebra ℂ T :=
  ((algebraMap (principalRing C σ i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C σ i a))).toAlgebra
variable (kI : C.X) (U : C.X.Opens)
  (hU : U ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier kI) (hTop : ⊤ ≤ ((refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a ≫ localizationMap C σ i a r)) ≫ (complexFibreι C.toProjectiveFlatRelativeCurve σ)) ⁻¹ᵁ U)

private abbrev residueOriginalIdealGenerator :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(I,U) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((lineInverseOriginalCoordinates I E.cartier kI).e U hU).symm 1
private abbrev residueOriginalInverseGenerator :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(Iinv,U) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (chartSections (inverseLineFrameCocycle (lineInverseCover I E.cartier)
    (lineInverseOriginalCoordinates I E.cartier)) kI hU).symm 1

/-- This is the original ideal inclusion evaluated on its original frame,
then the actual geometric scalar map, not a supplied local parameter. -/
private def residueOriginalEquation :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    T :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  canonicalSectionScalarMap f U hTop
    (show Γ(C.X,U) from (immersionIdealInclusion E.ι).app U
      (residueOriginalIdealGenerator C E kI U hU))

/-- The original normalized adjunction inverse of the UNIVERSAL derivative
of the actual equation. No cotangent frame is selected to normalize it. -/
private def residueOriginalDifferential :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ((Scheme.Modules.pullback f).obj ω, ⊤) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((Scheme.Modules.pullbackComp H πσ).hom.app ω).app ⊤
    (((Scheme.Modules.restrictFunctorIsoPullback H).hom.app
      (complexLine C.toProjectiveFlatRelativeCurve σ ω)).app ⊤
      ((originalPrincipalAdjunctionIso C σ i a r k b h hSmooth q).inv.app ⊤
        (tilde.toOpen (principalDifferentialModule C σ i a r) ⊤
          (KaehlerDifferential.D ℂ T
            (residueOriginalEquation C E σ i a r kI U hU hTop)))))

/-- The actual target section before taking its point fibre: d(t) tensored
with the inverse ORIGINAL ideal frame, transported by the normalized original
tensor-pullback comparison. Its target is the original omega⊗I^{-1}. -/
def residueOriginalEquationVector :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ((Scheme.Modules.pullback f).obj W, ⊤) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let c := commonFrames ω Iinv (omegaAdj_locallyRankOne C)
    (lineInverse_locallyRankOne I E.cartier)
  exact (originalTensorPullbackIso f c.U c.A c.B c.iSup_eq_top).inv.app ⊤
    (sheafTensorSection ((Scheme.Modules.pullback f).obj ω)
      ((Scheme.Modules.pullback f).obj Iinv) ⊤
      (residueOriginalDifferential C E σ i a r k b h hSmooth q kI U hU hTop
        ⊗ₜ[Γ(Spec T,⊤)]
      canonicalPullbackSection f Iinv U hTop
        (residueOriginalInverseGenerator C E kI U hU)))

variable (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
  (pT : Spec (CommRingCat.of ℂ) ⟶ Spec (localizedRing C σ i a r)) (hpT : pT ≫ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a ≫ localizationMap C σ i a r)) = p.val)

/-- Canonical composition/restriction comparison, retaining the exact actual
point identity. This is not an arbitrary identification of fibre lines. -/
private def residueOriginalPointPullbackIso :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Scheme.Modules.pullback p.val).obj
      (complexLine C.toProjectiveFlatRelativeCurve σ W) ≅
        (Scheme.Modules.pullback pT).obj ((Scheme.Modules.pullback f).obj W) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (Scheme.Modules.pullbackComp p.val πσ).app W ≪≫
    (Scheme.Modules.pullbackCongr
      (show p.val ≫ πσ = pT ≫ f by rw [← Category.assoc, hpT])).app W ≪≫
    (Scheme.Modules.pullbackComp pT f).symm.app W

/-- The actual point-fibre vector to place in the specified split component.
It is constructed from d(t) and the original inverse frame, never from trace. -/
def residueOriginalPointEquationVector :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve σ W) p.val :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (residueOriginalPointPullbackIso C E σ i a r p pT hpT).inv.app ⊤
    (canonicalPullbackSection pT ((Scheme.Modules.pullback f).obj W) ⊤
      (by simp only [Scheme.Hom.preimage_top]; exact le_rfl)
      (residueOriginalEquationVector C E σ i a r k b h hSmooth q kI U hU hTop))

section Supported
variable [IsIntegral E.D]
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance : FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E

/-- The actual idempotent-supported equation vector, on exactly the quotient
carrier used by arithmeticOriginalQuotientH0. No arithmetic lift is selected. -/
def primeHorizontalOriginalResidueEquationSection
    (j : letI : Algebra K ℂ := σ.toAlgebra
      primeHorizontalPointIndex K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E))
    (pT : Spec (CommRingCat.of ℂ) ⟶ Spec T)
    (hpT : pT ≫ H =
      (primeHorizontalOriginalPoint C.toProjectiveFlatRelativeCurve E σ j).val) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(restrictQuot (arithmeticComplexSupportInclusion C.toProjectiveFlatRelativeCurve σ E)
      (complexLine C.toProjectiveFlatRelativeCurve σ W), ⊤) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  primeHorizontalSupportedPointSection C E σ j
    (residueOriginalPointEquationVector C E σ i a r k b h hSmooth q kI U hU hTop
      (primeHorizontalOriginalPoint C.toProjectiveFlatRelativeCurve E σ j) pT hpT)

/-- The exact scalar-extended quotient H0 input for the original H002
connecting map. It need not be a pure tensor or descend to a section over O_K.
The pending original quotient-unit square is still required to identify its
boundary with the complex geometric row's boundary. -/
def primeHorizontalOriginalResidueTensorH0
    (j : letI : Algebra K ℂ := σ.toAlgebra
      primeHorizontalPointIndex K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E))
    (pT : Spec (CommRingCat.of ℂ) ⟶ Spec T)
    (hpT : pT ≫ H =
      (primeHorizontalOriginalPoint C.toProjectiveFlatRelativeCurve E σ j).val) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ℂ ⊗[𝓞 K] HR (baseHom C.f) (restrictQuot E.ι W) 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (arithmeticOriginalQuotientH0 C.toProjectiveFlatRelativeCurve σ E W
    (arithmeticSerreTarget_locallyRankOne C I E.cartier)).symm
      ((ArithCoh.SheafCoh.H0AddEquiv
        (modAb (restrictQuot
          (arithmeticComplexSupportInclusion C.toProjectiveFlatRelativeCurve σ E)
          (complexLine C.toProjectiveFlatRelativeCurve σ W))) ⊤).symm
        (primeHorizontalOriginalResidueEquationSection C E σ i a r k b h hSmooth q
          kI U hU hTop j pT hpT))
end Supported

end ArithCoh.Faltings.RiemannRochConstruction
