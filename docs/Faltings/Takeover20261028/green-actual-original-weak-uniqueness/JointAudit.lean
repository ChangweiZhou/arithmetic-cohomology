import FaltingsRRActualGreenWeakUniqueness
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.RiemannRochConstruction
namespace ArithCoh.Faltings.TakeoverGreenUniquenessAudit
noncomputable section
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance : MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
local instance : BorelSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) := ⟨rfl⟩
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
include hConnected in
theorem literalPoissonCertificate
    (f : complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth)
    (hf0 : (∫ p,f.val p ∂complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)=0) :
    ∃ v : complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth,
      complexFibreSmoothScalarFaltingsLaplacian C.toProjectiveFlatRelativeCurve σ hSmooth A v = f ∧
      (∫ p,v.val p ∂complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)=0 :=
  actualGreenSmoothMeanZeroPoisson C σ hSmooth P A hConnected f hf0
include hConnected in
theorem literalKernelCertificate
    (q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
    (u : Lp ℂ 2 (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A))
    (hu0 : (∫ p,u p ∂complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)=0)
    (hweak : ∀ t : complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth,
      (∫ p,u p * (complexFibreSmoothScalarFaltingsLaplacian C.toProjectiveFlatRelativeCurve σ hSmooth A t).val p
        ∂complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)=0) : u=0 :=
  actualGreenWeakHarmonic_zero C σ hSmooth P A hConnected q u hu0 hweak
theorem literalUniqueCertificate
    (q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
    (v : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ → ℂ)
    (hv2 : MemLp v 2 (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A))
    (hv0 : (∫ p,v p ∂complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)=0)
    (hvweak : ∀ t : complexFibreSmoothScalarSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth,
      Integrable (fun p => v p * (complexFibreSmoothScalarFaltingsLaplacian C.toProjectiveFlatRelativeCurve σ hSmooth A t).val p)
        (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) ∧
      (∫ p,v p * (complexFibreSmoothScalarFaltingsLaplacian C.toProjectiveFlatRelativeCurve σ hSmooth A t).val p
        ∂complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) =
      t.val q - (((Measure.real (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ)⁻¹ : ℝ) : ℂ) *
      (∫ p,t.val p ∂complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A)) :
    v =ᵐ[complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A]
      complexFibreNormalizedLogPotential C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected q :=
  actualGreenNormalizedPotential_unique C σ hSmooth P A hConnected q v hv2 hv0 hvweak
end
end ArithCoh.Faltings.TakeoverGreenUniquenessAudit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualGreenSmoothMeanZeroPoisson
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualGreenSmoothConjugate
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualGreenWeakHarmonic_zero
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualGreenNormalizedPotential_unique
#print axioms ArithCoh.Faltings.TakeoverGreenUniquenessAudit.literalPoissonCertificate
#print axioms ArithCoh.Faltings.TakeoverGreenUniquenessAudit.literalKernelCertificate
#print axioms ArithCoh.Faltings.TakeoverGreenUniquenessAudit.literalUniqueCertificate
#check @ArithCoh.Faltings.RiemannRochConstruction.actualGreenSmoothMeanZeroPoisson
#check @ArithCoh.Faltings.RiemannRochConstruction.actualGreenWeakHarmonic_zero
#check @ArithCoh.Faltings.RiemannRochConstruction.actualGreenNormalizedPotential_unique
