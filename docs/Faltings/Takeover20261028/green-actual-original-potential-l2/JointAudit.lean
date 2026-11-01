import FaltingsRRActualGreenPotentialL2
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.RiemannRochConstruction
namespace ArithCoh.Faltings.TakeoverGreenL2Audit
noncomputable section
theorem literalCutoffCertificate (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    MemLp (chartCutoffNegLogPotential Ω a ha) 2 volume :=
  actualGreenConstructedCutoff_memLp_two Ω a ha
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
theorem literalGlobalCertificate (q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
    MemLp (complexFibreGlobalCutoffNegLog C.toProjectiveFlatRelativeCurve σ hSmooth q) 2
      (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) :=
  actualGreenGlobalCutoff_memLp_two C σ hSmooth P A q
theorem literalNormalizedCertificate
    (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
    (q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
    MemLp (complexFibreNormalizedLogPotential C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected q) 2
      (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) :=
  actualGreenNormalizedPotential_memLp_two C σ hSmooth P A hConnected q
end
end ArithCoh.Faltings.TakeoverGreenL2Audit
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualGreenConstructedCutoff_memLp_two
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualGreenGlobalCutoff_memLp_two
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualGreenNormalizedPotential_memLp_two
#print axioms ArithCoh.Faltings.TakeoverGreenL2Audit.literalCutoffCertificate
#print axioms ArithCoh.Faltings.TakeoverGreenL2Audit.literalGlobalCertificate
#print axioms ArithCoh.Faltings.TakeoverGreenL2Audit.literalNormalizedCertificate
#check @ArithCoh.Faltings.RiemannRochConstruction.actualGreenGlobalCutoff_memLp_two
#check @ArithCoh.Faltings.RiemannRochConstruction.actualGreenNormalizedPotential_memLp_two
