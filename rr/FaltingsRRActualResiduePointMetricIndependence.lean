import FaltingsRRActualResiduePointFrameIndependence
import FaltingsRRActualResiduePointGreenCore

/-! WHOLE actual original residue Green point norm is independent of ALL
normal,PN,Cartier and ambient affine frame choices. Immediate consumer:
canonical omegaAdj/Cartier tensor metric and native complex determinant.
The SAME actual other-support Green product is retained on both sides. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance residuePointMetricTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  (i : actualHorizontalResidueSupportIndex C E σ)
  (k l : actualResidueFrameIndex C)
  (V V' : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hk : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hl : C.embedding ⁻¹ᵁ V'.1 ≤ actualResidueFrameOpen C E l)
  (hjk : V.1 ≤ C.regularImmersion.U k.1) (hjl : V'.1 ≤ C.regularImmersion.U l.1)
  (hak : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  (hal : V'.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension l.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V'.1)]

/-- Whole actual point-fibre norm independence,not just native generators.
Both cores come from the original point pullbacks,J and actual Green values;
no metric/scalar agreement premise is present. -/
theorem actualHorizontalResiduePointGreenCore_norm_independent
    (v : actualHorizontalResiduePointFibre C E σ i) :
    (letI := actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hk hjk hak i
     letI : NormedAddCommGroup (actualHorizontalResiduePointFibre C E σ i) :=
       InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
     ‖v‖) =
    (letI := actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected l V' hl hjl hal i
     letI : NormedAddCommGroup (actualHorizontalResiduePointFibre C E σ i) :=
       InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
     ‖v‖) := by
  have hρ := actualHorizontalResiduePointTraceLinear_independent C E σ i k l V V' hk hl hjk hjl hak hal
  calc
    _ = ‖actualHorizontalResiduePointTraceLinear C E σ i k V hk hjk hak v‖ *
        actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i := by
      simpa only [actualHorizontalResiduePointTraceLinear,LinearMap.smul_apply,
        LinearEquiv.coe_coe,smul_eq_mul,inv_mul_eq_div] using
        actualHorizontalResiduePointGreenCore_norm C E σ hSmooth P A hConnected k V hk hjk hak i v
    _ = ‖actualHorizontalResiduePointTraceLinear C E σ i l V' hl hjl hal v‖ *
        actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i := by rw [hρ]
    _ = _ := by
      symm
      simpa only [actualHorizontalResiduePointTraceLinear,LinearMap.smul_apply,
        LinearEquiv.coe_coe,smul_eq_mul,inv_mul_eq_div] using
        actualHorizontalResiduePointGreenCore_norm C E σ hSmooth P A hConnected l V' hl hjl hal i v
end ArithCoh.Faltings.RiemannRochConstruction
