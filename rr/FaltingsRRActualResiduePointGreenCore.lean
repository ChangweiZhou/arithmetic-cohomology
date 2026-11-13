import FaltingsRRActualResidueSupportDistinct
import FaltingsRRActualResidueNativePointEvaluation
import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen
import RequestProject.RelativeCanonical.GeometricFibreWeightedHermitian

/-! Actual Green/residue point norm on the literal omegaAdj(E)|E fibre.
The coefficient uses the actual nonzero original J and ALL OTHER produced
support Green values. Its exact native point-value norm is the immediate
complex determinant receiver. Canonical tensor-metric identification and
whole frame independence remain subsequent obligations,not premises here. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance residuePointGreenGenericField : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance residuePointGreenGenericFinite : FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance residuePointGreenTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

/-- Exact contribution of ALL OTHER actual original support points. -/
def actualHorizontalResidueOtherGreenProduct
    (i : actualHorizontalResidueSupportIndex C E σ) : ℝ := by
  classical
  letI : Algebra K ℂ := σ.toAlgebra
  letI : IsArtinianRing (ℂ ⊗[K] primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
    IsArtinianRing.of_finite ℂ _
  letI : Fintype (actualHorizontalResidueSupportIndex C E σ) := Fintype.ofFinite _
  letI : DecidableEq (actualHorizontalResidueSupportIndex C E σ) := Classical.decEq _
  exact ∏ j ∈ Finset.univ.erase i,
    complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected
      (actualHorizontalResidueSupportPoint C E σ j) (actualHorizontalResidueSupportPoint C E σ i)

/-- Positivity is produced from genuine point distinctness;no positive
Green weight or noncollision hypothesis is supplied. -/
theorem actualHorizontalResidueOtherGreenProduct_pos
    (i : actualHorizontalResidueSupportIndex C E σ) :
    0 < actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i := by
  classical
  letI : Algebra K ℂ := σ.toAlgebra
  letI : IsArtinianRing (ℂ ⊗[K] primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
    IsArtinianRing.of_finite ℂ _
  letI : Fintype (actualHorizontalResidueSupportIndex C E σ) := Fintype.ofFinite _
  letI : DecidableEq (actualHorizontalResidueSupportIndex C E σ) := Classical.decEq _
  apply Finset.prod_pos
  intro j hj
  apply complexFibreMultiplicativeGreen_pos
  intro h
  exact (Finset.ne_of_mem_erase hj) ((actualHorizontalResidueSupportPoint_injective C E σ h).symm)

variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
  (i : actualHorizontalResidueSupportIndex C E σ)

/-- The actual point fibre and actual coordinate/J determine this Green
residue Hermitian core;the coefficient is produced from J and other Green
values. This declaration alone does not assert canonical tensor isometry. -/
def actualHorizontalResiduePointGreenCore :
    InnerProductSpace.Core ℂ (actualHorizontalResiduePointFibre C E σ i) :=
  geometricFibreWeightedHermitianCore (actualHorizontalResidueRestriction C E)
    (actualHorizontalResidueDivisorPoint C E σ i)
    (actualHorizontalResiduePointFibreCoordinate C E k V hV σ i)
    (‖actualHorizontalResidueOpenPointEvaluation C E σ i ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
      (actualHorizontalResidueJacobian C E k V hV hj ha)‖ /
      actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i)
    (div_pos (norm_pos_iff.mpr (actualHorizontalResidueJacobian_point_ne_zero C E k V hV hj ha σ i))
      (actualHorizontalResidueOtherGreenProduct_pos C E σ hSmooth P A hConnected i))

/-- Whole genuine point-fibre norm retains the original coefficient/J AND
OTHER-support Green factors. Nothing is silently normalized to one. -/
theorem actualHorizontalResiduePointGreenCore_norm
    (v : actualHorizontalResiduePointFibre C E σ i) :
    letI := actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hV hj ha i
    letI : NormedAddCommGroup (actualHorizontalResiduePointFibre C E σ i) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖v‖ =
      ‖actualHorizontalResiduePointFibreCoordinate C E k V hV σ i v /
        actualHorizontalResidueOpenPointEvaluation C E σ i ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
          (actualHorizontalResidueJacobian C E k V hV hj ha)‖ *
      actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i := by
  rw [geometricFibreWeightedHermitianCore_norm]
  rw [norm_div,div_div_eq_mul_div]
  ring

/-- Literal original native H0 section,actual point pullback and SAME
coefficient/J all feed the genuine point core norm,with other G retained. -/
theorem actualHorizontalResiduePointGreenCore_native_norm
    (w : actualHorizontalResidueH0 C E) :
    letI := actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hV hj ha i
    letI : NormedAddCommGroup (actualHorizontalResiduePointFibre C E σ i) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖actualHorizontalResidueLocalPointSection C E k V hV σ i
        (actualHorizontalResidueH0FrameSection C E k w)‖ =
      ‖actualHorizontalResidueH0PointValue C E k V hV hj ha σ i w‖ *
        actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i :=
  actualHorizontalResiduePointGreenCore_norm C E σ hSmooth P A hConnected k V hV hj ha i _
end ArithCoh.Faltings.RiemannRochConstruction
