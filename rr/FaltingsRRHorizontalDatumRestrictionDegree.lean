import FaltingsRRHorizontalNormTensorFinite
import FaltingsRRActualSupportGramDeterminant
import FaltingsRRActualFiniteSignedPointGreenNorm

/-! SOURCE ONLY / UNCOMPILED. A numerical abbreviation for the unchanged
canonical restriction lattice and the already constructed point datum. It
adds no norm, isometry, intersection value, or determinant model. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.Archimedean
open scoped Classical BigOperators
local macro "datumDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (N : C.X.Modules) (hN : LocallyRankOne N)
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C E) := primeHorizontalGenericField_field C E
local instance : FiniteDimensional K (primeHorizontalGenericField C E) := primeHorizontalGenericField_finite C E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C E) := primeHorizontalGenericField_separable C E

/-- The original retained canonical frame norm for an already computed
coordinate/coefficient datum. The point map itself is not an argument. -/
def actualRRDatumRestrictionFrameNorm (σ : K →+* ℂ)
    (d : ∀ q : ComplexRationalPoint C σ, (datumDegree% ActualRRPointGreenDatum) C σ N q) : ℝ :=
  ‖(actualRRSupportFrameMetricMatrix C E σ N hN
    (fun j => (datumDegree% ActualRRPointGreenDatum.coordinate) (d (primeHorizontalOriginalPoint C E σ j)))
    (fun j => (datumDegree% ActualRRPointGreenDatum.coefficient) (d (primeHorizontalOriginalPoint C E σ j)))
    (fun j => (datumDegree% ActualRRPointGreenDatum.coefficient_pos) (d (primeHorizontalOriginalPoint C E σ j)))).det‖

theorem actualRRDatumRestrictionFrameNorm_pos (σ : K →+* ℂ)
    (d : ∀ q : ComplexRationalPoint C σ, (datumDegree% ActualRRPointGreenDatum) C σ N q) :
    0 < actualRRDatumRestrictionFrameNorm C E N hN σ d :=
  norm_pos_iff.mpr (actualRRSupportFrameMetricMatrix_det_ne_zero C E σ N hN _ _ _)

/-- The numerical value of the SAME canonical fractional norm line. In the
fixed-word application every d is supplied by the existing finite06 recursion. -/
def actualRRDatumRestrictionDegree
    (d : ∀ (w : InfinitePlace K) (q : ComplexRationalPoint C w.embedding),
      (datumDegree% ActualRRPointGreenDatum) C w.embedding N q) : ℝ :=
  -Real.log (ActualBoundaryFlag.latticeNorm (originalSupportedNormLineCanonicalLattice C E N hN)) -
    ∑ w : InfinitePlace K, (w.mult : ℝ) *
      (Real.log (actualRRDatumRestrictionFrameNorm C E N hN w.embedding (d w)) -
        Real.log (actualRRRestrictionUnitFrameNorm C E w.embedding))

end ArithCoh.Faltings.RiemannRochConstruction
