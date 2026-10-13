import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleDivisor

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
open nonZeroDivisors
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The REAL first tautological section ideal on a chosen genuine
affine open of the original relative total curve T. -/
abbrev complexFibreOriginalOrderedAffineFirstIdeal
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    Ideal (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) :=
  (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.ideal U

/-- The REAL second tautological section ideal on the same
original relative total-space affine open. -/
abbrev complexFibreOriginalOrderedAffineSecondIdeal
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    Ideal (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) :=
  (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.ideal U

/-- The REAL global doubled-point ideal sheaf evaluated on an
actual affine open of T, not a synthetic quadratic coordinate ring. -/
abbrev complexFibreOriginalOrderedAffineDoubleIdeal
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    Ideal (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) :=
  (complexFibreOriginalOrderedDoubleIdeal C σ).ideal U

/-- The source-defined global ideal really is the product of the
actual two section ideals on each original affine open. -/
theorem complexFibreOriginalOrderedAffineDouble_eq_mul
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    complexFibreOriginalOrderedAffineDoubleIdeal C σ U =
      complexFibreOriginalOrderedAffineFirstIdeal C σ U *
        complexFibreOriginalOrderedAffineSecondIdeal C σ U :=
  complexFibreOriginalOrderedDoubleIdeal_affine C σ U


end ArithCoh.Archimedean
