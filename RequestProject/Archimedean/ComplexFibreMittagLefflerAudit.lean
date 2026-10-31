import RequestProject.Archimedean.ComplexFibreMittagLeffler

/-!
# Audit for MDol (Mittag-Leffler on `X_σ` and base-point-freeness of `μ_Ar`)

Each main declaration of `ComplexFibreMittagLefflerCore`, `ComplexFibreMittagLefflerForm`
and `ComplexFibreMittagLeffler` must depend only on `propext`, `Classical.choice` and
`Quot.sound`.
-/

#print axioms ArithCoh.Archimedean.complexFibreForm_eq_zero_of_eventuallyEq_zero
#print axioms ArithCoh.Archimedean.complexFibreForm_ext_off_point
#print axioms ArithCoh.Archimedean.ComplexFibreSimplePoleFunction.mulEnd
#print axioms ArithCoh.Archimedean.ComplexFibreSimplePoleFunction.false_of_formsVanishAt
#print axioms ArithCoh.Archimedean.complexFibreCanonicalBasePointFreeness_of_mittagLeffler
#print axioms ArithCoh.Archimedean.complexFibreMLChartForm
#print axioms ArithCoh.Archimedean.complexFibreMLChartForm_coefficient_self
#print axioms ArithCoh.Archimedean.complexFibreMLChartForm_pairing
#print axioms ArithCoh.Archimedean.complexFibreMLChartForm_exists_dbar_primitive
#print axioms ArithCoh.Archimedean.complexFibreMLξ_integral_eq_zero
#print axioms ArithCoh.Archimedean.complexFibreMLCoeff_analyticAt
#print axioms ArithCoh.Archimedean.complexFibreMLCoeff_transition
#print axioms ArithCoh.Archimedean.complexFibreMLCoeff_pole
#print axioms ArithCoh.Archimedean.complexFibreMittagLefflerSimplePole_holds
#print axioms ArithCoh.Archimedean.complexFibreCanonicalBasePointFreeness_holds

open ArithCoh.Archimedean ArithCoh.Curves in
/-- The final statements, with their written types. -/
example {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    ComplexFibreMittagLefflerSimplePole C σ hSmooth :=
  complexFibreMittagLefflerSimplePole_holds C σ hSmooth

open ArithCoh.Archimedean ArithCoh.Curves in
example {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hconn : @PreconnectedSpace (ComplexRationalPoint C σ) (complexRationalPointTopology C σ)) :
    ComplexFibreCanonicalBasePointFreeness C σ hSmooth :=
  @complexFibreCanonicalBasePointFreeness_holds _ _ _ C σ hSmooth hconn
