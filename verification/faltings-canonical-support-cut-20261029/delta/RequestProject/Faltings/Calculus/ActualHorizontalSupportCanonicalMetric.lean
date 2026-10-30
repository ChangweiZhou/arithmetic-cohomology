import RequestProject.Faltings.Calculus.ActualHorizontalResidueSupportFramePoint

/-! ACTUAL original horizontal support instantiation of the canonical native
metric. Immediate consumer:421→published original native Gram1798/degree7d6.
The E→arithmetic point square is PRODUCED,not a supplied map premise. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric
open NativeOriginalFrameCoordinate NativeOriginalPointNorm
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (i : actualHorizontalResidueSupportIndex C E σ)
  (D : AdjunctionChart C σ hSmooth (actualHorizontalResidueSupportPoint C E σ i))
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (hm : (actualHorizontalResidueSupportPoint C E σ i).val default ∈
    Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)

/-- The actual complex support point in the SAME genuine basic open. -/
def actualHorizontalResidueCanonicalLift :
    ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve σ
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) :=
  complexRationalPointLift C.toProjectiveFlatRelativeCurve σ _
    (actualHorizontalResidueSupportPoint C E σ i) hm

/-- Actual support hp is a CONCLUSION of the original point construction
and the original closed immersion;not a metric/map compatibility premise. -/
theorem actualHorizontalResidueCanonicalLift_source_square :
    actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι =
      ((actualHorizontalResidueCanonicalLift C E σ hSmooth i D g hm).val ≫
        (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ := by
  have hq := congrArg Subtype.val (complexRationalPointLift_inclusion C.toProjectiveFlatRelativeCurve σ
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g)
    (actualHorizontalResidueSupportPoint C E σ i) hm)
  change (actualHorizontalResidueCanonicalLift C E σ hSmooth i D g hm).val ≫
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g).ι =
      (actualHorizontalResidueSupportPoint C E σ i).val at hq
  rw [hq]
  exact (actualHorizontalResidueDivisorPoint_arithmetic C E σ i).symm

variable (x : C.X)
  (hV : C.embedding ⁻¹ᵁ D.V ≤ actualResidueFrameOpen C E (D.j,D.a,x))
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ D.V)]

/-- The coordinate produced by420 is LITERALLY the original named native
support-point coordinate consumed by1798/7d6,not a new point-fibre model. -/
theorem actualHorizontalCanonical_original_named_coordinate :
    actualOriginalSupportedPointCoordinate C E σ hSmooth D g
      (actualHorizontalResidueCanonicalLift C E σ hSmooth i D g hm)
      (actualHorizontalResidueDivisorPoint C E σ i)
      (actualHorizontalResidueCanonicalLift_source_square C E σ hSmooth i D g hm) x hV =
    actualHorizontalResiduePointFibreCoordinate C E (D.j,D.a,x) ⟨D.V,D.hV⟩ hV σ i := by
  rfl
end ArithCoh.Faltings.RiemannRochConstruction.HorizontalSupportCanonicalMetric
