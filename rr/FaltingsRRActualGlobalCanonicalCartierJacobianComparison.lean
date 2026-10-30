import FaltingsRRActualGlobalNativeCartierTensorPointMetric
import FaltingsRRActualGlobalOriginalCartierEquationComparison

/-! SAME original Cartier scalar and SAME quotient-first Jacobian for the
canonical tensor metric and original finite residue chart. Immediate consumer:
actual native canonical metric411→original native Gram1798/degree7d6. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.CanonicalOriginalCartier
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (ArithCoh.Archimedean.genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ArithCoh.Archimedean.ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
  (D : AdjunctionChart C σ hSmooth c) (x : C.X)
  (hV : C.embedding ⁻¹ᵁ D.V ≤ actualResidueFrameOpen C E (D.j,D.a,x))

/-- The canonical metric's Cartier scalar is EXACTLY the original finite
residue equation;the ideal-fibre generator is retained before inclusion. -/
theorem actualCanonicalCartierEquation_original :
    CanonicalTensorPoleMetric.actualCartierFrameEquation C E x (C.embedding ⁻¹ᵁ D.V)
      (hV.trans inf_le_right) =
      actualResidueCartierEquation C E (D.j,D.a,x) (C.embedding ⁻¹ᵁ D.V) hV := by
  rw [actualResidueCartierEquation_inclusion]
  rfl

/-- The actual two choices of ambient lift give SAME arithmetic Jacobian
AFTER the original quotient map,without choosing them equal. -/
theorem actualCanonicalCartierJacobian_original :
    C.embedding.app D.V (ambientJacobian C D.j D.a D.hj D.ha
      (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x
        (hV.trans inf_le_right))) =
    C.embedding.app D.V (ambientJacobian C D.j D.a D.hj D.ha
      (actualResidueAmbientEquation C E (D.j,D.a,x) ⟨D.V,D.hV⟩ hV)) := by
  apply actualResidueJacobian_lift_independent C (D.j,D.a,x) ⟨D.V,D.hV⟩ D.hj D.ha
  exact ((CanonicalTensorPoleMetric.actualCartierFrameAmbientLift_lifts C E σ hSmooth D x
    (hV.trans inf_le_right)).trans (actualCanonicalCartierEquation_original C E σ hSmooth D x hV)).trans
      (actualResidueAmbientEquation_lifts C E (D.j,D.a,x) ⟨D.V,D.hV⟩ hV).symm

/-- WHOLE complex-open Jacobian equality for SAME original choices;every
actual point evaluation can consume it by congruence. -/
theorem actualCanonicalCartierComplexJacobian_original
    (g : Γ(ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
    (hD : Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤ D.dom) :
    originalJacobian C σ hSmooth D g hD
      (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x
        (hV.trans inf_le_right)) =
    originalJacobian C σ hSmooth D g hD
      (actualResidueAmbientEquation C E (D.j,D.a,x) ⟨D.V,D.hV⟩ hV) := by
  have h := actualCanonicalCartierJacobian_original C E σ hSmooth D x hV
  exact congrArg ((resO (hD.trans (D.dom_le.trans
      ((ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le D.g)))).comp
    ((ArithCoh.Archimedean.complexFibreι C.toProjectiveFlatRelativeCurve σ).app (curveOpen C D.V)).hom) h


/-- SAME actual point scalar,so the original published nonvanishing producer
and trace determinant use the canonical metric's SAME Jacobian. -/
theorem actualCanonicalCartierPointJacobian_original
    (g : Γ(ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
    (hD : Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤ D.dom)
    (q : ArithCoh.Archimedean.AffineSchemePoint (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g)) :
    originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD
        (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x
          (hV.trans inf_le_right))) =
    originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD
        (actualResidueAmbientEquation C E (D.j,D.a,x) ⟨D.V,D.hV⟩ hV)) :=
  congrArg (originalPointEvaluation (ArithCoh.Archimedean.complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (ArithCoh.Archimedean.complexFibre C.toProjectiveFlatRelativeCurve σ) g) q)
    (actualCanonicalCartierComplexJacobian_original C E σ hSmooth D x hV g hD)
end ArithCoh.Faltings.RiemannRochConstruction.CanonicalOriginalCartier
