module

public import RequestProject.Archimedean.PolynomialZeroLocusChart

/-!
# The actual regular section giving each affine line-chart coordinate

The coordinate is derived from the selected complementary generator in the
accepted submersive presentation. It is a genuine regular-function evaluation
minus its value at the chart center, on all actual algebra points. No transition
analyticity or manifold structure is supplied as an input.
-/

@[expose] public section

noncomputable section

namespace ArithCoh.Archimedean

variable {S ι ρ : Type*} [CommRing S] [Algebra ℂ S]
variable [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]

/-- The unique free generator selected by the existing line-coordinate equivalence. -/
def presentationLineCoordinateIndex (P : Algebra.PreSubmersivePresentation ℂ S ι ρ)
    (h : P.dimension = 1) : PresentationComplement P :=
  (presentationComplementEquivFin P h).symm (0 : Fin 1)

/-- The accepted line equivalence evaluates at its actual selected free index. -/
theorem presentationComplementLine_apply
    (P : Algebra.PreSubmersivePresentation ℂ S ι ρ) (h : P.dimension = 1)
    (u : PresentationComplement P → ℂ) :
    presentationComplementLine P h u = u (presentationLineCoordinateIndex P h) := by
  change Equiv.piCongrLeft (fun _ : Fin 1 => ℂ)
    (presentationComplementEquivFin P h) u (default : Fin 1) = _
  simp [Equiv.piCongrLeft_apply, presentationLineCoordinateIndex]

/-- The genuine regular section underlying the one-dimensional chart coordinate. -/
def presentationLineCoordinateSection (P : Algebra.SubmersivePresentation ℂ S ι ρ)
    (h : P.dimension = 1) : S :=
  P.val (presentationLineCoordinateIndex P.toPreSubmersivePresentation h).val

/-- Each complementary coordinate is evaluation of its actual presentation generator. -/
theorem presentationAffinePointChart_apply
    (P : Algebra.SubmersivePresentation ℂ S ι ρ) (x : S →ₐ[ℂ] ℂ)
    (q : AffineComplexPoint S) (i : PresentationComplement P.toPreSubmersivePresentation) :
    presentationAffinePointChart P x q i = q (P.val i.val) - x (P.val i.val) := by
  change presentationZeroLocusChart P x (presentationPointHomeomorph P.toPresentation q) i = _
  rw [presentationZeroLocusChart_apply]
  rfl

/-- The actual line chart is globally a regular-section evaluation minus its center value. -/
theorem presentationAffinePointLineChart_apply
    (P : Algebra.SubmersivePresentation ℂ S ι ρ) (x : S →ₐ[ℂ] ℂ)
    (h : P.dimension = 1) (q : AffineComplexPoint S) :
    presentationAffinePointLineChart P x h q =
      q (presentationLineCoordinateSection P h) - x (presentationLineCoordinateSection P h) := by
  change presentationComplementLine P.toPreSubmersivePresentation h
    (presentationAffinePointChart P x q) = _
  rw [presentationComplementLine_apply]
  exact presentationAffinePointChart_apply P x q _

end ArithCoh.Archimedean
