module

public import RequestProject.Archimedean.AffineChartCoordinate

/-!
# Analytic changes between actual charts of one affine complex algebra

The presentations, centers, and selected free generators may differ. The
transition is the actual open partial homeomorphism obtained by composing the
two charts. Its complex analyticity is derived from regular-section evaluation
of the first inverse chart and the proved forward coordinate of the second.
No analytic structure on the affine-point wrapper is assumed.
-/

@[expose] public section

noncomputable section

namespace ArithCoh.Archimedean

variable {S ι ρ κ τ : Type*} [CommRing S] [Algebra ℂ S]
variable [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ]
variable [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]
variable (P : Algebra.SubmersivePresentation ℂ S ι ρ)
  (Q : Algebra.SubmersivePresentation ℂ S κ τ)
  (x y : S →ₐ[ℂ] ℂ) (hP : P.dimension = 1) (hQ : Q.dimension = 1)

/-- The actual chart change, restricted by composition to its genuine overlap. -/
def presentationAffinePointLineTransition : OpenPartialHomeomorph ℂ ℂ :=
  (presentationAffinePointLineChart P x hP).symm.trans
    (presentationAffinePointLineChart Q y hQ)

theorem presentationAffinePointLineTransition_source :
    (presentationAffinePointLineTransition P Q x y hP hQ).source =
      (presentationAffinePointLineChart P x hP).target ∩
        (presentationAffinePointLineChart P x hP).symm ⁻¹'
          (presentationAffinePointLineChart Q y hQ).source :=
  OpenPartialHomeomorph.trans_source _ _

theorem presentationAffinePointLineTransition_target :
    (presentationAffinePointLineTransition P Q x y hP hQ).target =
      (presentationAffinePointLineChart Q y hQ).target ∩
        (presentationAffinePointLineChart Q y hQ).symm ⁻¹'
          (presentationAffinePointLineChart P x hP).source :=
  OpenPartialHomeomorph.trans_target _ _

theorem isOpen_presentationAffinePointLineTransition_source :
    IsOpen ((presentationAffinePointLineTransition P Q x y hP hQ).source) :=
  (presentationAffinePointLineTransition P Q x y hP hQ).open_source

theorem isOpen_presentationAffinePointLineTransition_target :
    IsOpen ((presentationAffinePointLineTransition P Q x y hP hQ).target) :=
  (presentationAffinePointLineTransition P Q x y hP hQ).open_target

/-- The transition formula uses an actual regular section of the same algebra. -/
theorem presentationAffinePointLineTransition_apply (z : ℂ) :
    presentationAffinePointLineTransition P Q x y hP hQ z =
      (presentationAffinePointLineChart P x hP).symm z
        (presentationLineCoordinateSection Q hQ) - y (presentationLineCoordinateSection Q hQ) :=
  presentationAffinePointLineChart_apply Q y hQ _

/-- Swapping the actual charts is exactly inversion of their transition. -/
theorem presentationAffinePointLineTransition_symm :
    (presentationAffinePointLineTransition P Q x y hP hQ).symm =
      presentationAffinePointLineTransition Q P y x hQ hP := rfl

/-- The total coordinate expression is analytic throughout the first chart's target. -/
theorem analyticOnNhd_presentationAffinePointLineChart_changeCoordinates :
    AnalyticOnNhd ℂ
      (fun z : ℂ => presentationAffinePointLineChart Q y hQ
        ((presentationAffinePointLineChart P x hP).symm z))
      (presentationAffinePointLineChart P x hP).target := by
  have h := (analyticOnNhd_presentationAffinePointLineChart_symm_eval P x hP
    (presentationLineCoordinateSection Q hQ)).sub
      (analyticOnNhd_const (v := y (presentationLineCoordinateSection Q hQ)))
  simpa only [presentationAffinePointLineChart_apply, Pi.sub_apply] using h

/-- Holomorphicity on the genuine open overlap follows from the derived coordinate expression. -/
theorem analyticOnNhd_presentationAffinePointLineTransition :
    AnalyticOnNhd ℂ (presentationAffinePointLineTransition P Q x y hP hQ)
      (presentationAffinePointLineTransition P Q x y hP hQ).source := by
  exact (analyticOnNhd_presentationAffinePointLineChart_changeCoordinates
    P Q x y hP hQ).mono (fun _ hz => hz.1)

/-- The inverse transition is analytic on the genuine open target. -/
theorem analyticOnNhd_presentationAffinePointLineTransition_symm :
    AnalyticOnNhd ℂ (presentationAffinePointLineTransition P Q x y hP hQ).symm
      (presentationAffinePointLineTransition P Q x y hP hQ).target := by
  exact (analyticOnNhd_presentationAffinePointLineChart_changeCoordinates
    Q P y x hQ hP).mono (fun _ hz => hz.1)

end ArithCoh.Archimedean
