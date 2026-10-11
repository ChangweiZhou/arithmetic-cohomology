module

public import RequestProject.Archimedean.ComplexFibreSerreDualTransition
public import RequestProject.Archimedean.ComplexFibreChartComplexJacobian

/-!
# Change of original charts for the literal Serre wedge integral

The previous Serre work proves the exact transition of the ORIGINAL
L-valued (0,1)-coefficient times a complementary holomorphic coefficient:
their product transforms by star(T') * T'. The original complex-valued
Jacobian theorem proves the integral-image formula for that same genuine
partial analytic chart transition.

This module combines the two proven geometric maps, rather than supplying
a trace map, new metric, arbitrary GAGA equivalence, or compatibility square
as a hypothesis. An arbitrary RECEIVING-chart complex weight κ is retained:
it will later be applied to the actual partition-of-unity coefficients in
the global Čech/Dolbeault trace comparison.

The result does NOT yet prove global partition independence, identify the
analytified algebraic dualizing sheaf, or normalize the algebraic residue
trace by 2πi. Those are separate remaining geometric obligations.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance serreWedgeChangeVariablesPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The original oriented (0,1) wedge (1,0) coefficient, before multiplying
by any partition weight. No auxiliary Hermitian or area metric occurs. -/
def complexFibreSerreWedgeCoefficient
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ :=
  orientedCoefficient
    (wedgeOne
      (form01 (complexFibreOriginalFormCoefficient C σ hSmooth L α i z))
      (form10 (t.val i z)))

/-- The sign is the one already proved from the original positively oriented
real frame (1,i), not a new Serre trace convention. -/
theorem complexFibreSerreWedgeCoefficient_eq_twoI
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    complexFibreSerreWedgeCoefficient C σ hSmooth L α t i z =
      (2 * Complex.I) *
        (complexFibreOriginalFormCoefficient C σ hSmooth L α i z * t.val i z) :=
  complementary_wedge_coefficient _ _

/-- The oriented Serre wedge coefficient transforms by the *actual* real
Jacobian normSq(T'), because the inverse original L frame cancels exactly
and the remaining (0,1) and (1,0) coordinate factors multiply. -/
theorem complexFibreSerreWedgeCoefficient_transition
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreSerreWedgeCoefficient C σ hSmooth L α t i z =
      (Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) : ℂ) *
      complexFibreSerreWedgeCoefficient C σ hSmooth L α t j
        (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  rw [complexFibreSerreWedgeCoefficient_eq_twoI,
    complexFibreSerreWedgeCoefficient_eq_twoI]
  rw [complexFibreSerreWedgeCoefficient_transition C σ hSmooth L α t i j hz]
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def]
  ring

/-- Genuine complex-valued change-of-variables for the original Serre wedge
on an arbitrary measurable subset of the actual original chart overlap.
The receiving-chart weight κ is arbitrary; it is composed with the original
partial chart map before integration on the source chart.

There is NO postulated equality of integrals: the result consumes the
already-proved real-Jacobian integral-image theorem. -/
theorem complexFibreSerreWedgeIntegral_change_chart
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L)
    (s : Set ℂ) (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source)
    (κ : ℂ → ℂ) :
    (∫ z in s,
      κ (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) *
      complexFibreSerreWedgeCoefficient C σ hSmooth L α t i z) =
    ∫ z in ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) '' s,
      κ z * complexFibreSerreWedgeCoefficient C σ hSmooth L α t j z := by
  rw [complexFibreFrameTransition_complex_integral_image
    C σ hSmooth L i j s hs hsub]
  apply setIntegral_congr_fun hs
  intro z hz
  dsimp only
  rw [complexFibreSerreWedgeCoefficient_transition C σ hSmooth L α t i j (hsub hz)]
  ring

/-- In particular, the unweighted geometric integral has the same value
in the two original charts on the transported measurable subset. -/
theorem complexFibreSerreWedgeIntegral_change_chart_unweighted
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L)
    (s : Set ℂ) (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    (∫ z in s, complexFibreSerreWedgeCoefficient C σ hSmooth L α t i z) =
    ∫ z in ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) '' s,
      complexFibreSerreWedgeCoefficient C σ hSmooth L α t j z := by
  simpa only [one_mul] using
    (complexFibreSerreWedgeIntegral_change_chart C σ hSmooth L α t
      i j s hs hsub (fun _ => (1 : ℂ)))

end ArithCoh.Archimedean
