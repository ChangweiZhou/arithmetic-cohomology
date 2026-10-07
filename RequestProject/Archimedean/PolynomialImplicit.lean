module

public import RequestProject.Archimedean.PolynomialJacobian
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Local implicit solutions of actual presentation equations

The family below is the actual polynomial equation family
`(u,v) ↦ relations(z + u + coordinateInclusion P.map v)`.  Polynomial
analyticity proves its smoothness; the previously constructed derivative minor
and the actual algebraic unit Jacobian prove the implicit-function hypotheses.
The resulting function solves the equations locally and is smooth at zero.

Here `u` ranges over the full ambient coordinate space.  These parameters may
be redundant.  This is an implicit-equation family, not a chart of the zero
locus, a dimension claim, a global atlas, or an analytification theorem.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {R S ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra R ℂ]
variable [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

/-- The actual linear map `(u,v) ↦ u + coordinateInclusion P.map v`. -/
def presentationParameterLinear (P : Algebra.PreSubmersivePresentation R S ι σ) :
    ((ι → ℂ) × (σ → ℂ)) →L[ℂ] (ι → ℂ) :=
  ContinuousLinearMap.fst ℂ (ι → ℂ) (σ → ℂ) +
    (coordinateInclusion P.map).comp (ContinuousLinearMap.snd ℂ (ι → ℂ) (σ → ℂ))

@[simp]
theorem presentationParameterLinear_apply
    (P : Algebra.PreSubmersivePresentation R S ι σ) (uv : (ι → ℂ) × (σ → ℂ)) :
    presentationParameterLinear P uv = uv.1 + coordinateInclusion P.map uv.2 :=
  rfl

/-- Actual presentation equations in an affine family with a full, possibly
redundant ambient parameter `u` and selected variable parameter `v`. -/
def presentationEquationFamily (P : Algebra.PreSubmersivePresentation R S ι σ)
    (z : ι → ℂ) (uv : (ι → ℂ) × (σ → ℂ)) : σ → ℂ :=
  fun j => eval (z + presentationParameterLinear P uv) (presentationPolynomials P j)

@[simp]
theorem presentationEquationFamily_apply
    (P : Algebra.PreSubmersivePresentation R S ι σ) (z u : ι → ℂ) (v : σ → ℂ)
    (j : σ) :
    presentationEquationFamily P z (u, v) j =
      eval (z + u + coordinateInclusion P.map v) (presentationPolynomials P j) := by
  simp only [presentationEquationFamily, presentationParameterLinear_apply, add_assoc]

/-- The full family derivative obtained by the chain rule. -/
def presentationFamilyFDeriv (P : Algebra.PreSubmersivePresentation R S ι σ)
    (z : ι → ℂ) : ((ι → ℂ) × (σ → ℂ)) →L[ℂ] (σ → ℂ) :=
  (polynomialMapFDeriv (presentationPolynomials P) z).comp (presentationParameterLinear P)

/-- The full derivative is derived from polynomial evaluation and the affine
parameter map, rather than supplied as an implicit-function assumption. -/
theorem hasFDerivAt_presentationEquationFamily
    (P : Algebra.PreSubmersivePresentation R S ι σ) (z : ι → ℂ) :
    HasFDerivAt (presentationEquationFamily P z) (presentationFamilyFDeriv P z) 0 := by
  have h := ((presentationParameterLinear P).hasFDerivAt
    (x := (0 : (ι → ℂ) × (σ → ℂ)))).const_add z
  have hcomp := (hasFDerivAt_presentationEquations P
    (z + presentationParameterLinear P (0 : (ι → ℂ) × (σ → ℂ)))).comp
      (0 : (ι → ℂ) × (σ → ℂ)) h
  simpa only [map_zero, add_zero, Function.comp_def, presentationEquationFamily,
    presentationFamilyFDeriv] using hcomp

/-- Polynomial analyticity gives smoothness of the complete equation family. -/
theorem contDiff_presentationEquationFamily
    (P : Algebra.PreSubmersivePresentation R S ι σ) (z : ι → ℂ) :
    ContDiff ℂ ∞ (presentationEquationFamily P z) := by
  apply contDiff_pi.mpr
  intro j
  have hp : ContDiff ℂ ∞ (fun w : ι → ℂ => eval w (presentationPolynomials P j)) :=
    (AnalyticOnNhd.eval_mvPolynomial (presentationPolynomials P j)).contDiff
  exact hp.comp (contDiff_const.add (presentationParameterLinear P).contDiff)

/-- Restricting the full derivative to the `v` direction gives exactly the
accepted derivative minor, including its equation/variable index convention. -/
theorem presentationFamilyFDeriv_inr
    (P : Algebra.PreSubmersivePresentation R S ι σ) (z : ι → ℂ) :
    (presentationFamilyFDeriv P z).comp
        (ContinuousLinearMap.inr ℂ (ι → ℂ) (σ → ℂ)) =
      presentationDerivativeMinor P z := by
  ext v j
  change polynomialMapFDeriv (presentationPolynomials P) z
      ((0 : ι → ℂ) + coordinateInclusion P.map v) j =
    polynomialMapFDeriv (presentationPolynomials P) z (coordinateInclusion P.map v) j
  rw [zero_add]

/-- At a genuine complex algebra point, the affine family's base value is zero. -/
@[simp]
theorem presentationEquationFamily_zero
    (P : Algebra.PreSubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) :
    presentationEquationFamily P (presentationPoint P x) 0 = 0 := by
  ext j
  simpa only [presentationEquationFamily, map_zero, add_zero, Pi.zero_apply] using
    presentationPolynomials_vanish P x j

/-- A concrete implicit-function datum for actual submersive presentation
relations.  Its smoothness and invertible partial derivative are proved. -/
theorem isContDiffImplicitAt_presentationFamily
    (P : Algebra.SubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) :
    IsContDiffImplicitAt (𝕜 := ℂ) ∞
      (presentationEquationFamily P.toPreSubmersivePresentation
        (presentationPoint P.toPreSubmersivePresentation x))
      (presentationFamilyFDeriv P.toPreSubmersivePresentation
        (presentationPoint P.toPreSubmersivePresentation x)) 0 where
  hasFDerivAt := hasFDerivAt_presentationEquationFamily _ _
  contDiffAt := (contDiff_presentationEquationFamily _ _).contDiffAt
  bijective := by
    rw [presentationFamilyFDeriv_inr]
    exact presentationDerivativeMinor_bijective P x
  ne_zero := by simp

/-- The selected-variable correction obtained from the proved implicit-function
hypotheses.  No solution or smoothness assertion is supplied as input. -/
def presentationImplicitSolution
    (P : Algebra.SubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) :
    (ι → ℂ) → (σ → ℂ) :=
  (isContDiffImplicitAt_presentationFamily P x).implicitFunction

/-- The chosen implicit correction is smooth at zero. -/
theorem contDiffAt_presentationImplicitSolution
    (P : Algebra.SubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) :
    ContDiffAt ℂ ∞ (presentationImplicitSolution P x) 0 :=
  (isContDiffImplicitAt_presentationFamily P x).contDiffAt_implicitFunction

/-- The implicit correction has the required base value. -/
@[simp]
theorem presentationImplicitSolution_zero
    (P : Algebra.SubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) :
    presentationImplicitSolution P x 0 = 0 := by
  have h := (isContDiffImplicitAt_presentationFamily P x).eventually_implicitFunction_apply_eq
  exact h.self_of_nhds rfl

/-- The constructed implicit function solves the actual polynomial family on a
neighborhood of zero. -/
theorem presentationImplicitSolution_equation
    (P : Algebra.SubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) :
    ∀ᶠ u in 𝓝 (0 : ι → ℂ),
      presentationEquationFamily P.toPreSubmersivePresentation
        (presentationPoint P.toPreSubmersivePresentation x)
        (u, presentationImplicitSolution P x u) = 0 := by
  simpa only [presentationImplicitSolution, presentationEquationFamily_zero] using
    (isContDiffImplicitAt_presentationFamily P x).apply_implicitFunction

/-- The local solution statement written in the original evaluated relations. -/
theorem presentationImplicitSolution_solves_relations
    (P : Algebra.SubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) :
    ∀ᶠ u in 𝓝 (0 : ι → ℂ), ∀ j,
      eval (presentationPoint P.toPreSubmersivePresentation x + u +
          coordinateInclusion P.map (presentationImplicitSolution P x u))
        (presentationPolynomials P.toPreSubmersivePresentation j) = 0 := by
  apply (presentationImplicitSolution_equation P x).mono
  intro u hu j
  simpa only [presentationEquationFamily_apply, Pi.zero_apply] using congrFun hu j

/-- For fixed ambient parameter, nearby solutions have the same selected
coordinates.  This makes no injectivity claim for the redundant ambient parameters. -/
theorem presentationImplicitSolution_locally_unique
    (P : Algebra.SubmersivePresentation R S ι σ) (x : S →ₐ[R] ℂ) :
    ∀ᶠ uv in 𝓝 (0 : (ι → ℂ) × (σ → ℂ)),
      presentationEquationFamily P.toPreSubmersivePresentation
        (presentationPoint P.toPreSubmersivePresentation x) uv = 0 →
      presentationImplicitSolution P x uv.1 = uv.2 := by
  simpa only [presentationImplicitSolution, presentationEquationFamily_zero] using
    (isContDiffImplicitAt_presentationFamily P x).eventually_implicitFunction_apply_eq

end ArithCoh.Archimedean
