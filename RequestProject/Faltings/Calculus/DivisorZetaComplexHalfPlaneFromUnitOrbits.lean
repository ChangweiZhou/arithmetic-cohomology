module

public import RequestProject.Faltings.Calculus.DivisorZetaFixedClassFromUnitOrbits
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 p.421: COMPLEX right-half-plane of absolute convergence

The original source uses complex s. The existing
fixedClass_unitOrbitSeries_summable_of_Green established only the
REAL-parameter right half-plane, with the genuine number-field
unit orbits and Green/Epstein arithmetic majorant.

For the complex Dirichlet factor the exact norm is
  ‖Complex.exp(-(s : ℂ) * (r * λ : ℝ))‖
    = Real.exp(-(s.re * r) * λ).
Thus absolute convergence at complex s reduces to the previously
proved REAL series at s.re. This is a genuine theorem, not an
assumption of complex convergence.

The scalar Green height λ is independently shown well-defined
on unit orbits via local metric covariance/product formula.
We reuse that source-level producer as well.

IMPORTANT: Theorem 8's fixed-class MEROMORPHIC CONTINUATION
AND POSITIVE POLE (register Z07) are not proved by this
right-half-plane statement. They need additional analytic input
(Poisson/Mellin/adelic class-unit quotient).
This module is WIP and must be checked under pinned Lean.
-/

set_option autoImplicit false
noncomputable section

open NumberField
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- Complex absolute convergence follows from the exact
exponential-modulus identity and a SUMMABLE real majorant.
The conclusion itself is NOT an assumption. -/
theorem arithmeticDivisorComplexExp_summable_of_real
    {α : Type*}
    (lambda : α → ℝ) (r : ℝ) (s : ℂ)
    (hReal : Summable (fun x : α =>
      Real.exp (-(s.re * r) * lambda x))) :
    Summable (fun x : α =>
      Complex.exp (-(s * ((r * lambda x : ℝ) : ℂ)))) := by
  have hModulus (x : α) :
      ‖Complex.exp (-(s * ((r * lambda x : ℝ) : ℂ)))‖ =
        Real.exp (-(s.re * r) * lambda x) := by
    simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    congr 1
    ring
  apply Summable.of_norm
  have hFun :
      (fun x : α =>
        ‖Complex.exp (-(s * ((r * lambda x : ℝ) : ℂ)))‖) =
      (fun x : α => Real.exp (-(s.re * r) * lambda x)) :=
    funext hModulus
  rw [hFun]
  exact hReal

variable {K : Type*} [Field K] [NumberField K]
variable {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
  (L : Submodule ℤ V) [DiscreteTopology L]
  [Module (𝓞 K) L]

/-- Source-faithful p.421 fixed-class complex absolute-convergence
endpoint on genuine integral-unit orbits, under the explicitly
geometric identification of the original H⁰-section lattice,
its analytic L² norm and Green local scalar covariance.

We derive the COMPLEX conclusion by invoking the earlier proof
at s.re; no new complex zeta convergence or residue is assumed. -/
theorem fixedClass_unitOrbitSeries_complex_summable_of_Green
    (localL2Log logGreenMean :
      {f : L // f ≠ 0} → InfinitePlace K → ℝ)
    (d B r : ℝ) (s : ℂ)
    (fieldDegree sectionDim : ℕ)
    (hr : 0 < r) (hField : 0 < fieldDegree)
    (hFieldDegree : fieldDegree = Module.finrank ℚ K)
    (hRank : Module.finrank ℤ L = sectionDim * fieldDegree)
    (hs : (sectionDim : ℝ) / r < s.re)
    (hGreen : ∀ (f : {f : L // f ≠ 0})
      (w : InfinitePlace K),
      localL2Log f w ≤ logGreenMean f w + d*B)
    (hLocalScale : ∀ (u : (𝓞 K)ˣ)
      (f : {f : L // f ≠ 0}) (w : InfinitePlace K),
      localL2Log (u • f) w =
        localL2Log f w + Real.log (w (u : K)))
    (hGreenScale : ∀ (u : (𝓞 K)ˣ)
      (f : {f : L // f ≠ 0}) (w : InfinitePlace K),
      logGreenMean (u • f) w =
        logGreenMean f w + Real.log (w (u : K)))
    (hNorm : ∀ f : {f : L // f ≠ 0},
      arithmeticWeightedL2Square localL2Log f /
          (Module.finrank ℚ K : ℝ) = ‖f.val‖^2) :
    (∀ f : {f : L // f ≠ 0},
      weightedInfiniteLogMass K
        (logGreenMean (arithmeticSectionOrbitRep
          (Quotient.mk'' f :
            arithmeticSectionUnitOrbits (K := K) (M := L)))) =
      weightedInfiniteLogMass K (logGreenMean f)) ∧
    Summable (fun q : arithmeticSectionUnitOrbits
      (K := K) (M := L) =>
      Complex.exp (-(s * ((r *
        weightedInfiniteLogMass K
          (logGreenMean (arithmeticSectionOrbitRep q)) : ℝ) : ℂ)))) := by
  have hReal := fixedClass_unitOrbitSeries_summable_of_Green
    L localL2Log logGreenMean d B s.re r
    fieldDegree sectionDim
    hr hField hFieldDegree hRank hs
    hGreen hLocalScale hGreenScale hNorm
  refine ⟨hReal.1, ?_⟩
  exact arithmeticDivisorComplexExp_summable_of_real
    (fun q : arithmeticSectionUnitOrbits (K := K) (M := L) =>
      weightedInfiniteLogMass K
        (logGreenMean (arithmeticSectionOrbitRep q)))
    r s hReal.2.1

end ArithCoh.Faltings.Calculus
