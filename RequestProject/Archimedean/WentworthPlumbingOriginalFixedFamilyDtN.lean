module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFixedCurveFamily
public import RequestProject.Archimedean.WentworthPlumbingTwoCapExactConstantKernel
public import RequestProject.Archimedean.WentworthPlumbingTwoCapOriginalSmoothWitness

set_option autoImplicit false

/-!
# The fixed original global cut family carries the ORIGINAL two-cap DtN normal

The previous producer now gives a single fixed pair of original
compact complex-curve fibres and, for each small noncentral
complex parameter t, their ACTUAL cut-and-sewn geometric
point carrier X_t^cut. The cut radius is canonically
  a(t)=log(sqrt(||t||)).
No new curve, chart, area density or outer auxiliary boundary
is chosen at each parameter.

The earlier two-cap closed DtN construction used original
complexified compact-exterior normal operators but did not
yet receive its radius/cap data from ONE FIXED GLOBAL FAMILY.
This file supplies that exact attachment:

For every admissible t define its ORIGINAL sewn boundary
normal from the SAME cut caps making up X_t^cut,
  N_t^scaled = Lambda_plus,a(t)
                   + S_t Lambda_minus,a(t) S_t,
with actual angular sewing S_t induced by z_plus*z_minus=t.

Then the established source-level one-cap and two-cap
geometric identities yield, on the genuine full signed
Fourier H¹ domain,
  N_t^scaled = 2|D| + Q_t,
with Q_t the ORIGINAL rank-one-summable geometric correction.
The error budget is explicitly expressed in the physical
radius sqrt(||t||) and FIXED auxiliary outer radii b_plus,b_minus:

  epsilon_plus(t) = sqrt(||t||)/exp(b_plus),
  epsilon_minus(t)= sqrt(||t||)/exp(b_minus).

No new abstract t-dependent normal, arbitrary Fourier symbol
or independent unitary is provided. The exact constant-kernel
result also specializes to this FIXED family whenever the
explicit two-cap mass bound is <2.

This is an attachment to the global CUT-AND-SEWN POINT CARRIERS,
not yet an identification with the physical Laplace boundary
jump of an actual proper holomorphic smoothing X_t, and
not yet a determinant theorem.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean.WentworthCircle

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

/-- At every actual small complex parameter t, the two
original cap DtN operators in the sewn boundary problem
are the EXACT original compact-curve cuts used to construct
the set-level global geometric fibre X_t^cut. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fibreScaledNormal
    (t : P.Parameter) (f : absDDomain) : WentworthCircle.H :=
  let pl := P.fibreData t.val t.property
  twoCapSewnScaledNormal σ pl.plus pl.minus t.val f

/-- Genuine two-cap original geometric bounded correction
of the SAME fixed original curves as the cut-and-sewn point
carrier; it is not an independently chosen perturbation. -/
noncomputable def OriginalFixedTwoCurvePlumbing.fibreQ
    (t : P.Parameter) : WentworthCircle.H →L[ℂ] WentworthCircle.H :=
  let pl := P.fibreData t.val t.property
  twoCapSewnQ σ pl.plus pl.minus t.val

/-- Exact Fourier H¹ equation for the original two-cap normal
produced from the FIXED original pair of compact complex curves,
at every nonzero point of the genuine complex plumbing disk. -/
theorem OriginalFixedTwoCurvePlumbing.fibreScaledNormal_action
    (t : P.Parameter) (f : absDDomain) :
    P.fibreScaledNormal t f =
      (2 : ℂ) • absD f + (P.fibreQ t) f.val :=
  let pl := P.fibreData t.val t.property
  twoCapSewnScaledNormal_action σ pl.plus pl.minus t.val f

/-- The physical Fourier ratio for the ORIGINAL positive
compact fibre is determined by the genuine balanced radius,
with its originally FIXED outer harmonic continuation cutoff. -/
theorem OriginalFixedTwoCurvePlumbing.positive_ratio_eq_physical
    (t : P.Parameter) :
    Real.exp (P.logRadius t.val - P.plus.b) =
      balancedRadius t.val / Real.exp P.plus.b := by
  rw [Real.exp_sub, P.exp_logRadius t.val t.property]

/-- The same physical radius is used on the ORIGINAL negative
compact fibre, with its own fixed outer cutoff b_minus. -/
theorem OriginalFixedTwoCurvePlumbing.negative_ratio_eq_physical
    (t : P.Parameter) :
    Real.exp (P.logRadius t.val - P.minus.b) =
      balancedRadius t.val / Real.exp P.minus.b := by
  rw [Real.exp_sub, P.exp_logRadius t.val t.property]

/-- The source-level geometric signed-rank-one bound for
the fixed original family, with no freely adjustable t
dependence. Both original compact-fibre contributions use
the same balanced physical radius. -/
theorem OriginalFixedTwoCurvePlumbing.fibreQ_norm_le
    (t : P.Parameter) :
    ‖P.fibreQ t‖ ≤
      twoCapOneSideMassBound
        (balancedRadius t.val / Real.exp P.plus.b) +
      twoCapOneSideMassBound
        (balancedRadius t.val / Real.exp P.minus.b) := by
  let pl := P.fibreData t.val t.property
  have hQ := twoCapSewnQ_norm_le σ pl.plus pl.minus t.val
  change ‖P.fibreQ t‖ ≤
    twoCapOneSideMassBound
      (Real.exp (P.logRadius t.val-P.plus.b)) +
    twoCapOneSideMassBound
      (Real.exp (P.logRadius t.val-P.minus.b)) at hQ
  rw [P.positive_ratio_eq_physical,
    P.negative_ratio_eq_physical] at hQ
  exact hQ

/-- For the ACTUAL fixed original curve-pair fibre at any
noncentral parameter with sufficiently small explicit
rank-one mass, there are no extra zero modes besides the
ORIGINAL common harmonic constant. The smallness condition
remains a quantitative bound on the constructed original
operators, NOT an invertibility axiom. -/
theorem OriginalFixedTwoCurvePlumbing.fibreScaledNormal_kernel_iff_constant
    (t : P.Parameter) (f : absDDomain)
    (hSmall :
      twoCapOneSideMassBound
        (balancedRadius t.val / Real.exp P.plus.b) +
      twoCapOneSideMassBound
        (balancedRadius t.val / Real.exp P.minus.b) < 2) :
    P.fibreScaledNormal t f = 0 ↔
      f.val = coeff f.val 0 • mode 0 := by
  let pl := P.fibreData t.val t.property
  have hSmall' :
      twoCapOneSideMassBound
        (Real.exp (P.logRadius t.val-P.plus.b)) +
      twoCapOneSideMassBound
        (Real.exp (P.logRadius t.val-P.minus.b)) < 2 := by
    rw [P.positive_ratio_eq_physical,
      P.negative_ratio_eq_physical]
    exact hSmall
  exact twoCapSewnScaledNormal_kernel_iff_physical_constant
    σ pl.plus pl.minus t.val f hSmall'

/-- The scaled original two-cap boundary normal from the
same actual fixed-curve family annihilates the one physical
constant at EVERY admissible t, independently of any smallness. -/
theorem OriginalFixedTwoCurvePlumbing.fibreScaledNormal_constant
    (t : P.Parameter) :
    P.fibreScaledNormal t ⟨mode 0, mode_mem_domain 0⟩ = 0 :=
  let pl := P.fibreData t.val t.property
  twoCapSewnScaledNormal_constant_zero σ pl.plus pl.minus t.val

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
