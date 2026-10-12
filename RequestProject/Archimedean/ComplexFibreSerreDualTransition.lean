module

public import RequestProject.Archimedean.ComplexFibreComplementaryHolomorphicSections
public import RequestProject.Archimedean.ComplexFibreFrameCoordinateDerivatives

/-!
# Actual Serre-dual chart transition on the original arithmetic-curve complex fibre

The coefficient of ω ⊗ L⁻¹ in the original line-subordinate analytic charts
is the inverse of the original line transition, multiplied by the literal
holomorphic coordinate derivative. Neither the canonical line sheaf nor its
identification with the sheaf of these coefficients is postulated here.

This module proves that the *original* geometric factors satisfy a genuine
nonvanishing transition cocycle on actual chart intersections, and proves
that the previously constructed complementary sections obey this cocycle.
This is a necessary source-level geometric step toward the missing analytic
H⁰(ω ⊗ L⁻¹) identification in the GAGA/trace comparison.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance serreDualTransitionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The *genuine* Serre-dual coordinate multiplier: line-inverse coefficient
and derivative of the original overlap chart. Nothing is chosen afresh. -/
def complexFibreSerreDualTransition
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ :=
  (complexFibreLineFrameCoefficient C σ hSmooth L i j z)⁻¹ *
    deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) z

/-- On the actual chart domain, the Serre-dual coefficient is a unit.
Both factors are independently proved nonzero, not assumed. -/
theorem complexFibreSerreDualTransition_ne_zero
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreSerreDualTransition C σ hSmooth L i j z ≠ 0 := by
  unfold complexFibreSerreDualTransition
  exact mul_ne_zero
    (inv_ne_zero (complexFibreLineFrameCoefficient_ne_zero C σ hSmooth L i j z hz))
    (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth L i j hz)

/-- The genuine dualizing coefficient is holomorphic on every actual
chart overlap. Analyticity of the inverse frame coefficient and coordinate
derivative are inherited from the original nonvanishing analytic changes. -/
theorem complexFibreSerreDualTransition_analyticOnNhd
    (i j : ComplexFibreLineFrameChartIndex C σ L) :
    AnalyticOnNhd ℂ (complexFibreSerreDualTransition C σ hSmooth L i j)
      ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)).source := by
  intro z hz
  change AnalyticAt ℂ
    (fun w => (complexFibreLineFrameCoefficient C σ hSmooth L i j w)⁻¹ *
      deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) w) z
  have hg :=
    (complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i j) z hz
  have hd :=
    (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j).deriv z hz
  exact (hg.inv (complexFibreLineFrameCoefficient_ne_zero C σ hSmooth L i j z hz)).mul hd

/-- Self transition equals one on every original chart target. -/
theorem complexFibreSerreDualTransition_self
    (i : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    complexFibreSerreDualTransition C σ hSmooth L i i z = 1 := by
  unfold complexFibreSerreDualTransition
  rw [complexFibreLineFrameCoefficient_self C σ hSmooth L i z hz,
    complexFibreFrameTransition_deriv_self C σ hSmooth L i hz]
  simp

/-- The actual dual coefficient and its reversed-chart counterpart multiply
exactly to one. The analytic derivative has no hidden normalization. -/
theorem complexFibreSerreDualTransition_mul_reverse
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreSerreDualTransition C σ hSmooth L i j z *
      complexFibreSerreDualTransition C σ hSmooth L j i
        (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) = 1 := by
  have hg := complexFibreLineFrameCoefficient_mul_reverse_transport
    C σ hSmooth L i j z hz
  have hd := complexFibreFrameTransition_deriv_inverse_product
    C σ hSmooth L i j hz
  unfold complexFibreSerreDualTransition
  calc
    _ = (complexFibreLineFrameCoefficient C σ hSmooth L i j z *
          complexFibreLineFrameCoefficient C σ hSmooth L j i
            (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
              (complexFibreLineFrameChart C σ hSmooth L j)) z))⁻¹ *
        (deriv ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L i))
            (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
              (complexFibreLineFrameChart C σ hSmooth L j)) z) *
         deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
          rw [mul_inv_rev]
          ring
    _ = 1 := by rw [hg, hd]; simp

/-- Genuine triple-overlap cocycle for the analytified dualizing-line
coefficient. The proof combines actual algebraic frame change and actual
holomorphic chain rule, with no comparison isomorphism as hypothesis. -/
theorem complexFibreSerreDualTransition_cocycle
    (i j k : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hij : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source)
    (hik : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L k)).source) :
    complexFibreSerreDualTransition C σ hSmooth L i j z *
      complexFibreSerreDualTransition C σ hSmooth L j k
        (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) =
      complexFibreSerreDualTransition C σ hSmooth L i k z := by
  have hg := complexFibreLineFrameCoefficient_comp_transport
    C σ hSmooth L i j k z hij hik.2
  have hd := complexFibreFrameTransition_deriv_cocycle
    C σ hSmooth L i j k hij hik
  unfold complexFibreSerreDualTransition
  rw [← hg, hd]
  rw [mul_inv_rev]
  ring

/-- The existing complementary holomorphic sections transform by precisely
this proved Serre-dual transition: a coordinate equality on original charts,
not an abstract line-bundle identification or a new structure assumption. -/
theorem complexFibreComplementaryHolomorphicSection_serreDualTransition
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    t.val i z = complexFibreSerreDualTransition C σ hSmooth L i j z *
      t.val j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  have h := t.property.2.1 i j z hz
  unfold complexFibreSerreDualTransition
  calc
    t.val i z = (complexFibreLineFrameCoefficient C σ hSmooth L i j z)⁻¹ *
        t.val j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) *
          deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z := h
    _ = _ := by ring

/-- The actual cup/wedge coefficient is independent of the line frame.
The original (0,1)-form transforms by g times conjugate derivative;
the original Serre-dual holomorphic coefficient transforms by g⁻¹ times
the derivative. Their *product* therefore picks up exactly the real
Jacobian star(d) * d, with no free normalization scalar.

This is chartwise covariance of the actual would-be Serre trace integrand,
NOT yet equality of algebraic residue trace and analytic integral. -/
theorem complexFibreSerreWedgeCoefficient_transition
    (ω : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreOriginalFormCoefficient C σ hSmooth L ω i z * t.val i z =
      (complexFibreOriginalFormCoefficient C σ hSmooth L ω j
        (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) *
        t.val j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z)) *
          (star (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z) *
            deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
              (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)
  let g := complexFibreLineFrameCoefficient C σ hSmooth L i j z
  let d := deriv T z
  let a := complexFibreOriginalFormCoefficient C σ hSmooth L ω j (T z)
  let b := t.val j (T z)
  have ha : complexFibreOriginalFormCoefficient C σ hSmooth L ω i z =
      g * (a * star d) :=
    complexFibreOriginalFormCoefficient_transition C σ hSmooth L ω i j hz
  have ht : t.val i z = g⁻¹ * b * d := t.property.2.1 i j z hz
  have hg : g ≠ 0 :=
    complexFibreLineFrameCoefficient_ne_zero C σ hSmooth L i j z hz
  change complexFibreOriginalFormCoefficient C σ hSmooth L ω i z * t.val i z =
    (a * b) * (star d * d)
  rw [ha, ht]
  calc
    (g * (a * star d)) * (g⁻¹ * b * d) =
        (g * g⁻¹) * ((a * b) * (star d * d)) := by ring
    _ = (a * b) * (star d * d) := by rw [mul_inv_cancel₀ hg, one_mul]

end ArithCoh.Archimedean
