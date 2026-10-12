module

public import RequestProject.Jorgenson.ForwardEllipticAreaOneZetaDerivative
public import RequestProject.Jorgenson.ForwardSpinCoverDeterminantRatio
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Original scalar raw zeta versus constructed area-one theta continuation

The area-one zeta and the original raw spectral zeta were constructed
INDEPENDENTLY. An equality of their Dirichlet series on Re(s)>1
does not, by itself, identify their derivatives at s=0.

The proper noncircular analytic bridge uses POLE-CLEARED functions,
holomorphic throughout the simply connected half-plane Re(s)>-1:

  C_raw(s) = [(s-1)*(s*M_raw(s)-1) + s*b/(4*pi)]/Gamma(s+1)
  C_area(s) = (4*pi)^(-s) *
            [(s-1)*(s*F_area(s)-1)+s]/Gamma(s+1).

For every s!=1 these are respectively (s-1)*Z_raw(s) and
(s-1)*Z_area(s), despite their original zeta definitions assigning
an arbitrary finite value at the meromorphic pole s=1.

On Re(s)>1 the actual positive Fourier spectra and normalized
theta Mellin prove C_raw(s) = b^s*C_area(s). The complex
identity theorem on the OPEN CONVEX half-plane Re(s)>-1
then proves equality of the pole-cleared holomorphic continuations,
including a neighborhood of s=0. This identifies the original
RAW heat regularization with the area-one theta continuation.

Neither a prescribed determinant value nor an eta-valued metric
record is used as an assumption. No Lean compilation/CI; source
candidate only.
-/

@[expose] public noncomputable section

open Complex Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus

/-- The common connected domain where both original heat-Mellin
remainders are actually holomorphic; clearing the simple pole at
s=1 avoids deleting the point and disconnectedness concerns. -/
def originalEllipticPoleClearDomain : Set ℂ :=
  {s : ℂ | -1 < s.re}

theorem originalEllipticPoleClearDomain_isOpen :
    IsOpen originalEllipticPoleClearDomain :=
  isOpen_lt continuous_const Complex.continuous_re

theorem originalEllipticPoleClearDomain_isPreconnected :
    IsPreconnected originalEllipticPoleClearDomain := by
  have heq :
      originalEllipticPoleClearDomain =
        Complex.reLm ⁻¹' Ioi (-1 : ℝ) := by
    ext s
    rfl
  rw [heq]
  exact ((convex_Ioi (-1:ℝ)).linear_preimage
    (Complex.reLm)).isPreconnected

/-- Holomorphic pole-cleared actual RAW heat-zeta numerator.
All inputs are the genuine original Fourier heat Mellin remainder. -/
def originalRawScalarPoleCleared
    (a b : ℝ) (hb : 0 < b) (s : ℂ) : ℂ :=
  (((s-1)*(s*originalSpinMellinRemainder a b hb false false s-1)
    + s*(((b/(4*Real.pi) : ℝ) : ℂ)))) /
      Complex.Gamma (s+1)

/-- Holomorphic pole-cleared area-one numerator. The completed
theta regular part is ENTIRE by its original Poisson/FEPair source. -/
def originalAreaOnePoleCleared
    (a b : ℝ) (hb : 0 < b) (s : ℂ) : ℂ :=
  (4*(Real.pi : ℂ))^(-s) *
    ((s-1)*(s*originalAreaOneCompletedMellin₀ a b hb s-1)+s) /
      Complex.Gamma (s+1)

/-- Cancelling the genuine raw scalar simple pole is algebraically
valid on s!=1, with no identification at the singular point. -/
theorem originalRawScalarPoleCleared_eq
    (a b : ℝ) (hb : 0 < b) (s : ℂ) (hs : s ≠ 1) :
    originalRawScalarPoleCleared a b hb s =
      (s-1)*originalEllipticScalarZeta a b hb s := by
  have hsne : s-1 ≠ 0 := sub_ne_zero.mpr hs
  unfold originalRawScalarPoleCleared originalEllipticScalarZeta
  field_simp [hsne]
  ring

theorem originalAreaOnePoleCleared_eq
    (a b : ℝ) (hb : 0 < b) (s : ℂ) (hs : s ≠ 1) :
    originalAreaOnePoleCleared a b hb s =
      (s-1)*originalAreaOneRegularizedZeta a b hb s := by
  have hsne : 1-s ≠ 0 := sub_ne_zero.mpr hs.symm
  unfold originalAreaOnePoleCleared originalAreaOneRegularizedZeta
  field_simp [hsne]
  ring

/-- Actual raw pole-cleared Mellin is holomorphic on the FULL
half-plane Re(s)>-1, including s=1. Its raw heat remainder
was independently proved holomorphic on that half-plane. -/
theorem originalRawScalarPoleCleared_differentiableOn
    (a b : ℝ) (hb : 0 < b) :
    DifferentiableOn ℂ (originalRawScalarPoleCleared a b hb)
      originalEllipticPoleClearDomain := by
  intro s hs
  have hM : DifferentiableAt ℂ
      (originalSpinMellinRemainder a b hb false false) s :=
    originalSpinMellinRemainder_differentiableAt a b hb false false hs
  have hN : DifferentiableAt ℂ
      (fun z : ℂ =>
        (z-1)*(z*originalSpinMellinRemainder a b hb false false z-1)
        + z*(((b/(4*Real.pi) : ℝ) : ℂ))) s :=
    (((differentiableAt_id.sub_const 1).mul
      ((differentiableAt_id.mul hM).sub_const 1)).add
        (differentiableAt_id.mul_const _))
  have hG : DifferentiableAt ℂ
      (fun z : ℂ => (Complex.Gamma (z+1))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp
      (differentiableAt_id.add_const 1)) s
  simpa only [originalRawScalarPoleCleared,div_eq_mul_inv] using
    (hN.mul hG).differentiableWithinAt

/-- The original normalized theta pole-clearer is holomorphic
on the same domain (indeed, the formula is entire). -/
theorem originalAreaOnePoleCleared_differentiableOn
    (a b : ℝ) (hb : 0 < b) :
    DifferentiableOn ℂ (originalAreaOnePoleCleared a b hb)
      originalEllipticPoleClearDomain := by
  intro s hs
  have hF : DifferentiableAt ℂ
      (originalAreaOneCompletedMellin₀ a b hb) s :=
    (originalAreaOneCompletedMellin₀_differentiable a b hb) s
  have hC : DifferentiableAt ℂ
      (fun z : ℂ => (4*(Real.pi : ℂ))^(-z)) s := by
    have hp : (4*(Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact (differentiableAt_id.neg).const_cpow (Or.inl hp)
  have hN : DifferentiableAt ℂ
      (fun z : ℂ =>
        (z-1)*(z*originalAreaOneCompletedMellin₀ a b hb z-1)+z) s :=
    (((differentiableAt_id.sub_const 1).mul
      ((differentiableAt_id.mul hF).sub_const 1)).add
        differentiableAt_id)
  have hG : DifferentiableAt ℂ
      (fun z : ℂ => (Complex.Gamma (z+1))⁻¹) s :=
    (Complex.differentiable_one_div_Gamma.comp
      (differentiableAt_id.add_const 1)) s
  simpa only [originalAreaOnePoleCleared,div_eq_mul_inv] using
    ((hC.mul hN).mul hG).differentiableWithinAt

/-- Complex-positive real scaling identity, with NO unjustified
general complex logarithm product rule. Both real bases are >0:
  ((4*pi)/b)^(-s) = b^s*(4*pi)^(-s). -/
theorem originalEllipticRawAreaPowerScaling
    (b : ℝ) (hb : 0 < b) (s : ℂ) :
    (((4*Real.pi/b : ℝ) : ℂ)^(-s)) =
      ((b : ℂ)^s) * ((4*(Real.pi : ℂ))^(-s)) := by
  have h4 : (0 : ℝ) ≤ 4*Real.pi := by positivity
  have hden : (0 : ℝ) ≤ b := hb.le
  rw [Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg h4 hden (-s)]
  rw [Complex.cpow_neg,Complex.cpow_neg]
  have hbn : (b : ℂ)^s ≠ 0 :=
    (Complex.cpow_ne_zero_iff).mpr
      (Or.inl (Complex.ofReal_ne_zero.mpr hb.ne'))
  field_simp [hbn]
  ring

/-- Independently constructed RAW and AREA ONE zetas agree in their
common complex Dirichlet half-plane after TRUE metric scaling. -/
theorem originalScalarZeta_eq_areaOneZeta_onDirichlet
    (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalEllipticScalarZeta a b hb s =
      (b : ℂ)^s * originalAreaOneRegularizedZeta a b hb s := by
  have hs0 : s ≠ 0 := by
    intro hz
    rw [hz] at hs
    norm_num at hs
  rw [originalScalarZeta_eq_areaOneCompleted a b hb hs,
    originalAreaOneRegularizedZeta_eq_completed a b hb hs0,
    originalEllipticRawAreaPowerScaling b hb s]
  ring

/-- Pole-cleared equality over the entire *complex open set*
Re(s)>1, proved by the genuinely original positive Fourier
spectrum rather than an assumed analytic continuation. -/
theorem originalRawPoleCleared_eq_scaledArea_onDirichlet
    (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalRawScalarPoleCleared a b hb s =
      (b : ℂ)^s * originalAreaOnePoleCleared a b hb s := by
  have hs1 : s ≠ 1 := by
    intro he
    rw [he] at hs
    norm_num at hs
  rw [originalRawScalarPoleCleared_eq a b hb s hs1,
    originalAreaOnePoleCleared_eq a b hb s hs1,
    originalScalarZeta_eq_areaOneZeta_onDirichlet a b hb hs]
  ring

/-- Analyticity of the TRUE scaled area-one pole-clearer on the
original heat-remainder half-plane. The complex b^s factor is
holomorphic because b>0. -/
theorem originalScaledAreaPoleCleared_differentiableOn
    (a b : ℝ) (hb : 0 < b) :
    DifferentiableOn ℂ
      (fun s : ℂ => (b : ℂ)^s *
        originalAreaOnePoleCleared a b hb s)
      originalEllipticPoleClearDomain := by
  intro s hs
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (b : ℂ)^z) s :=
    differentiableAt_id.const_cpow (Or.inl hb0)
  have harea := (originalAreaOnePoleCleared_differentiableOn a b hb)
    s hs
  exact (hpow.mul harea.differentiableAt
    (originalEllipticPoleClearDomain_isOpen.mem_nhds hs)).differentiableWithinAt

/-- Identity theorem on the OPEN CONVEX half-plane Re(s)>-1.
The equality set includes an open neighborhood of s=2 (Re>1),
so the genuine pole-cleared holomorphic functions coincide on
the entire domain, particularly at and near zero.

No equality between raw and area zetas at s=0 has been assumed. -/
theorem originalRawPoleCleared_eq_scaledArea
    (a b : ℝ) (hb : 0 < b) {s : ℂ} (hs : -1 < s.re) :
    originalRawScalarPoleCleared a b hb s =
      (b : ℂ)^s * originalAreaOnePoleCleared a b hb s := by
  let U := originalEllipticPoleClearDomain
  have ho : IsOpen U := originalEllipticPoleClearDomain_isOpen
  have hc : IsPreconnected U :=
    originalEllipticPoleClearDomain_isPreconnected
  have hraw : AnalyticOnNhd ℂ (originalRawScalarPoleCleared a b hb) U :=
    (analyticOnNhd_iff_differentiableOn ho).mpr
      (originalRawScalarPoleCleared_differentiableOn a b hb)
  have harea : AnalyticOnNhd ℂ
      (fun z : ℂ => (b : ℂ)^z *
        originalAreaOnePoleCleared a b hb z) U :=
    (analyticOnNhd_iff_differentiableOn ho).mpr
      (originalScaledAreaPoleCleared_differentiableOn a b hb)
  have hpoint : (2 : ℂ) ∈ U := by
    norm_num [U,originalEllipticPoleClearDomain]
  have hnear :
      (originalRawScalarPoleCleared a b hb) =ᶠ[𝓝 (2:ℂ)]
      (fun z : ℂ => (b : ℂ)^z *
        originalAreaOnePoleCleared a b hb z) := by
    have hOpen : IsOpen {z : ℂ | 1 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hm : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    filter_upwards [hOpen.mem_nhds hm] with z hz
    exact originalRawPoleCleared_eq_scaledArea_onDirichlet
      a b hb hz
  exact (hraw.eqOn_of_preconnected_of_eventuallyEq
    harea hc hpoint hnear) hs

/-- On a genuine complex neighborhood of s=0, cancelling
s-1 identifies the ORIGINAL raw heat zeta with the
area-one theta zeta after metric scaling b^s. -/
theorem originalScalarZeta_eventuallyEq_scaledAreaAtZero
    (a b : ℝ) (hb : 0 < b) :
    (originalEllipticScalarZeta a b hb) =ᶠ[𝓝 (0:ℂ)]
      (fun s : ℂ => (b : ℂ)^s *
        originalAreaOneRegularizedZeta a b hb s) := by
  have hOpen : IsOpen {s : ℂ | -1 < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_ne_fun continuous_id continuous_const)
  have h0 : (0 : ℂ) ∈ {s : ℂ | -1 < s.re ∧ s ≠ 1} := by
    norm_num
  filter_upwards [hOpen.mem_nhds h0] with s hs
  have hEq := originalRawPoleCleared_eq_scaledArea a b hb hs.1
  rw [originalRawScalarPoleCleared_eq a b hb s hs.2,
    originalAreaOnePoleCleared_eq a b hb s hs.2] at hEq
  have hne : s-1 ≠ 0 := sub_ne_zero.mpr hs.2
  exact mul_left_cancel₀ hne (by
    calc
      (s-1)*originalEllipticScalarZeta a b hb s =
        (b:ℂ)^s*((s-1)*originalAreaOneRegularizedZeta a b hb s) :=
          hEq
      _ = (s-1)*((b:ℂ)^s*originalAreaOneRegularizedZeta a b hb s) := by ring)

end ArithCoh.Jorgenson.ForwardElliptic
