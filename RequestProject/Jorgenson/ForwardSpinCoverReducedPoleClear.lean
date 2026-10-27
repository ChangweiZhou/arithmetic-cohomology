module

public import RequestProject.Jorgenson.ForwardSpinCoverReducedDirichlet
public import RequestProject.Jorgenson.ForwardEllipticPoleClearedContinuation
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Genuine cover-scalar zeta analytic continuation by pole clearance

This is the necessary step missing between the ORIGINAL x/y/diagonal
cover spectral Dirichlet identity (Re(s)>1) and a zeta derivative
at zero.

For each actual cover the complex heat-Mellin continuation is
constructed independently (not defined from the target eta value).
The literal cover heat coefficient is 2*b/(4*pi*t) and it has one
zero mode. Clear the possible pole at s=1:

 C_cover(s) = [(s-1)*(s*M_cover(s)-1)+s*2*b/(4*pi)]/Gamma(s+1).

This is holomorphic on Re(s)>-1, including at s=1, from the
independently proved covering heat remainder. For s!=1,
 C_cover(s)=(s-1)*Z_cover(s).

The previous source proves Z_cover(s)=L²^s Z_raw,reduced(s) on Re(s)>1
from the original Fourier eigenvalues and TRUE integral index parity.
The J08 source already constructs the corresponding holomorphic
pole-clearer C_raw,reduced on the same connected half-plane.
The complex identity theorem then gives

   C_cover(s)=L²^s C_raw,reduced(s), Re(s)>-1,

and hence Z_cover(s)=L²^s Z_raw,reduced(s) near s=0.
NO determinant, spin constant or analytic continuation equality
is installed as an unproved hypothesis.

SOURCE-LEVEL LEAN CANDIDATE. No Lean compilation/Lake/CI.
-/

@[expose] public noncomputable section

open Complex Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus

/-- Genuine original cover zeta, pole-cleared using the cover's
OWN literal heat-remainder Mellin and the two-sheeted heat coefficient. -/
def originalCoverPoleCleared
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : ℂ) : ℂ :=
  ((s-1)*(s*originalCoverMellinRemainder c a b hb s - 1) +
    s*(((2*b/(4*Real.pi) : ℝ) : ℂ))) /
      Complex.Gamma (s+1)

/-- The actual original cover zeta is recovered away from s=1;
the pole-clearer itself remains well-defined at the pole. -/
theorem originalCoverPoleCleared_eq
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : ℂ) (hs : s ≠ 1) :
    originalCoverPoleCleared c a b hb s =
      (s-1)*originalEllipticCoverZeta c a b hb s := by
  have hsne : s-1 ≠ 0 := sub_ne_zero.mpr hs
  unfold originalCoverPoleCleared originalEllipticCoverZeta
  field_simp [hsne]
  ring

/-- Holomorphicity is derived from the ORIGINAL covering
heat-Mellin remainder and reciprocal Gamma, for all Re(s)>-1. -/
theorem originalCoverPoleCleared_differentiableOn
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    DifferentiableOn ℂ (originalCoverPoleCleared c a b hb)
      originalEllipticPoleClearDomain := by
  intro s hs
  have hM : DifferentiableAt ℂ
      (originalCoverMellinRemainder c a b hb) s :=
    originalCoverMellinRemainder_differentiableAt c a b hb hs
  have hN : DifferentiableAt ℂ
      (fun z : ℂ =>
        (z-1)*(z*originalCoverMellinRemainder c a b hb z-1) +
          z*(((2*b/(4*Real.pi) : ℝ) : ℂ))) s :=
    (((differentiableAt_id.sub_const 1).mul
      ((differentiableAt_id.mul hM).sub_const 1)).add
        (differentiableAt_id.mul_const _))
  have hG : DifferentiableAt ℂ
      (fun z : ℂ => (Complex.Gamma (z+1))⁻¹) s := by
    have h1 := (Complex.differentiable_one_div_Gamma (s + 1)).comp s
      ((differentiableAt_id (x := s)).add_const (1 : ℂ))
    simpa [Function.comp_def, one_div] using h1
  simpa only [originalCoverPoleCleared,div_eq_mul_inv] using
    (hN.mul hG).differentiableWithinAt

/-- The ACTUAL reduced raw scalar zeta pole-clearer, multiplied
by the positive-real primitive-length power, is holomorphic on
the same connected open half-plane. -/
theorem originalReducedScalarPoleCleared_scaled_differentiableOn
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    DifferentiableOn ℂ
      (fun s : ℂ =>
        ((originalCoverLengthSquare c : ℝ) : ℂ)^s *
          originalRawScalarPoleCleared
            (originalCoverReducedA c a) (originalCoverReducedB c b)
            (originalCoverReducedB_pos c b hb) s)
      originalEllipticPoleClearDomain := by
  intro s hs
  have hL : ((originalCoverLengthSquare c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (originalCoverLengthSquare_pos c))
  have hpow : DifferentiableAt ℂ
      (fun z : ℂ =>
        ((originalCoverLengthSquare c : ℝ) : ℂ)^z) s :=
    differentiableAt_id.const_cpow (Or.inl hL)
  have hbase := (originalRawScalarPoleCleared_differentiableOn
    (originalCoverReducedA c a) (originalCoverReducedB c b)
    (originalCoverReducedB_pos c b hb)) s hs
  have hbaseAt := hbase.differentiableAt
    (originalEllipticPoleClearDomain_isOpen.mem_nhds hs)
  exact (hpow.mul hbaseAt).differentiableWithinAt

/-- Equality on an OPEN COMPLEX half-plane from the independently
constructed cover and reduced scalar Fourier-Dirichlet series. -/
theorem originalCoverPoleCleared_eq_scaledReduced_onDirichlet
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : 1 < s.re) :
    originalCoverPoleCleared c a b hb s =
      ((originalCoverLengthSquare c : ℝ) : ℂ)^s *
        originalRawScalarPoleCleared
          (originalCoverReducedA c a) (originalCoverReducedB c b)
          (originalCoverReducedB_pos c b hb) s := by
  have hsne : s ≠ 1 := by
    intro he
    rw [he] at hs
    norm_num at hs
  rw [originalCoverPoleCleared_eq c a b hb s hsne,
    originalRawScalarPoleCleared_eq
      (originalCoverReducedA c a) (originalCoverReducedB c b)
      (originalCoverReducedB_pos c b hb) s hsne,
    originalEllipticCoverZeta_eq_reducedScalar_onDirichlet
      c a b hb hs]
  ring

/-- By the complex identity theorem, the ORIGINAL cover pole-clearer
and the correctly scaled reduced scalar pole-clearer agree throughout
the genuine connected holomorphic domain Re(s)>-1. -/
theorem originalCoverPoleCleared_eq_scaledReduced
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    {s : ℂ} (hs : -1 < s.re) :
    originalCoverPoleCleared c a b hb s =
      ((originalCoverLengthSquare c : ℝ) : ℂ)^s *
        originalRawScalarPoleCleared
          (originalCoverReducedA c a) (originalCoverReducedB c b)
          (originalCoverReducedB_pos c b hb) s := by
  let U := originalEllipticPoleClearDomain
  have ho : IsOpen U := originalEllipticPoleClearDomain_isOpen
  have hc : IsPreconnected U :=
    originalEllipticPoleClearDomain_isPreconnected
  have hcover : AnalyticOnNhd ℂ (originalCoverPoleCleared c a b hb) U :=
    (analyticOnNhd_iff_differentiableOn ho).mpr
      (originalCoverPoleCleared_differentiableOn c a b hb)
  have hscalar : AnalyticOnNhd ℂ
      (fun z : ℂ => ((originalCoverLengthSquare c : ℝ) : ℂ)^z *
        originalRawScalarPoleCleared
          (originalCoverReducedA c a) (originalCoverReducedB c b)
          (originalCoverReducedB_pos c b hb) z) U :=
    (analyticOnNhd_iff_differentiableOn ho).mpr
      (originalReducedScalarPoleCleared_scaled_differentiableOn
        c a b hb)
  have hpoint : (2 : ℂ) ∈ U := by
    norm_num [U,originalEllipticPoleClearDomain]
  have hevent :
      (originalCoverPoleCleared c a b hb) =ᶠ[𝓝 (2:ℂ)]
      (fun z : ℂ => ((originalCoverLengthSquare c : ℝ) : ℂ)^z *
        originalRawScalarPoleCleared
          (originalCoverReducedA c a) (originalCoverReducedB c b)
          (originalCoverReducedB_pos c b hb) z) := by
    have hOpen : IsOpen {z : ℂ | 1 < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    filter_upwards [hOpen.mem_nhds hmem] with z hz
    exact originalCoverPoleCleared_eq_scaledReduced_onDirichlet
      c a b hb hz
  exact (hcover.eqOn_of_preconnected_of_eventuallyEq
    hscalar hc hpoint hevent) hs

/-- The original, independently heat-regularized cover zeta equals
the correctly metric-scaled reduced scalar zeta on an ACTUAL
complex neighborhood of zero, so derivative transport is valid. -/
theorem originalCoverZeta_eventuallyEq_scaledReducedAtZero
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalEllipticCoverZeta c a b hb) =ᶠ[𝓝 (0:ℂ)]
      (fun s : ℂ =>
        ((originalCoverLengthSquare c : ℝ) : ℂ)^s *
          originalEllipticScalarZeta
            (originalCoverReducedA c a) (originalCoverReducedB c b)
            (originalCoverReducedB_pos c b hb) s) := by
  have hOpen : IsOpen {s : ℂ | -1 < s.re ∧ s ≠ 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_ne_fun continuous_id continuous_const)
  have hmem : (0 : ℂ) ∈ {s : ℂ | -1 < s.re ∧ s ≠ 1} := by
    norm_num
  filter_upwards [hOpen.mem_nhds hmem] with s hs
  have hEq := originalCoverPoleCleared_eq_scaledReduced
    c a b hb hs.1
  rw [originalCoverPoleCleared_eq c a b hb s hs.2,
    originalRawScalarPoleCleared_eq
      (originalCoverReducedA c a) (originalCoverReducedB c b)
      (originalCoverReducedB_pos c b hb) s hs.2] at hEq
  have hne : s-1 ≠ 0 := sub_ne_zero.mpr hs.2
  exact mul_left_cancel₀ hne (by
    calc
      (s-1)*originalEllipticCoverZeta c a b hb s =
          ((originalCoverLengthSquare c : ℝ) : ℂ)^s *
            ((s-1)*originalEllipticScalarZeta
              (originalCoverReducedA c a) (originalCoverReducedB c b)
              (originalCoverReducedB_pos c b hb) s) := hEq
      _ = (s-1)*(((originalCoverLengthSquare c : ℝ) : ℂ)^s *
            originalEllipticScalarZeta
              (originalCoverReducedA c a) (originalCoverReducedB c b)
              (originalCoverReducedB_pos c b hb) s) := by ring)

end ArithCoh.Jorgenson.ForwardElliptic
