module

public import RequestProject.Jorgenson.ForwardOriginalEllipticAuxiliaryZetaCore
public import RequestProject.Jorgenson.ForwardOriginalSpinMellinRemainderAnalyticCore
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! The original pole-cleared raw and auxiliary zetas and their differentiability on the open preconnected half-plane Re(s)>-1. The auxiliary regular part is entire by its constructed theta WeakFEPair. The two algebraic pole-clearer identities retain only s != 1, without a Gamma-nonzero premise. -/

@[expose] public noncomputable section

open Complex Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus

/-- F is an entire function supplied by the actual theta
Poisson functional equation, not by analytic continuation
of a conjectural spectral special value. -/
theorem originalAreaOneCompletedMellin₀_differentiable
    (a b : ℝ) (hb : 0 < b) :
    Differentiable ℂ (originalAreaOneCompletedMellin₀ a b hb) :=
  (originalAreaOneThetaFEPair a b hb).differentiable_Λ₀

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
  field_simp [hsne] <;> ring

theorem originalAreaOnePoleCleared_eq
    (a b : ℝ) (hb : 0 < b) (s : ℂ) (hs : s ≠ 1) :
    originalAreaOnePoleCleared a b hb s =
      (s-1)*originalAreaOneRegularizedZeta a b hb s := by
  have hsne : 1-s ≠ 0 := sub_ne_zero.mpr hs.symm
  unfold originalAreaOnePoleCleared originalAreaOneRegularizedZeta
  field_simp [hsne] <;> ring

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
    DifferentiableAt.comp (𝕜 := ℂ)
      (f := fun z : ℂ => z + 1)
      (g := fun z : ℂ => (Complex.Gamma z)⁻¹) s
      (Complex.differentiable_one_div_Gamma (s+1))
      (show DifferentiableAt ℂ (fun z : ℂ => z + 1) s from
        differentiableAt_id.add_const (1 : ℂ))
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
    DifferentiableAt.comp (𝕜 := ℂ)
      (f := fun z : ℂ => z + 1)
      (g := fun z : ℂ => (Complex.Gamma z)⁻¹) s
      (Complex.differentiable_one_div_Gamma (s+1))
      (show DifferentiableAt ℂ (fun z : ℂ => z + 1) s from
        differentiableAt_id.add_const (1 : ℂ))
  simpa only [originalAreaOnePoleCleared,div_eq_mul_inv] using
    ((hC.mul hN).mul hG).differentiableWithinAt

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
  exact (hpow.mul (harea.differentiableAt
    (originalEllipticPoleClearDomain_isOpen.mem_nhds hs))).differentiableWithinAt

end ArithCoh.Jorgenson.ForwardElliptic
end
