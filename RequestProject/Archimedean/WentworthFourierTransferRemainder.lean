module

public import RequestProject.Archimedean.WentworthFourierTransferOperator
public import RequestProject.Archimedean.WentworthFourierGreenUniformBound

set_option autoImplicit false

/-!
# Wentworth 2008 Proposition 3.5: an operator-level coefficient remainder

The accepted full Fourier Green-graph inverse is a genuine bounded
everywhere-defined map E_t⁻¹ : H → H, where
 E_t = D_t (I+diag(k_t) Q)
is the *literal* harmonic radial ODE transfer on its honest graph domain.
Here H is the positive-mode real ℓ² coefficient model.

We construct E_t⁻¹ as a continuous linear map and compose it with
the new ACTUAL continuous Fourier diagonal transfer symbol
 |V(U^-_ε)^-1|, rather than only multiplying two numerical bounds.

For t>=0, 0<=eps<1, an arbitrary bounded Q satisfying the explicit
Green-positive weighted quadratic form, the actual operator remainder
R_(eps,t,Q)=transferCLM eps ∘ harmonicInverseCLM t Q
satisfies
 ‖R_(eps,t,Q)‖ <= [2eps/(1-eps)^3]*(1+2‖Q‖).

The bound is independent of inward collar time t. It tends to zero
with eps and has NO smallness restriction on ‖Q‖.
This is an operator-NORM statement on ONE positive-frequency sector.
It is NOT a geometric DtN comparison, a trace-norm bound, or a
BFK/Quillen zeta-determinant continuity theorem.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourierTransferOperator

open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthFourierGreen
open ContinuousLinearMap

/-- Actual everywhere-defined outward Fourier contraction as an ℓ²
continuous linear operator, not merely a norm-bound function. -/
def outwardLinear (t : ℝ) (ht : 0 ≤ t) : H →ₗ[ℝ] H where
  toFun := outwardHilbert t ht
  map_add' := by
    intro f g
    apply lp.ext
    funext n
    simp only [outwardHilbert_apply, outward, lp.coeFn_add, Pi.add_apply]
    ring
  map_smul' := by
    intro a f
    apply lp.ext
    funext n
    simp only [outwardHilbert_apply, outward, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def outwardCLM (t : ℝ) (ht : 0 ≤ t) : H →L[ℝ] H :=
  (outwardLinear t ht).mkContinuous 1 (by
    intro g
    simpa using outwardHilbert_norm_le t ht g)

@[simp] theorem outwardCLM_apply (t : ℝ) (ht : 0 ≤ t)
    (g : H) (n : ℕ) :
    (outwardCLM t ht g) n = outward t (fun j => g j) n := rfl

theorem outwardCLM_opNorm_le_one (t : ℝ) (ht : 0 ≤ t) :
    ‖outwardCLM t ht‖ ≤ 1 := by
  apply (outwardCLM t ht).opNorm_le_bound (by norm_num)
  intro g
  simpa [outwardCLM, outwardLinear] using outwardHilbert_norm_le t ht g

/-- The previously proved harmonic inverse is a genuine CLM, namely the
Woodbury-normalized inverse after the outward Fourier contraction. -/
def harmonicInverseCLM (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) : H →L[ℝ] H :=
  (greenNormalizedInverse t ht Q hGreen).comp (outwardCLM t ht)

theorem harmonicInverseCLM_eq_actual (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) (g : H) :
    harmonicInverseCLM t ht Q hGreen g =
      greenHarmonicInverse t ht Q hGreen g := rfl

theorem harmonicInverseCLM_opNorm_le (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) :
    ‖harmonicInverseCLM t ht Q hGreen‖ ≤ 1 + 2 * ‖Q‖ := by
  have hB := outwardCLM_opNorm_le_one t ht
  have hA := greenNormalizedInverse_opNorm_le_uniform t ht Q hGreen
  calc
    ‖harmonicInverseCLM t ht Q hGreen‖ ≤
        ‖greenNormalizedInverse t ht Q hGreen‖ * ‖outwardCLM t ht‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖greenNormalizedInverse t ht Q hGreen‖ * 1 :=
      mul_le_mul_of_nonneg_left hB (norm_nonneg _)
    _ = ‖greenNormalizedInverse t ht Q hGreen‖ := mul_one _
    _ ≤ 1 + 2 * ‖Q‖ := hA

/-- A genuine operator-level Fourier transfer remainder (positive
singular-value diagonal on one sector), composed with the literal
harmonic Green inverse. -/
def transferRemainderCLM (eps t : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) :
    H →L[ℝ] H :=
  (transferCLM eps heps0 heps1).comp (harmonicInverseCLM t ht Q hGreen)

/-- The O(eps) operator-norm bound for an actual complete lp² map.
This upgrades scalar weight summability to a real bounded-operator
remainder without pretending to prove a trace-ideal or surface theorem. -/
theorem transferRemainder_opNorm_le (eps t : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) :
    ‖transferRemainderCLM eps t heps0 heps1 ht Q hGreen‖ ≤
      transferNormBound eps * (1 + 2 * ‖Q‖) := by
  have hD := transferCLM_opNorm_le eps heps0 heps1
  have hE := harmonicInverseCLM_opNorm_le t ht Q hGreen
  calc
    ‖transferRemainderCLM eps t heps0 heps1 ht Q hGreen‖ ≤
        ‖transferCLM eps heps0 heps1‖ *
          ‖harmonicInverseCLM t ht Q hGreen‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ transferNormBound eps * ‖harmonicInverseCLM t ht Q hGreen‖ :=
      mul_le_mul_of_nonneg_right hD (norm_nonneg _)
    _ ≤ transferNormBound eps * (1 + 2 * ‖Q‖) :=
      mul_le_mul_of_nonneg_left hE
        (transferNormBound_nonneg eps heps0 heps1)

/-- Same bound for every genuine harmonic inverse input, as an action
on vectors (not only the abstract operator norm). -/
theorem transferRemainder_norm_le (eps t : ℝ)
    (heps0 : 0 ≤ eps) (heps1 : eps < 1) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) (g : H) :
    ‖transferRemainderCLM eps t heps0 heps1 ht Q hGreen g‖ ≤
      (transferNormBound eps * (1 + 2 * ‖Q‖)) * ‖g‖ := by
  calc
    ‖transferRemainderCLM eps t heps0 heps1 ht Q hGreen g‖ ≤
        ‖transferRemainderCLM eps t heps0 heps1 ht Q hGreen‖ * ‖g‖ :=
      (transferRemainderCLM eps t heps0 heps1 ht Q hGreen).le_opNorm g
    _ ≤ (transferNormBound eps * (1 + 2 * ‖Q‖)) * ‖g‖ :=
      mul_le_mul_of_nonneg_right
        (transferRemainder_opNorm_le eps t heps0 heps1 ht Q hGreen)
        (norm_nonneg g)

end ArithCoh.Archimedean.WentworthFourierTransferOperator

end
