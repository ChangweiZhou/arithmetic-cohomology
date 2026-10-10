module

public import RequestProject.Archimedean.WentworthFourierGreenForm
public import RequestProject.Archimedean.WentworthHarmonicQGraph

set_option autoImplicit false

/-!
# Wentworth's actual harmonic Fourier graph: all-time Green inverse

This connects the literal ODE-derived position from the accepted
WentworthHarmonicQProducer with the truly weighted ℓ² Green-form
construction and the algebraic Woodbury factor swap.

For every bounded Q on real ℓ² and every t>=0, *assuming only*
the correct exterior Green-positive quadratic form on
FormDomain={f | sum_n n f_n² converges}, the source's actual
normalization A_t=I+diag(k_t)Q acquires a two-sided bounded inverse.
The correctly restricted harmonic continuation graph then has an
everywhere-defined inverse, WITHOUT norm(Q)<2 or t*norm(Q)<1.

Do not confuse this model with the still-unconstructed exterior
Dirichlet-to-Neumann operator of a punctured Riemann surface, or
with its geometric analytic determinant, Green normalization, and
complex two-sided Fourier identification.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourierGreen

open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthHarmonicQ
open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthGreenWoodbury
open ContinuousLinearMap

/-- The Woodbury inverse made from the ACTUAL full ℓ² Green Lax-Milgram
equivalence, rather than the small-norm Neumann series. -/
def greenNormalizedInverse (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) :
    H →L[ℝ] H :=
  let S : H →L[ℝ] H := sqrtCLM t ht
  let E := sqrtGreenHilbertEquiv t ht Q hGreen
  1 - S * E.symm.toContinuousLinearMap * (S.adjoint.comp Q)

/-- Concrete identification: the Woodbury target I+S S† Q
is exactly I+K_t, with k_t derived from the literal radial ODE.
No commutation of the exterior Q and the Fourier multiplier. -/
theorem greenNormalized_target (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) :
    nonsymmetricPreconditioner (sqrtCLM t ht) Q =
      1 + harmonicK t ht Q := by
  change 1 + (sqrtCLM t ht).comp ((sqrtCLM t ht).adjoint.comp Q) =
    1 + (radialDiagonalCLM t ht).comp Q
  rw [sqrtCLM_self_adjoint t ht]
  rw [← ContinuousLinearMap.comp_assoc, sqrtCLM_comp_self t ht]

/-- The normalized actual harmonic operator has a bona fide two-sided
inverse on ALL lp² for every t>=0 under the weighted Green form. -/
theorem greenNormalizedInverse_two_sided (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) :
    (1 + harmonicK t ht Q) *
      greenNormalizedInverse t ht Q hGreen = 1 ∧
    greenNormalizedInverse t ht Q hGreen *
      (1 + harmonicK t ht Q) = 1 := by
  let S : H →L[ℝ] H := sqrtCLM t ht
  let E := sqrtGreenHilbertEquiv t ht Q hGreen
  let Y : H →L[ℝ] H := S.adjoint.comp Q
  let Z : H →L[ℝ] H := E.symm.toContinuousLinearMap
  have hU : 1 + Y * S = E.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    change x + S.adjoint (Q (S x)) = E x
    exact (sqrtGreenHilbertEquiv_apply t ht Q hGreen x).symm
  have hL : (1 + Y * S) * Z = 1 := by
    rw [hU]
    apply ContinuousLinearMap.ext
    intro x
    change E (E.symm x) = x
    exact E.apply_symm_apply x
  have hR : Z * (1 + Y * S) = 1 := by
    rw [hU]
    apply ContinuousLinearMap.ext
    intro x
    change E.symm (E x) = x
    exact E.symm_apply_apply x
  have h := woodbury_ring_identity S Y Z hL hR
  have hTarget : 1 + S * Y = 1 + harmonicK t ht Q := by
    change nonsymmetricPreconditioner (sqrtCLM t ht) Q =
      1 + harmonicK t ht Q
    exact greenNormalized_target t ht Q
  change (1 + harmonicK t ht Q) * (1 - S * Z * Y) = 1 ∧
    (1 - S * Z * Y) * (1 + harmonicK t ht Q) = 1
  rw [← hTarget]
  exact h

/-- All Fourier ℓ² outputs have an inverse of the original
normalized operator, without a smallness hypothesis. -/
theorem greenNormalized_inverse_right (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) (g : H) :
    (1 + harmonicK t ht Q) (greenNormalizedInverse t ht Q hGreen g) =
      g := by
  have h := (greenNormalizedInverse_two_sided t ht Q hGreen).1
  have hg := congrArg (fun T : H →L[ℝ] H => T g) h
  simpa only [ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] using hg

theorem greenNormalized_inverse_left (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) (f : H) :
    greenNormalizedInverse t ht Q hGreen
      ((1 + harmonicK t ht Q) f) = f := by
  have h := (greenNormalizedInverse_two_sided t ht Q hGreen).2
  have hf := congrArg (fun T : H →L[ℝ] H => T f) h
  simpa only [ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] using hf

/-- Actual inverse of the literal cosh/sinh harmonic continuation trace:
the inverse consists of the already checked *outward* contraction
followed by the newly built Woodbury normalized inverse. -/
def greenHarmonicInverse (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) (g : H) : H :=
  greenNormalizedInverse t ht Q hGreen (outwardHilbert t ht g)

/-- The literal harmonic position, not an arbitrary abstract graph
substitute, recovers ANY ℓ² output from this inverse. -/
theorem greenHarmonicPosition_inverse (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) (g : H) :
    (fun n : ℕ =>
      harmonicPosition Q (greenHarmonicInverse t ht Q hGreen g) n t) =
      fun n => g n := by
  have hA :
      (1 + harmonicK t ht Q) (greenHarmonicInverse t ht Q hGreen g) =
        outwardHilbert t ht g := by
    exact greenNormalized_inverse_right t ht Q hGreen (outwardHilbert t ht g)
  funext n
  rw [harmonicPosition_eq_graphForward Q
    (greenHarmonicInverse t ht Q hGreen g) n t ht]
  change inward t
    (fun j => ((1 + harmonicK t ht Q)
      (greenHarmonicInverse t ht Q hGreen g)) j) n = g n
  rw [hA]
  simpa only [outwardHilbert_apply] using
    congrFun (inward_outward t (fun j => g j)) n

/-- Every output preimage is in the honest weighted graph domain. -/
theorem greenHarmonicInverse_mem_domain (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) (g : H) :
    HarmonicDomain t Q (greenHarmonicInverse t ht Q hGreen g) := by
  unfold HarmonicDomain
  rw [greenHarmonicPosition_inverse t ht Q hGreen g]
  exact hilbert_squareSummable g

/-- On the *original* actual graph domain, the derived Woodbury inverse
also recovers the starting input, not merely one arbitrarily chosen
preimage. -/
theorem greenHarmonicInverse_position (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q)
    (f : H) (hf : HarmonicDomain t Q f) :
    greenHarmonicInverse t ht Q hGreen
      (⟨(fun n : ℕ => harmonicPosition Q f n t),
          (memℓp_two_iff_squareSummable _).2 hf⟩ : H) = f := by
  have heq :
      (fun n : ℕ => harmonicPosition Q f n t) =
        ArithCoh.Archimedean.WentworthPerturbedGraph.mixedForward
          t (harmonicK t ht Q) f := by
    funext n
    exact harmonicPosition_eq_graphForward Q f n t ht
  have hd :
      outwardHilbert t ht
        (⟨(fun n : ℕ => harmonicPosition Q f n t),
          (memℓp_two_iff_squareSummable _).2 hf⟩ : H) =
        (1 + harmonicK t ht Q) f := by
    apply lp.ext
    funext n
    change outward t (fun j => harmonicPosition Q f j t) n =
      ((1 + harmonicK t ht Q) f) n
    rw [heq]
    change outward t
      (inward t (fun j => ((1 + harmonicK t ht Q) f) j)) n =
        ((1 + harmonicK t ht Q) f) n
    rw [outward_inward]
  unfold greenHarmonicInverse
  rw [hd]
  exact greenNormalized_inverse_left t ht Q hGreen f

/-- End-to-end equivalence between the *literal* full harmonic graph
domain and all real ℓ² Fourier outputs, with no norm-Q smallness and
no truncation of positive frequencies. -/
def greenHarmonicGraphEquiv (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) :
    HarmonicGraph t Q ≃ H where
  toFun f :=
    ⟨(fun n : ℕ => harmonicPosition Q f.val n t),
      (memℓp_two_iff_squareSummable _).2 f.property⟩
  invFun g :=
    ⟨greenHarmonicInverse t ht Q hGreen g,
      greenHarmonicInverse_mem_domain t ht Q hGreen g⟩
  left_inv f := by
    apply Subtype.ext
    exact greenHarmonicInverse_position t ht Q hGreen f.val f.property
  right_inv g := by
    apply lp.ext
    funext n
    exact congrFun (greenHarmonicPosition_inverse t ht Q hGreen g) n

end ArithCoh.Archimedean.WentworthFourierGreen

end
