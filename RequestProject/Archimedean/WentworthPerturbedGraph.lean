module

public import RequestProject.Archimedean.WentworthSmallPerturbation
public import RequestProject.Archimedean.WentworthFourierLpBridge

set_option autoImplicit false

/-!
# Wentworth: an arbitrary small bounded perturbation of the unbounded
# Fourier graph operator, with a constructed everywhere-defined inverse

Let D_t multiply the n-th coefficient by exp(n*t). Let K be an
ARBITRARY bounded real-linear endomorphism of genuine Mathlib ℓ² with
‖K‖<1. Define the mixed forward operator on its honest graph domain:

  E_(t,K)(f) = D_t((I+K)f)
  D(E_(t,K)) = { f ∈ ℓ² : D_t((I+K)f) ∈ ℓ² }.

The inverse is DERIVED:
  E_(t,K)^(-1)(g) = (I+K)^(-1)(B_t g),
where B_t is the already checked diagonal contraction.

No diagonal, finite-rank, symmetry, commutativity, or pre-existing
inverse hypothesis on K is required. The unit for I+K is produced
by the convergent operator Neumann series under the independently
verifiable smallness hypothesis ‖K‖<1.

This is an operator GRAPH perturbation theorem, not a derivation of
the geometric compact-surface harmonic boundary map. For a genuine
surface the Fourier form and bound of K must still be derived from
its actual Dirichlet-to-Neumann data.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPerturbedGraph

open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthSmallPerturbation

/-- The raw Fourier coefficients of the general boundedly perturbed
unbounded inward Fourier continuation. -/
def mixedForward (t : ℝ) (K : H →L[ℝ] H) (f : H) : ℕ → ℝ :=
  inward t (fun n => ((1 + K) f) n)

/-- The correctly restricted graph domain in actual ℓ². -/
def MixedDomain (t : ℝ) (K : H →L[ℝ] H) (f : H) : Prop :=
  SquareSummable (mixedForward t K f)

def MixedGraph (t : ℝ) (K : H →L[ℝ] H) :=
  {f : H // MixedDomain t K f}

/-- The explicit total inverse of the new graph-domain map. -/
def mixedBackward (t : ℝ) (ht : 0 ≤ t)
    (K : H →L[ℝ] H) (hK : ‖K‖ < 1) (g : H) : H :=
  perturbInverse K hK (outwardHilbert t ht g)

theorem mixedForward_backward (t : ℝ) (ht : 0 ≤ t)
    (K : H →L[ℝ] H) (hK : ‖K‖ < 1) (g : H) :
    mixedForward t K (mixedBackward t ht K hK g) = fun n => g n := by
  unfold mixedForward mixedBackward
  rw [show (1 + K) (perturbInverse K hK (outwardHilbert t ht g)) =
      outwardHilbert t ht g from perturb_solve K hK _]
  simpa only [outwardHilbert_apply] using
    inward_outward t (fun n => g n)

theorem mixedBackward_forward (t : ℝ) (ht : 0 ≤ t)
    (K : H →L[ℝ] H) (hK : ‖K‖ < 1) (f : H)
    (hf : MixedDomain t K f) :
    mixedBackward t ht K hK
      (⟨mixedForward t K f,
         (memℓp_two_iff_squareSummable _).2 hf⟩ : H) = f := by
  unfold mixedBackward mixedForward at *
  have hd :
      outwardHilbert t ht
        (⟨inward t (fun n => ((1 + K) f) n),
          (memℓp_two_iff_squareSummable _).2 hf⟩ : H) =
      (1 + K) f := by
    apply lp.ext
    funext n
    change outward t
      (inward t (fun j => ((1 + K) f) j)) n = ((1 + K) f) n
    rw [outward_inward]
  rw [hd]
  have h := congrArg (fun A : H →L[ℝ] H => A f) (perturb_right K hK)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] using h

theorem mixedBackward_mem_domain (t : ℝ) (ht : 0 ≤ t)
    (K : H →L[ℝ] H) (hK : ‖K‖ < 1) (g : H) :
    MixedDomain t K (mixedBackward t ht K hK g) := by
  unfold MixedDomain
  rw [mixedForward_backward t ht K hK g]
  exact hilbert_squareSummable g

/-- The first arbitrary-bounded-perturbation graph-domain equivalence,
with neither an assumed inverse nor a finite-block restriction. -/
def mixedGraphEquiv (t : ℝ) (ht : 0 ≤ t)
    (K : H →L[ℝ] H) (hK : ‖K‖ < 1) :
    MixedGraph t K ≃ H where
  toFun f :=
    ⟨mixedForward t K f.val,
      (memℓp_two_iff_squareSummable _).2 f.property⟩
  invFun g :=
    ⟨mixedBackward t ht K hK g,
      mixedBackward_mem_domain t ht K hK g⟩
  left_inv f := by
    apply Subtype.ext
    exact mixedBackward_forward t ht K hK f.val f.property
  right_inv g := by
    apply lp.ext
    funext n
    exact congrFun (mixedForward_backward t ht K hK g) n

/-- The full graph inverse has a quantitative bound:
an operator-theoretic result *deduced* from the smallness of K and
the already verified diagonal Fourier inverse contraction. -/
theorem mixedBackward_norm_le (t : ℝ) (ht : 0 ≤ t)
    (K : H →L[ℝ] H) (hK : ‖K‖ < 1) (g : H) :
    ‖mixedBackward t ht K hK g‖ ≤ ‖g‖ / (1 - ‖K‖) := by
  calc
    ‖mixedBackward t ht K hK g‖ ≤
        ‖outwardHilbert t ht g‖ / (1 - ‖K‖) :=
      perturb_inverse_bound K hK _
    _ ≤ ‖g‖ / (1 - ‖K‖) := by
      gcongr
      · exact (sub_pos.mpr hK).le
      · exact outwardHilbert_norm_le t ht g

/-- A graph-domain bound on every inverse output, without assuming
the desired estimate among the premises. -/
theorem mixedGraphEquiv_symm_norm_le (t : ℝ) (ht : 0 ≤ t)
    (K : H →L[ℝ] H) (hK : ‖K‖ < 1) (g : H) :
    ‖((mixedGraphEquiv t ht K hK).symm g).val‖ ≤
      ‖g‖ / (1 - ‖K‖) :=
  mixedBackward_norm_le t ht K hK g

end ArithCoh.Archimedean.WentworthPerturbedGraph

end
