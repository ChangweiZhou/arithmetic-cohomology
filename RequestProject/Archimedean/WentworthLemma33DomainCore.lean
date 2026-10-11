module

public import RequestProject.Archimedean.WentworthFourierLpBridge

set_option autoImplicit false

/-!
# Wentworth Lemma 3.3: precise maximal graph domain (diagonal benchmark)

The outward Fourier contraction acts on all H = real lp²; inward harmonic
continuation is only defined on the preimage of H under its exponentially
growing Fourier multiplier. We construct the domain as a subtype of H, prove
that continuation is bijective onto H, and derive the SHARP lower bound.

This corrects the quantifier/domain issue in the paper's informal
"L² → L²" notation in the diagonal exterior-disk benchmark. It does not
assert that a general compact-surface Dirichlet-to-Neumann operator is
Fourier-diagonal or that its geometric boundary trace has been constructed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthLemma33

open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthHilbert

/-- The maximal real Fourier lp² domain on which inward continuation
has an lp² value. This is generally not all of H. -/
def CorrectDomain (t : ℝ) :=
  {f : H // InwardDomain t (fun n => f n)}

/-- Inward continuation is a TOTAL function on its correct graph domain;
it is NOT a total operator H → H. -/
def forward (t : ℝ) (f : CorrectDomain t) : H :=
  ⟨inward t (fun n => f.val n),
    (memℓp_two_iff_squareSummable _).2
      (show SquareSummable (inward t (fun n => f.val n)) from f.property)⟩

@[simp] theorem forward_apply (t : ℝ) (f : CorrectDomain t) (n : ℕ) :
    (forward t f) n = inward t (fun j => f.val j) n := rfl

/-- The bounded outward multiplier produces a member of the inward
operator's actual graph domain for every lp² output. -/
def backward (t : ℝ) (ht : 0 ≤ t) (g : H) : CorrectDomain t := by
  refine ⟨outwardHilbert t ht g, ?_⟩
  change SquareSummable (inward t (outward t (fun n => g n)))
  rw [inward_outward]
  exact hilbert_squareSummable g

@[simp] theorem backward_val (t : ℝ) (ht : 0 ≤ t) (g : H) :
    (backward t ht g).val = outwardHilbert t ht g := rfl

/-- The first of two inverse identities, proved on the genuine subtype. -/
theorem backward_forward (t : ℝ) (ht : 0 ≤ t) (f : CorrectDomain t) :
    backward t ht (forward t f) = f := by
  apply Subtype.ext
  apply lp.ext
  funext n
  change outward t (inward t (fun j => f.val j)) n = f.val n
  exact congrFun (outward_inward t (fun j => f.val j)) n

/-- The second inverse identity: every lp² output has a unique graph-domain
preimage. This does NOT extend the forward map to arbitrary lp² inputs. -/
theorem forward_backward (t : ℝ) (ht : 0 ≤ t) (g : H) :
    forward t (backward t ht g) = g := by
  apply lp.ext
  funext n
  change inward t (outward t (fun j => g j)) n = g n
  exact congrFun (inward_outward t (fun j => g j)) n

/-- Formally correct inverse interpretation of the unbounded continuation:
a bijection *from its domain*, not an everywhere-defined forward map. -/
def domainEquiv (t : ℝ) (ht : 0 ≤ t) : CorrectDomain t ≃ H where
  toFun := forward t
  invFun := backward t ht
  left_inv := backward_forward t ht
  right_inv := forward_backward t ht

/-- Corrected, sharp Lemma 3.3 for the diagonal Fourier benchmark:
the lower bound is stated ONLY for inputs in the maximal graph domain.
It follows from the genuine lp² contraction of the inverse. -/
theorem diagonal_lower_bound (t : ℝ) (ht : 0 ≤ t)
    (f : CorrectDomain t) : ‖f.val‖ ≤ ‖forward t f‖ := by
  have hrec : outwardHilbert t ht (forward t f) = f.val :=
    congrArg Subtype.val (backward_forward t ht f)
  rw [← hrec]
  exact outwardHilbert_norm_le t ht (forward t f)

/-- The inverse is everywhere-defined on lp² and has norm bound 1. -/
theorem inverse_contraction (t : ℝ) (ht : 0 ≤ t) (g : H) :
    ‖(backward t ht g).val‖ ≤ ‖g‖ :=
  outwardHilbert_norm_le t ht g

end ArithCoh.Archimedean.WentworthLemma33

end
