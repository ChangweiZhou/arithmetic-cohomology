module

public import RequestProject.Archimedean.WentworthGreenPreconditioner
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Wentworth §3: Hilbert-space Green coercivity and Lax-Milgram

The accepted finite Galerkin bridge, WentworthGreenPreconditioner,
proves invertibility of I+S²Q from Green positivity without assuming
a norm-small Q. This file removes the *finite-dimensional* hypothesis
for the symmetric conjugate, by constructing a coercive bounded
bilinear form and applying Mathlib's Lax-Milgram theorem.

Unlike a scalar or finite-dimensional model, H is any **complete real
inner-product space**. In the geometric Fourier application, N is an
unbounded frequency multiplier, so it must enter via its *quadratic
form domain*, not as a bounded everywhere-defined map. This file
models that input by two explicit valid quadratic-form estimates,
leaving the geometric PDE and genuine weighted Fourier form domain
for a later separate theorem.

No Dirichlet-to-Neumann map, surface regularity, BFK determinant,
or Riemann surface analytic theorem is claimed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthGreenHilbert

open InnerProductSpace ContinuousLinearMap

variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Symmetric conjugate of an arbitrary frequency-mixing bounded Q.
For a non-self-adjoint Q, the form is still coercive if Green positivity holds. -/
def symmetricConjugate (S Q : H →L[ℝ] H) : H →L[ℝ] H :=
  1 + S.adjoint.comp (Q.comp S)

/-- The actual Hilbert inner product of the conjugate is transported
through the adjoint, with no commutativity or symmetry assumption on Q. -/
theorem symmetricConjugate_quadratic (S Q : H →L[ℝ] H) (x : H) :
    ⟪symmetricConjugate S Q x, x⟫_ℝ =
      ‖x‖^2 + ⟪Q (S x), S x⟫_ℝ := by
  change ⟪x + S.adjoint (Q (S x)), x⟫_ℝ =
    ‖x‖^2 + ⟪Q (S x), S x⟫_ℝ
  rw [inner_add_left, S.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- A Hilbert-form version of Wentworth's Green positivity.
Here N is bounded, e.g. a finite spectral cutoff. For the actual full
Fourier multiplier, the hypotheses will have to be stated on the
unbounded quadratic-form domain instead. -/
theorem symmetricConjugate_half_coercive (N S Q : H →L[ℝ] H)
    (hGreen : ∀ y : H, 0 ≤ ⟪N y + Q y, y⟫_ℝ)
    (hFrequency : ∀ x : H,
      ⟪N (S x), S x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖^2)
    (x : H) :
    (1 / 2 : ℝ) * ‖x‖^2 ≤
      ⟪symmetricConjugate S Q x, x⟫_ℝ := by
  have hg : 0 ≤ ⟪N (S x), S x⟫_ℝ + ⟪Q (S x), S x⟫_ℝ := by
    simpa only [inner_add_left] using hGreen (S x)
  rw [symmetricConjugate_quadratic]
  linarith [hFrequency x]

/-- Continuous bilinear form induced by an arbitrary bounded linear
operator through the real Riesz map. -/
def hilbertForm (A : H →L[ℝ] H) : H →L[ℝ] H →L[ℝ] ℝ :=
  (innerSL ℝ).comp A

/-- The operator represented by the Riesz map of this form is exactly
the input A, not an unrelated operator assumed by Lax-Milgram. -/
theorem hilbertForm_representation (A : H →L[ℝ] H) (x : H) :
    InnerProductSpace.continuousLinearMapOfBilin (hilbertForm A) x = A x := by
  symm
  apply InnerProductSpace.unique_continuousLinearMapOfBilin (hilbertForm A)
  intro w
  rfl

/-- Coercivity with a concrete one-half constant supplies all conditions
for the already formalized Hilbert-space Lax-Milgram theorem. -/
theorem hilbertForm_isCoercive (A : H →L[ℝ] H)
    (hA : ∀ x : H, (1 / 2 : ℝ) * ‖x‖^2 ≤ ⟪A x, x⟫_ℝ) :
    IsCoercive (hilbertForm A) := by
  refine ⟨(1 / 2 : ℝ), by norm_num, ?_⟩
  intro x
  change (1 / 2 : ℝ) * ‖x‖ * ‖x‖ ≤ ⟪A x, x⟫_ℝ
  simpa only [pow_two, mul_assoc] using hA x

/-- The source Green form (and frequency half-bound) constructs a genuine
bounded everywhere-defined Hilbert-space linear equivalence. -/
noncomputable def greenHilbertEquiv (N S Q : H →L[ℝ] H)
    (hGreen : ∀ y : H, 0 ≤ ⟪N y + Q y, y⟫_ℝ)
    (hFrequency : ∀ x : H,
      ⟪N (S x), S x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖^2) :
    H ≃L[ℝ] H :=
  (hilbertForm_isCoercive (symmetricConjugate S Q)
    (symmetricConjugate_half_coercive N S Q hGreen hFrequency)).
      continuousLinearEquivOfBilin

/-- Lax-Milgram's equivalence is **the literal operator I+S† Q S**:
not merely an abstract isomorphism of the underlying Hilbert spaces. -/
theorem greenHilbertEquiv_apply (N S Q : H →L[ℝ] H)
    (hGreen : ∀ y : H, 0 ≤ ⟪N y + Q y, y⟫_ℝ)
    (hFrequency : ∀ x : H,
      ⟪N (S x), S x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖^2)
    (x : H) :
    greenHilbertEquiv N S Q hGreen hFrequency x =
      symmetricConjugate S Q x := by
  change InnerProductSpace.continuousLinearMapOfBilin
    (hilbertForm (symmetricConjugate S Q)) x =
      symmetricConjugate S Q x
  exact hilbertForm_representation _ _

/-- Hilbert surjectivity without a smallness condition on the perturbation:
this does not use finite rank-nullity or norm-Q<2. -/
theorem symmetricConjugate_surjective (N S Q : H →L[ℝ] H)
    (hGreen : ∀ y : H, 0 ≤ ⟪N y + Q y, y⟫_ℝ)
    (hFrequency : ∀ x : H,
      ⟪N (S x), S x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖^2) :
    Function.Surjective (symmetricConjugate S Q) := by
  intro y
  let E := greenHilbertEquiv N S Q hGreen hFrequency
  refine ⟨E.symm y, ?_⟩
  rw [← greenHilbertEquiv_apply N S Q hGreen hFrequency]
  exact E.apply_symm_apply y

/-- Injectivity of the same untruncated conjugate. -/
theorem symmetricConjugate_injective (N S Q : H →L[ℝ] H)
    (hGreen : ∀ y : H, 0 ≤ ⟪N y + Q y, y⟫_ℝ)
    (hFrequency : ∀ x : H,
      ⟪N (S x), S x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖x‖^2) :
    Function.Injective (symmetricConjugate S Q) := by
  intro x y hxy
  let E := greenHilbertEquiv N S Q hGreen hFrequency
  apply E.injective
  rw [greenHilbertEquiv_apply N S Q hGreen hFrequency,
    greenHilbertEquiv_apply N S Q hGreen hFrequency]
  exact hxy

end ArithCoh.Archimedean.WentworthGreenHilbert

end
