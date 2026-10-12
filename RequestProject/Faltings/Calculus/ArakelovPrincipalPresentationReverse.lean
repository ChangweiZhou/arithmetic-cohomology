import RequestProject.Faltings.Calculus.ArakelovPairingReverse

/-!
# Faltings 1984 §2: conditional principal-presentation invariance

The arithmetic pairing's left additivity and the independently proved
number-field product formula imply invariance under FINITELY MANY
successive base-principal modifications. This module does not assume
a quotient-line presentation isometry or the desired invariance.

For arbitrary geometric principal functions in K(X)^× one must still
construct valuation divisors, their restrictions to geometric sections,
residue-field extensions and the local finite/Green trace laws. This
module is deliberately scoped to nonzero base scalar modifications,
which are an actual, but restricted, case of the §2 principal relation.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]
variable {Prime : Type*}

private abbrev Div (K : Type*) [Field K] [NumberField K] (Prime : Type*) :=
  FormalArakelovDivisor Prime (NumberField.InfinitePlace K)

theorem arakelovPairingReverse_zero_left
    (kernel : Prime → Prime → ℝ) (degree : Prime → ℝ)
    (E : Div K Prime) :
    arakelovPairingReverse kernel degree 0 E = 0 := by
  simp [arakelovPairingReverse, finiteKernelPair, finiteGenericDegree, infiniteFibreMass]

/-- All finite sums of individually orthogonal principal modifications
remain orthogonal. There is no additional "principal subgroup is in
the radical" assumption. -/
theorem arakelovPairingReverse_finite_principal_sum_zero
    (kernel : Prime → Prime → ℝ) (degree : Prime → ℝ)
    (E : Div K Prime) (L : List (Div K Prime))
    (hEach : ∀ p ∈ L, arakelovPairingReverse kernel degree p E = 0) :
    arakelovPairingReverse kernel degree L.sum E = 0 := by
  induction L with
  | nil =>
      simpa only [List.sum_nil] using
        arakelovPairingReverse_zero_left kernel degree E
  | cons p ps ih =>
      have hp : arakelovPairingReverse kernel degree p E = 0 :=
        hEach p (by simp)
      have hTail : ∀ q ∈ ps, arakelovPairingReverse kernel degree q E = 0 := by
        intro q hq
        exact hEach q (by simp [hq])
      rw [List.sum_cons, arakelovPairingReverse_add_left, hp, ih hTail, add_zero]

/-- A finite chain of original BASE principal changes does not modify
the arithmetic intersection. The actual finite and infinite local
evaluation formulas are hypotheses for each nonzero base scalar;
the principal orthogonality of their total combination is derived. -/
theorem arakelovPairingReverse_base_principal_presentation
    (kernel : Prime → Prime → ℝ) (degree : Prime → ℝ)
    (principal : K → Div K Prime)
    (scalars : List K)
    (hNonzero : ∀ x ∈ scalars, x ≠ 0)
    (D E : Div K Prime)
    (hPrincipalDegree : ∀ x ∈ scalars,
      finiteGenericDegree degree (principal x).1 = 0)
    (hFiniteTrace : ∀ x ∈ scalars,
      finiteKernelPair kernel (principal x).1 E.1 =
        -(finiteGenericDegree degree E.1 * Real.log (principalFiniteMass x)))
    (hInfiniteTrace : ∀ x ∈ scalars,
      infiniteFibreMass (principal x).2 =
        -Real.log (principalArchimedeanMass x)) :
    arakelovPairingReverse kernel degree
        (D + (scalars.map principal).sum) E =
      arakelovPairingReverse kernel degree D E := by
  have hEach :
      ∀ p ∈ scalars.map principal, arakelovPairingReverse kernel degree p E = 0 := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := List.mem_map.mp hp
    subst p
    exact arakelovPairingReverse_base_principal_zero
      kernel degree x (hNonzero x hx) (principal x) E
      (hPrincipalDegree x hx) (hFiniteTrace x hx) (hInfiniteTrace x hx)
  rw [arakelovPairingReverse_add_left,
    arakelovPairingReverse_finite_principal_sum_zero kernel degree E
      (scalars.map principal) hEach, add_zero]

end ArithCoh.Faltings.Calculus
