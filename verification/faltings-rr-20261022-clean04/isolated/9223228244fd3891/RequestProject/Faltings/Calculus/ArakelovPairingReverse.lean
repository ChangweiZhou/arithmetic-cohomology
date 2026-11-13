import RequestProject.Faltings.Calculus.FormalArakelovDivisor
import RequestProject.Faltings.Calculus.ArakelovPrincipalProductFormula
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw
import Lean.Elab.Tactic.NormCast

/-!
# Faltings 1984 §2: conditional global arithmetic pairing from local kernels

Unlike ArithmeticSurface.lean, the divisor coefficients here are literally
finite-support INTEGRAL Weil coefficients and REAL infinite-place fibres.
A supplied kernel k(p,q) packages the finite Cartier-length intersection
and the already normalized negative-log-Green contribution between finite
prime divisors. A separately supplied degree of each finite prime records
its intersection with infinite fibres. The pairing itself is EXPLICIT.

This file proves the actual algebraic assembly: symmetry, additivity on
both divisor arguments, vanishing on two infinite fibres, and the
base-principal scalar product-formula cancellation. It does not assume
those target properties as structure fields.

For the principal cancellation one must independently calculate:
* zero generic degree of the principal divisor;
* the finite/Green restriction trace as log of the actual finite-place mass;
* the infinite-place trace as log of the actual archimedean mass.
These are section-restriction/geometric evaluation hypotheses, not a
hypothesis that the total intersection vanishes.

The index Prime must be instantiated with actual codimension-one points;
the kernel with finite lengths plus analytic Green; and the scalar
principal divisor with the genuine rational-function divisor. Until then
this is a CONDITIONAL §2 theorem, not the original global pairing.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]
variable {Prime : Type*}

/-- Explicit finite-support intersection sum. The kernel is not assumed
bilinear: its linear extension in the two integral Weil coefficients
is constructed here. -/
def finiteKernelPair (kernel : Prime → Prime → ℝ)
    (D E : FiniteWeilFormal Prime) : ℝ :=
  D.sum (fun p a => (a : ℝ) * E.sum (fun q b => (b : ℝ) * kernel p q))

/-- The original generic-fibre degree of an integral Weil divisor,
extended by FINITE additive sum rather than by a fake real-vector-space
structure on the whole divisor group. -/
def finiteGenericDegree (degree : Prime → ℝ)
    (D : FiniteWeilFormal Prime) : ℝ :=
  D.sum (fun p a => (a : ℝ) * degree p)

/-- Sum of the actual infinity-place coefficients with Faltings's
multiplicity 1 at real and 2 at complex places. -/
def infiniteFibreMass (u : NumberField.InfinitePlace K → ℝ) : ℝ :=
  ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * u w

/-- The formal Arakelov intersection assembled from a supplied genuine
finite-finite kernel and the prescribed finite-infinite fibre pairing.
In particular, F_v.F_w=0 is built into the formula. -/
def arakelovPairingReverse
    (kernel : Prime → Prime → ℝ) (degree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) : ℝ :=
  finiteKernelPair kernel D.1 E.1 +
    finiteGenericDegree degree D.1 * infiniteFibreMass E.2 +
    finiteGenericDegree degree E.1 * infiniteFibreMass D.2

/-- Left linearity of the finite Weil term follows from Finsupp's
zero/additive extension laws; it is not an assumed bilinear pairing. -/
theorem finiteKernelPair_add_left
    (kernel : Prime → Prime → ℝ)
    (D E F : FiniteWeilFormal Prime) :
    finiteKernelPair kernel (D + E) F =
      finiteKernelPair kernel D F + finiteKernelPair kernel E F := by
  unfold finiteKernelPair
  rw [Finsupp.sum_add_index']
  · intro p
    simp
  · intro p a b
    push_cast
    ring

theorem finiteGenericDegree_add
    (degree : Prime → ℝ) (D E : FiniteWeilFormal Prime) :
    finiteGenericDegree degree (D + E) =
      finiteGenericDegree degree D + finiteGenericDegree degree E := by
  unfold finiteGenericDegree
  rw [Finsupp.sum_add_index']
  · intro p
    simp
  · intro p a b
    push_cast
    ring

theorem infiniteFibreMass_add
    (u v : NumberField.InfinitePlace K → ℝ) :
    infiniteFibreMass (u + v) =
      infiniteFibreMass u + infiniteFibreMass v := by
  simp only [infiniteFibreMass, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Swapping the two sums and using the LOCAL kernel symmetry gives
actual finite-pair symmetry. -/
theorem finiteKernelPair_symm
    (kernel : Prime → Prime → ℝ)
    (hKernel : ∀ p q, kernel p q = kernel q p)
    (D E : FiniteWeilFormal Prime) :
    finiteKernelPair kernel D E = finiteKernelPair kernel E D := by
  unfold finiteKernelPair Finsupp.sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro p _
  rw [hKernel p q]
  ring

/-- The global assembled intersection is symmetric, from the finite and
Green kernel reciprocity. No global intersection symmetry is a premise. -/
theorem arakelovPairingReverse_symm
    (kernel : Prime → Prime → ℝ) (degree : Prime → ℝ)
    (hKernel : ∀ p q, kernel p q = kernel q p)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovPairingReverse kernel degree D E =
      arakelovPairingReverse kernel degree E D := by
  unfold arakelovPairingReverse
  rw [finiteKernelPair_symm kernel hKernel]
  ring

/-- Full left additivity on the HONEST integral/real divisor group.
No real-scalar-module structure on finite primes is imposed. -/
theorem arakelovPairingReverse_add_left
    (kernel : Prime → Prime → ℝ) (degree : Prime → ℝ)
    (D E F : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovPairingReverse kernel degree (D + E) F =
      arakelovPairingReverse kernel degree D F +
        arakelovPairingReverse kernel degree E F := by
  change
    finiteKernelPair kernel (D.1 + E.1) F.1 +
      finiteGenericDegree degree (D.1 + E.1) * infiniteFibreMass F.2 +
        finiteGenericDegree degree F.1 * infiniteFibreMass (D.2 + E.2) =
      (finiteKernelPair kernel D.1 F.1 +
        finiteGenericDegree degree D.1 * infiniteFibreMass F.2 +
          finiteGenericDegree degree F.1 * infiniteFibreMass D.2) +
      (finiteKernelPair kernel E.1 F.1 +
        finiteGenericDegree degree E.1 * infiniteFibreMass F.2 +
          finiteGenericDegree degree F.1 * infiniteFibreMass E.2)
  rw [finiteKernelPair_add_left, finiteGenericDegree_add, infiniteFibreMass_add]
  ring

theorem arakelovPairingReverse_add_right
    (kernel : Prime → Prime → ℝ) (degree : Prime → ℝ)
    (hKernel : ∀ p q, kernel p q = kernel q p)
    (D E F : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovPairingReverse kernel degree D (E + F) =
      arakelovPairingReverse kernel degree D E +
        arakelovPairingReverse kernel degree D F := by
  calc
    _ = arakelovPairingReverse kernel degree (E + F) D :=
      arakelovPairingReverse_symm kernel degree hKernel D (E + F)
    _ = arakelovPairingReverse kernel degree E D +
          arakelovPairingReverse kernel degree F D :=
      arakelovPairingReverse_add_left kernel degree E F D
    _ = _ := by
      rw [arakelovPairingReverse_symm kernel degree hKernel E D,
        arakelovPairingReverse_symm kernel degree hKernel F D]

/-- Distinct infinity-place fibre classes have zero mutual intersection,
including self-intersection. This follows directly from the formula. -/
theorem arakelovPairingReverse_infinite_infinite
    (kernel : Prime → Prime → ℝ) (degree : Prime → ℝ)
    (u v : NumberField.InfinitePlace K → ℝ) :
    arakelovPairingReverse kernel degree
      (includeInfinite Prime (NumberField.InfinitePlace K) u)
      (includeInfinite Prime (NumberField.InfinitePlace K) v) = 0 := by
  simp [arakelovPairingReverse, includeInfinite, finiteKernelPair,
    finiteGenericDegree]

/-- CONDITIONAL §2 principal-divisor orthogonality for a nonzero BASE
scalar x. The three trace hypotheses are local section-restriction
computations, with the finite and infinite logs both NEGATED
as in div(x) and -log|x|. Their sum vanishes by the independently established,
actual number-field product formula, not by assuming orthogonality. -/
theorem arakelovPairingReverse_base_principal_zero
    (kernel : Prime → Prime → ℝ) (degree : Prime → ℝ)
    (x : K) (hx : x ≠ 0)
    (principal : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (D : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (hPrincipalDegree : finiteGenericDegree degree principal.1 = 0)
    (hFiniteTrace : finiteKernelPair kernel principal.1 D.1 =
        -(finiteGenericDegree degree D.1 * Real.log (principalFiniteMass x)))
    (hInfiniteTrace : infiniteFibreMass principal.2 =
        -Real.log (principalArchimedeanMass x)) :
    arakelovPairingReverse kernel degree principal D = 0 := by
  calc
    arakelovPairingReverse kernel degree principal D =
        -(finiteGenericDegree degree D.1 * principalLogDegree x) := by
      unfold arakelovPairingReverse principalLogDegree
      rw [hFiniteTrace, hPrincipalDegree, hInfiniteTrace]
      ring
    _ = 0 := by
      rw [principalLogDegree_eq_zero hx, mul_zero, neg_zero]

theorem arakelovPairingReverse_base_principal_zero_right
    (kernel : Prime → Prime → ℝ) (degree : Prime → ℝ)
    (hKernel : ∀ p q, kernel p q = kernel q p)
    (x : K) (hx : x ≠ 0)
    (principal : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (D : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (hPrincipalDegree : finiteGenericDegree degree principal.1 = 0)
    (hFiniteTrace : finiteKernelPair kernel principal.1 D.1 =
        -(finiteGenericDegree degree D.1 * Real.log (principalFiniteMass x)))
    (hInfiniteTrace : infiniteFibreMass principal.2 =
        -Real.log (principalArchimedeanMass x)) :
    arakelovPairingReverse kernel degree D principal = 0 := by
  rw [arakelovPairingReverse_symm kernel degree hKernel]
  exact arakelovPairingReverse_base_principal_zero
    kernel degree x hx principal D hPrincipalDegree hFiniteTrace hInfiniteTrace

end ArithCoh.Faltings.Calculus

