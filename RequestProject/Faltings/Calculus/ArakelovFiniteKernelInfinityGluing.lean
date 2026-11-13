import RequestProject.Faltings.Calculus.ArakelovInfiniteFibreExtension
import RequestProject.Faltings.Calculus.ArakelovLocalKernelReverse

set_option maxHeartbeats 8000000

/-!
# Faltings 1984 §2: identify two independent conditional pairing producers

The concurrent reverse §2 track builds a literal finite-prime-pair
kernel from actual finite Cartier intersection lengths and the
original Green reciprocity, then extends it by finite Weil
coefficients plus real infinite-fibre coefficients.

Our reverse §8 track constructed the source's infinite-place
extension of an additive finite-pair restriction.

This module proves that these are THE SAME EXPLICIT PAIRING, by:
1. constructing the finite additive pairing from the concurrent
   finiteKernelPair (symmetry from the local kernel, additivity
   from Finsupp.sum);
2. constructing the generic-degree AddMonoidHom from the concurrently
   proved finiteGenericDegree_add;
3. identifying the fully extended pair with the §2 arakelovPairingReverse
   on the honest integer/real divisor group;
4. transporting BASE-field principal vanishing from the independent
   number-field product formula.

No independent global finite-pairing axiom remains once a local
Cartier/Green kernel has been supplied. However, global stalk
support/descent, arbitrary rational-function principal divisors,
and the original geometric intersection remain unproved.
This identification therefore does NOT complete Faltings §2.

There are intentionally no circular appeals to Riemann-Roch or the
final §8 divisor-zeta theorem.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings
open NumberField
open scoped BigOperators

variable {K : Type*} [Field K] [NumberField K]
variable {Prime : Type*}

/-- The finite genuine prime-kernel restriction promoted to the
existing `AdditiveIntersection` interface. The source kernel symmetry,
not global pairing symmetry, is the sole assumption. -/
noncomputable def finiteKernelAdditiveIntersection
    (kernel : Prime → Prime → ℝ)
    (hKernel : ∀ p q, kernel p q = kernel q p) :
    AdditiveIntersection (FiniteWeilFormal Prime) where
  pair := finiteKernelPair kernel
  add_right := by
    intro D E F
    calc
      finiteKernelPair kernel D (E+F) =
          finiteKernelPair kernel (E+F) D :=
        finiteKernelPair_symm kernel hKernel D (E+F)
      _ = finiteKernelPair kernel E D + finiteKernelPair kernel F D :=
        finiteKernelPair_add_left kernel E F D
      _ = finiteKernelPair kernel D E + finiteKernelPair kernel D F := by
        rw [finiteKernelPair_symm kernel hKernel E D,
          finiteKernelPair_symm kernel hKernel F D]
  symm := finiteKernelPair_symm kernel hKernel

/-- The existing generic-degree finite support sum is an actual
additive homomorphism, not an arbitrary real function on divisors. -/
noncomputable def finiteGenericDegreeHom
    (degree : Prime → ℝ) :
    FiniteWeilFormal Prime →+ ℝ where
  toFun := finiteGenericDegree degree
  map_zero' := by simp [finiteGenericDegree]
  map_add' := finiteGenericDegree_add degree

/-- The exact BRIDGE. It follows by unfolding the two independently
constructed formulas, including the identical true number-field
infinite-place weights. No comparison or isometry is assumed. -/
theorem arakelovInfinityExtension_eq_pairingReverse
    (kernel : Prime → Prime → ℝ)
    (hKernel : ∀ p q, kernel p q = kernel q p)
    (degree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    (arakelovInfinityExtension
        (finiteKernelAdditiveIntersection kernel hKernel)
        (finiteGenericDegreeHom degree)).pair D E =
      arakelovPairingReverse kernel degree D E := by
  rfl

/-- A single finite-part producer from actual local Cartier length
and Green symmetry data on a chosen finite-support chart,\nwith diagonal self-intersection supplied separately. Only p ≠ q\nrequires a finite local Cartier quotient-length certificate.
The outputs of the other agent are reused rather than reconstructed. -/
noncomputable def finiteCartierGreenAdditiveIntersection
    [Fintype Prime] [DecidableEq Prime] {Z : Type*} [Fintype Z]
    (A : Z → Type*) [∀ z, CommRing (A z)]
    (equation : Prime → (z : Z) → A z)
    (multiplicity : Prime → Prime → Z → ℕ)
    (hLength : ∀ p q, p ≠ q → ∀ z,
      finiteCartierIntersectionLength (A z)
        (equation p z) (equation q z) =
        (multiplicity p q z : ℕ∞))
    (P : Z → Ideal (𝓞 K))
    (selfFinite : Prime → ℝ)
    (g : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, g p q w = g q p w) :
    AdditiveIntersection (FiniteWeilFormal Prime) :=
  finiteKernelAdditiveIntersection
    (totalArithmeticKernel P multiplicity selfFinite g)
    (totalArithmeticKernel_symm_of_Cartier_Green
      A equation multiplicity hLength P selfFinite g hGreen)

/-- The globally assembled pairing of the concurrent reverse §2
track is definitionally the extension of the local Cartier/Green
finite restriction by the correctly weighted real infinity fibres. -/
theorem localCartierGreen_fullPair_eq_extension
    [Fintype Prime] [DecidableEq Prime] {Z : Type*} [Fintype Z]
    (A : Z → Type*) [∀ z, CommRing (A z)]
    (equation : Prime → (z : Z) → A z)
    (multiplicity : Prime → Prime → Z → ℕ)
    (hLength : ∀ p q, p ≠ q → ∀ z,
      finiteCartierIntersectionLength (A z)
        (equation p z) (equation q z) =
        (multiplicity p q z : ℕ∞))
    (P : Z → Ideal (𝓞 K))
    (selfFinite : Prime → ℝ)
    (g : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, g p q w = g q p w)
    (degree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    (arakelovInfinityExtension
        (finiteCartierGreenAdditiveIntersection
          A equation multiplicity hLength P selfFinite g hGreen)
        (finiteGenericDegreeHom degree)).pair D E =
      arakelovPairingReverse
        (totalArithmeticKernel P multiplicity selfFinite g) degree D E :=
  arakelovInfinityExtension_eq_pairingReverse
    (totalArithmeticKernel P multiplicity selfFinite g)
    (totalArithmeticKernel_symm_of_Cartier_Green
      A equation multiplicity hLength P selfFinite g hGreen)
    degree D E

/-- The product-formula principal cancellation with the original
negative principal-divisor gauge coefficients is transported to the
constructed full pairing, NOT supplied as a radical assumption.
Only BASE nonzero scalars x in K are covered, as in the source §2
agent's theorem; arbitrary f in K(X) remains a separate obligation. -/
theorem arakelovInfinityExtension_base_principal_zero
    (kernel : Prime → Prime → ℝ)
    (hKernel : ∀ p q, kernel p q = kernel q p)
    (degree : Prime → ℝ)
    (x : K) (hx : x ≠ 0)
    (principal : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (D : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (hPrincipalDegree :
      finiteGenericDegree degree principal.1 = 0)
    (hFiniteTrace :
      finiteKernelPair kernel principal.1 D.1 =
        -(finiteGenericDegree degree D.1 *
          Real.log (principalFiniteMass x)))
    (hInfiniteTrace :
      infiniteFibreMass principal.2 =
        -Real.log (principalArchimedeanMass x)) :
    (arakelovInfinityExtension
        (finiteKernelAdditiveIntersection kernel hKernel)
        (finiteGenericDegreeHom degree)).pair principal D = 0 := by
  rw [arakelovInfinityExtension_eq_pairingReverse]
  exact arakelovPairingReverse_base_principal_zero
    kernel degree x hx principal D hPrincipalDegree
    hFiniteTrace hInfiniteTrace

end ArithCoh.Faltings.Calculus
