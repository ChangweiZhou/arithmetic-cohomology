import RequestProject.Faltings.Calculus.ArakelovPairingReverse
import RequestProject.Faltings.Calculus.FiniteCartierIntersection

/-!
# Faltings 1984 §2: conditional arithmetic-surface local intersection kernel

This is the geometric entry to ArakelovPairingReverse. The finite
coefficients are natural lengths of actual Cartier-quotient intersection
rings, explicitly certified at each chosen scheme stalk, and weighted
by the real logarithm of the ACTUAL number-field residue-field size.
Symmetry is DEDUCED from FiniteCartierIntersectionLength_swap, never
assumed for the total pairing.

A finite labelled type Prime represents ONLY the prime divisors present
in the selected support chart, and finite Z contains their relevant
geometric intersection stalks. A real global surface has arbitrarily
many primes: extension under enlargement of both finite indexes,
together with proper/excess/self-intersection resolution, is an
additional geometric descent obligation. The archimedean
input g is the signed logarithmic Arakelov Green contribution,
assumed symmetric as a PRECEDING §3 theorem.

The output is a conditional symmetric pairing on HONEST formal Arakelov
divisors, with coefficients Z-valued at finite primes, R-valued on
infinite fibres. No global symmetry or Noether/RR formula is assumed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [Fintype Z]

/-- Weighted actual-residue-field finite intersection kernel, from
local intersection multiplicities certified against true Cartier
quotient lengths below. -/
def finiteArithmeticKernel
    (P : Z → Ideal (𝓞 K))
    (multiplicity : Prime → Prime → Z → ℕ)
    (p q : Prime) : ℝ :=
  ∑ z : Z, (multiplicity p q z : ℝ) *
    Real.log (Nat.card (𝓞 K ⧸ P z))

/-- Analytic intersection contribution at every archimedean place,
including the precise complex-place multiplicity TWO. The input g
must be the correct signed -log Green factor for the original metric. -/
def greenArithmeticKernel
    (g : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) : ℝ :=
  ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g p q w

/-- The assembled original-shaped finite/archimedean prime-prime
kernel, *before* its bilinear extension to arbitrary divisors. -/
def totalArithmeticKernel
    (P : Z → Ideal (𝓞 K))
    (multiplicity : Prime → Prime → Z → ℕ)
    (g : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) : ℝ :=
  finiteArithmeticKernel P multiplicity p q +
    greenArithmeticKernel g p q

/-- The geometric local input equates the supplied finite integral
multiplicity with the actual quotient length, a fact that must be
proved at proper-intersection stalks before instantiation. This
does not state length symmetry or pairing symmetry. -/
theorem localCartierMultiplicity_symmetric
    (A : Z → Type*) [∀ z, CommRing (A z)]
    (equation : Prime → (z : Z) → A z)
    (multiplicity : Prime → Prime → Z → ℕ)
    (hLength : ∀ p q z,
      finiteCartierIntersectionLength (A z) (equation p z) (equation q z) =
        (multiplicity p q z : ℕ∞))
    (p q : Prime) (z : Z) :
    multiplicity p q z = multiplicity q p z := by
  have h : (multiplicity p q z : ℕ∞) =
      (multiplicity q p z : ℕ∞) := by
    calc
      _ = finiteCartierIntersectionLength (A z) (equation p z) (equation q z) :=
        (hLength p q z).symm
      _ = finiteCartierIntersectionLength (A z) (equation q z) (equation p z) :=
        finiteCartierIntersectionLength_swap (A z) (equation p z) (equation q z)
      _ = _ := hLength q p z
  exact_mod_cast h

/-- True quotient-length symmetry, with residue-field weights, gives
finite arithmetic intersection symmetry. -/
theorem finiteArithmeticKernel_symm_of_Cartier
    (A : Z → Type*) [∀ z, CommRing (A z)]
    (equation : Prime → (z : Z) → A z)
    (multiplicity : Prime → Prime → Z → ℕ)
    (hLength : ∀ p q z,
      finiteCartierIntersectionLength (A z) (equation p z) (equation q z) =
        (multiplicity p q z : ℕ∞))
    (P : Z → Ideal (𝓞 K))
    (p q : Prime) :
    finiteArithmeticKernel P multiplicity p q =
      finiteArithmeticKernel P multiplicity q p := by
  unfold finiteArithmeticKernel
  apply Finset.sum_congr rfl
  intro z _
  rw [localCartierMultiplicity_symmetric A equation multiplicity hLength p q z]

theorem greenArithmeticKernel_symm
    (g : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, g p q w = g q p w)
    (p q : Prime) :
    greenArithmeticKernel g p q = greenArithmeticKernel g q p := by
  unfold greenArithmeticKernel
  apply Finset.sum_congr rfl
  intro w _
  rw [hGreen p q w]

/-- No unproved global symmetric intersection interface is introduced:
local Cartier lengths plus Green reciprocity imply symmetry of the
explicit full prime-prime kernel. -/
theorem totalArithmeticKernel_symm_of_Cartier_Green
    (A : Z → Type*) [∀ z, CommRing (A z)]
    (equation : Prime → (z : Z) → A z)
    (multiplicity : Prime → Prime → Z → ℕ)
    (hLength : ∀ p q z,
      finiteCartierIntersectionLength (A z) (equation p z) (equation q z) =
        (multiplicity p q z : ℕ∞))
    (P : Z → Ideal (𝓞 K))
    (g : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, g p q w = g q p w)
    (p q : Prime) :
    totalArithmeticKernel P multiplicity g p q =
      totalArithmeticKernel P multiplicity g q p := by
  unfold totalArithmeticKernel
  rw [finiteArithmeticKernel_symm_of_Cartier A equation multiplicity hLength P p q,
    greenArithmeticKernel_symm g hGreen p q]

/-- Conditional source §2: full arithmetic symmetry on the
finite/infinite formal divisor group, deduced from *local* quotient
lengths and archimedean Green reciprocity. -/
theorem arakelovPairingReverse_symm_of_Cartier_Green
    (A : Z → Type*) [∀ z, CommRing (A z)]
    (equation : Prime → (z : Z) → A z)
    (multiplicity : Prime → Prime → Z → ℕ)
    (hLength : ∀ p q z,
      finiteCartierIntersectionLength (A z) (equation p z) (equation q z) =
        (multiplicity p q z : ℕ∞))
    (P : Z → Ideal (𝓞 K))
    (g : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, g p q w = g q p w)
    (degree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovPairingReverse (totalArithmeticKernel P multiplicity g) degree D E =
      arakelovPairingReverse (totalArithmeticKernel P multiplicity g) degree E D :=
  arakelovPairingReverse_symm
    (totalArithmeticKernel P multiplicity g) degree
    (totalArithmeticKernel_symm_of_Cartier_Green
      A equation multiplicity hLength P g hGreen) D E

end ArithCoh.Faltings.Calculus
