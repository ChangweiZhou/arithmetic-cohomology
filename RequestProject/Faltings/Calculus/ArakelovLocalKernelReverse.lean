import RequestProject.Faltings.Calculus.ArakelovPairingReverse
import RequestProject.Faltings.Calculus.FiniteCartierIntersection

/-!
# Faltings 1984 §2: conditional Cartier/Green arithmetic intersection kernel

A finite labelled type Prime represents ONLY the prime divisors of the
selected finite-support chart, and finite Z contains the proper
intersection stalks of DISTINCT prime components. Their coefficients
are actual lengths of A/(f_p,f_q) weighted by the residue-field logarithm.
Symmetry follows from the proved Cartier restriction quotient swap.

CRITICAL DIAGONAL FIREWALL: A/(f_p,f_p) has positive-dimensional support
at a nonunit Cartier equation and need not have finite length. So we
NEVER impose a finite-length certificate for p=q. The diagonal input
selfFinite(p) instead represents the original geometric self-
intersection obtained from adjunction/moving/residue comparison. Its
construction is a separate earlier §2 problem, not hidden in a length
equality or filled with an arbitrary made-up zero.

The archimedean input g includes Faltings's SIGNED negative-log-Green
pairing off diagonal and the finite diagonal regular-part contribution.
It must be independently source-normalized and symmetric.

The output is only a conditional symmetric pairing on honest formal
Arakelov divisors. Enlarging the finite prime/stalk charts consistently,
attaching exact original geometric line metrics, and identifying the
principal divisor evaluation are independent predecessor obligations.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

open NumberField
namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- Local FINITE part. Only p ≠ q uses the scheme-theoretic proper
intersection lengths. The genuine geometric diagonal self-pairing is
a separate supplied value, never obtained from length A/(f,f). -/
def finiteArithmeticKernel
    (P : Z → Ideal (𝓞 K))
    (multiplicity : Prime → Prime → Z → ℕ)
    (selfFinite : Prime → ℝ)
    (p q : Prime) : ℝ :=
  if p = q then selfFinite p
  else ∑ z : Z, (multiplicity p q z : ℝ) *
    Real.log (Nat.card (𝓞 K ⧸ P z))

/-- Archimedean signed negative-log-Green contribution, with
multiplicity 1 at real and 2 at complex infinite places.
For p=q its value must be supplied by the genuine regular part. -/
def greenArithmeticKernel
    (g : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) : ℝ :=
  ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * g p q w

/-- Arithmetic prime-pair kernel: finite lengths for distinct primes,
the original self-intersection input on the diagonal, and Green
regularized log pairing at infinity. -/
def totalArithmeticKernel
    (P : Z → Ideal (𝓞 K))
    (multiplicity : Prime → Prime → Z → ℕ)
    (selfFinite : Prime → ℝ)
    (g : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) : ℝ :=
  finiteArithmeticKernel P multiplicity selfFinite p q +
    greenArithmeticKernel g p q

/-- The ONLY local length hypothesis applies to PROPER intersections.
Symmetry of the resulting natural-number multiplicities is derived,
not assumed. -/
theorem localCartierMultiplicity_symmetric
    (A : Z → Type*) [∀ z, CommRing (A z)]
    (equation : Prime → (z : Z) → A z)
    (multiplicity : Prime → Prime → Z → ℕ)
    (hLength : ∀ p q, p ≠ q → ∀ z,
      finiteCartierIntersectionLength (A z) (equation p z) (equation q z) =
        (multiplicity p q z : ℕ∞))
    (p q : Prime) (hpq : p ≠ q) (z : Z) :
    multiplicity p q z = multiplicity q p z := by
  have h : (multiplicity p q z : ℕ∞) =
      (multiplicity q p z : ℕ∞) := by
    calc
      _ = finiteCartierIntersectionLength (A z) (equation p z) (equation q z) :=
        (hLength p q hpq z).symm
      _ = finiteCartierIntersectionLength (A z) (equation q z) (equation p z) :=
        finiteCartierIntersectionLength_swap (A z) (equation p z) (equation q z)
      _ = _ := hLength q p (fun h => hpq h.symm) z
  exact_mod_cast h

/-- Finite arithmetic symmetry works also ON THE DIAGONAL because
selfFinite(p) is the same actual self-number under exchange. No false
finite-length hypothesis on A/(f_p,f_p) is made. -/
theorem finiteArithmeticKernel_symm_of_Cartier
    (A : Z → Type*) [∀ z, CommRing (A z)]
    (equation : Prime → (z : Z) → A z)
    (multiplicity : Prime → Prime → Z → ℕ)
    (hLength : ∀ p q, p ≠ q → ∀ z,
      finiteCartierIntersectionLength (A z) (equation p z) (equation q z) =
        (multiplicity p q z : ℕ∞))
    (P : Z → Ideal (𝓞 K)) (selfFinite : Prime → ℝ)
    (p q : Prime) :
    finiteArithmeticKernel P multiplicity selfFinite p q =
      finiteArithmeticKernel P multiplicity selfFinite q p := by
  by_cases hpq : p = q
  · subst q
    rfl
  · unfold finiteArithmeticKernel
    rw [if_neg hpq, if_neg (fun h => hpq h.symm)]
    apply Finset.sum_congr rfl
    intro z _
    rw [localCartierMultiplicity_symmetric
      A equation multiplicity hLength p q hpq z]

theorem greenArithmeticKernel_symm
    (g : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, g p q w = g q p w)
    (p q : Prime) :
    greenArithmeticKernel g p q = greenArithmeticKernel g q p := by
  unfold greenArithmeticKernel
  apply Finset.sum_congr rfl
  intro w _
  rw [hGreen p q w]

/-- Global prime-pair symmetry from genuinely local source inputs,
including the explicitly separate self-intersection normalization. -/
theorem totalArithmeticKernel_symm_of_Cartier_Green
    (A : Z → Type*) [∀ z, CommRing (A z)]
    (equation : Prime → (z : Z) → A z)
    (multiplicity : Prime → Prime → Z → ℕ)
    (hLength : ∀ p q, p ≠ q → ∀ z,
      finiteCartierIntersectionLength (A z) (equation p z) (equation q z) =
        (multiplicity p q z : ℕ∞))
    (P : Z → Ideal (𝓞 K))
    (selfFinite : Prime → ℝ)
    (g : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, g p q w = g q p w)
    (p q : Prime) :
    totalArithmeticKernel P multiplicity selfFinite g p q =
      totalArithmeticKernel P multiplicity selfFinite g q p := by
  unfold totalArithmeticKernel
  rw [finiteArithmeticKernel_symm_of_Cartier
      A equation multiplicity hLength P selfFinite p q,
    greenArithmeticKernel_symm g hGreen p q]

/-- Conditional source §2: the full arithmetic pairing on the
finite/infinite divisor group is symmetric, as a DEDUCTION from proper
Cartier quotient lengths, separately supplied geometric diagonal and
Green reciprocity. -/
theorem arakelovPairingReverse_symm_of_Cartier_Green
    (A : Z → Type*) [∀ z, CommRing (A z)]
    (equation : Prime → (z : Z) → A z)
    (multiplicity : Prime → Prime → Z → ℕ)
    (hLength : ∀ p q, p ≠ q → ∀ z,
      finiteCartierIntersectionLength (A z) (equation p z) (equation q z) =
        (multiplicity p q z : ℕ∞))
    (P : Z → Ideal (𝓞 K))
    (selfFinite : Prime → ℝ)
    (g : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, g p q w = g q p w)
    (degree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovPairingReverse
        (totalArithmeticKernel P multiplicity selfFinite g) degree D E =
      arakelovPairingReverse
        (totalArithmeticKernel P multiplicity selfFinite g) degree E D :=
  arakelovPairingReverse_symm
    (totalArithmeticKernel P multiplicity selfFinite g) degree
    (totalArithmeticKernel_symm_of_Cartier_Green
      A equation multiplicity hLength P selfFinite g hGreen) D E

end ArithCoh.Faltings.Calculus
