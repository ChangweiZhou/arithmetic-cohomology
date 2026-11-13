import RequestProject.Round4E.ProjectiveCurve
import RequestProject.Faltings.Calculus.ArakelovLocalKernelReverse
import Mathlib.Data.ENat.Basic

/-!
# Faltings 1984 forward sweep: genuine surface-stalk Cartier producer

This file moves FORWARD from §1's actual scheme and codimension-one
divisor labels to a base-weighted §2 local intersection interface.
The quotient multiplicities are genuine local-ring lengths, but the
base-prime log cardinality omits residue degree when κ(x)≠κ(v).
The general source-correct arithmetic kernel is constructed separately
in ForwardResidueCorrectedCartier.lean.
Unlike the previous reverse ledger, it does NOT pass an arbitrary
multiplicity table as a geometric input: the finite coefficient is
literally the natural-number length of the original scheme-stalk
Cartier quotient A/(f_p,f_q).

Proper intersection finiteness for p ≠ q is an explicit geometric
hypothesis. It is essential: ENat.toNat maps infinity to zero.
The diagonal uses the separate self-adjunction/Green regularization
input of ArakelovLocalKernelReverse, never length A/(f_p,f_p).

We also derive invariance under ACTUAL Cartier frame changes
f_p -> u_p f_p by reusing the verified local quotient ideal/unit
lemmas. The full pairing then inherits that equality. Neither
the final arithmetic RR identity nor an isometry is assumed.

This is a focused forward source draft; do not import it in the
Faltings root before pinned Lean/kernel verification.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- The ACTUAL finite Cartier intersection multiplicity of two local
equations on the original arithmetic scheme, evaluated at a genuine
closed intersection point. No multiplicity table is supplied. -/
noncomputable def schemeCartierMultiplicity
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (p q : Prime) (z : Z) : ℕ :=
  (finiteCartierIntersectionAt X (point z) (equation p z) (equation q z)).toNat

/-- Finiteness of proper scheme-theoretic intersections ensures that
the constructed natural multiplicity REALLY represents the original
module length. The diagonal is purposely excluded. -/
theorem schemeCartierMultiplicity_length
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (hFinite : ∀ p q, p ≠ q → ∀ z,
      finiteCartierIntersectionAt X (point z)
        (equation p z) (equation q z) ≠ ⊤)
    (p q : Prime) (hpq : p ≠ q) (z : Z) :
    finiteCartierIntersectionLength (X.presheaf.stalk (point z))
        (equation p z) (equation q z) =
      (schemeCartierMultiplicity X point equation p q z : ℕ∞) := by
  change
    finiteCartierIntersectionAt X (point z) (equation p z) (equation q z) =
      ((finiteCartierIntersectionAt X (point z)
        (equation p z) (equation q z)).toNat : ℕ∞)
  exact ((ENat.coe_toNat_eq_self).mpr (hFinite p q hpq z)).symm

/-- The multiplicity is automatically symmetric, even without
finiteness: symmetry comes from the actual quotient algebra isomorphism
on this same original scheme stalk. -/
theorem schemeCartierMultiplicity_symm
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (p q : Prime) (z : Z) :
    schemeCartierMultiplicity X point equation p q z =
      schemeCartierMultiplicity X point equation q p z := by
  unfold schemeCartierMultiplicity
  exact congrArg ENat.toNat
    (finiteCartierIntersectionAt_swap X (point z) (equation p z) (equation q z))

/-- Change a LOCAL defining Cartier equation by a genuine unit in
the same scheme stalk. -/
noncomputable def schemeCartierUnitFrameChange
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (unit : Prime → (z : Z) → (X.presheaf.stalk (point z))ˣ)
    (p : Prime) (z : Z) : X.presheaf.stalk (point z) :=
  (unit p z : X.presheaf.stalk (point z)) * equation p z

/-- Actual finite intersection lengths are independent of each
Cartier frame, using TWO previously proved unit-invariance lemmas
for original quotient rings. No isometry is postulated. -/
theorem schemeCartierMultiplicity_frame_change
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (unit : Prime → (z : Z) → (X.presheaf.stalk (point z))ˣ)
    (p q : Prime) (z : Z) :
    schemeCartierMultiplicity X point
        (schemeCartierUnitFrameChange X point equation unit) p q z =
      schemeCartierMultiplicity X point equation p q z := by
  unfold schemeCartierMultiplicity schemeCartierUnitFrameChange
  rw [finiteCartierIntersectionAt_unit_left X (point z)
    (unit p z) (equation p z)
    ((unit q z : X.presheaf.stalk (point z)) * equation q z)]
  change
    (finiteCartierIntersectionLength (X.presheaf.stalk (point z))
      (equation p z)
      ((unit q z : X.presheaf.stalk (point z)) * equation q z)).toNat =
    (finiteCartierIntersectionLength (X.presheaf.stalk (point z))
      (equation p z) (equation q z)).toNat
  rw [finiteCartierIntersectionLength_unit_right
    (X.presheaf.stalk (point z)) (unit q z) (equation p z) (equation q z)]

/-- The original §2 prime kernel is unchanged under geometric local
Cartier frame changes. The separately supplied diagonal self-pairing
and archimedean Green term are NOT modified by this algebraic lemma. -/
theorem schemeTotalArithmeticKernel_frame_change
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (unit : Prime → (z : Z) → (X.presheaf.stalk (point z))ˣ)
    (P : Z → Ideal (𝓞 K))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) :
    totalArithmeticKernel P
        (schemeCartierMultiplicity X point
          (schemeCartierUnitFrameChange X point equation unit))
        selfFinite green p q =
      totalArithmeticKernel P
        (schemeCartierMultiplicity X point equation)
        selfFinite green p q := by
  unfold totalArithmeticKernel
  congr 1
  unfold finiteArithmeticKernel
  by_cases hpq : p = q
  · simp [hpq]
  · simp only [if_neg hpq]
    apply Finset.sum_congr rfl
    intro z _
    rw [schemeCartierMultiplicity_frame_change X point equation unit p q z]

/-- This genuine local-coordinate computation feeds the EXISTING §2
global arithmetic pairing, on honest integer-finite/real-infinite
divisors. Local Cartier frame invariance of the full pairing is
DEDUCED, not passed as the hypothesis of an abstract pairing. -/
theorem schemeArakelovPairing_frame_change
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (unit : Prime → (z : Z) → (X.presheaf.stalk (point z))ˣ)
    (P : Z → Ideal (𝓞 K))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (degree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovPairingReverse
        (totalArithmeticKernel P
          (schemeCartierMultiplicity X point
            (schemeCartierUnitFrameChange X point equation unit))
          selfFinite green) degree D E =
      arakelovPairingReverse
        (totalArithmeticKernel P
          (schemeCartierMultiplicity X point equation)
          selfFinite green) degree D E := by
  have hKernel :
      totalArithmeticKernel P
        (schemeCartierMultiplicity X point
          (schemeCartierUnitFrameChange X point equation unit))
        selfFinite green =
      totalArithmeticKernel P
        (schemeCartierMultiplicity X point equation)
        selfFinite green := by
    funext p q
    exact schemeTotalArithmeticKernel_frame_change
      X point equation unit P selfFinite green p q
  rw [hKernel]

/-- The genuine projective-flat arithmetic curve specializes the
constructed scheme-stalk multiplicity to the ACTUAL surface, and
local Cartier quotient symmetry plus Green reciprocity yield the
source-shaped global pairing symmetry. There is NO independent
multiplicity table or global symmetry axiom among the inputs. -/
theorem projectiveCurveArakelovPairing_symm_of_localCartier
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (hFinite : ∀ p q, p ≠ q → ∀ z,
      finiteCartierIntersectionAt C.X (point z)
        (equation p z) (equation q z) ≠ ⊤)
    (P : Z → Ideal (𝓞 K))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (degree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovPairingReverse
        (totalArithmeticKernel P
          (schemeCartierMultiplicity C.X point equation) selfFinite green)
        degree D E =
      arakelovPairingReverse
        (totalArithmeticKernel P
          (schemeCartierMultiplicity C.X point equation) selfFinite green)
        degree E D := by
  exact arakelovPairingReverse_symm_of_Cartier_Green
    (fun z => C.X.presheaf.stalk (point z))
    equation
    (schemeCartierMultiplicity C.X point equation)
    (schemeCartierMultiplicity_length C.X point equation hFinite)
    P selfFinite green hGreen degree D E

end ArithCoh.Faltings.Calculus
