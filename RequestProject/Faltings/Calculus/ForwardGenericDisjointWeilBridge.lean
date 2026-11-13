import RequestProject.Faltings.Calculus.ForwardActualCartierStalkPair

/-!
# Faltings 1984 forward §2: original Cartier pair -> reverse Weil chart

This joins the ACTUAL two-divisor finite intersection model to the
previously constructed reverse §1/§2 global Finsupp Arakelov pairing.

Forward sources (all reused):
  * DRR's genuine finite-flat relative Cartier immersions E,F;
  * the actual fibre product W = E.D ×_X F.D;
  * generic disjointness over Spec(O_K) => finite W;
  * actual stalk kernels of E.ι and F.ι, not a synthetic ideal table;
  * local arithmetic length weighted by log #kappa(x);
  * the existing Green symmetric kernel and original infinite places.

Reverse target (reused):
  * Fin 2 injects into the original height-one scheme points, only
    when the TWO Cartier divisors genuinely define distinct prime
    Weil components (an explicit geometric prerequisite);
  * section1_arithmeticPairing_of_geometric_chart reindexes the
    literal Finsupp pairings and proves equality ON finite support.

The theorem's local-comparison hypotheses are exclusively numerical
kernel and generic-degree COMPATIBILITY on the two finite divisor
supports. No equality of total pairings, metric isometry, or
Riemann–Roch formula appears among the hypotheses.

Open: prove the two source Cartier divisors really represent the
height-one labels, prove local/global kernel agreement from actual
Cartier sheaf-stalk comparison, and produce diagonal self-adjunction,
normalized Green metric, and principal product formula on K(X)^×.

Source-only draft; no Lean/kernel verification receipt.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- This is the exact forward/reverse meeting at the original
two-component Cartier pair, with no separately assumed global
intersection equality or self-intersection computation.

The still-open source-geometry comparisons are explicitly isolated
ON finite supports: local Green/Cartier kernel values and original
generic fibre degrees. -/
theorem originalCartierMeeting_actualTwoPrime_forward_reverse
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hGeneric : originalCartierMeetingGenericDisjoint C E F)
    (chart : Fin 2 ↪ section1HeightOnePoint C.X)
    (selfFinite : Fin 2 → ℝ)
    (green : Fin 2 → Fin 2 → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (globalKernel :
      section1HeightOnePoint C.X → section1HeightOnePoint C.X → ℝ)
    (globalDegree : section1HeightOnePoint C.X → ℝ)
    (degree : Fin 2 → ℝ)
    (D T : FormalArakelovDivisor (Fin 2) (NumberField.InfinitePlace K))
    (hKernel : ∀ p ∈ D.1.support, ∀ q ∈ T.1.support,
      globalKernel (chart p) (chart q) =
        originalCartierMeeting_actualTwoPrimeKernel C E F hGeneric
          selfFinite green p q)
    (hDegreeD : ∀ p ∈ D.1.support,
      globalDegree (chart p) = degree p)
    (hDegreeT : ∀ p ∈ T.1.support,
      globalDegree (chart p) = degree p) :
    (arakelovPairingReverse globalKernel globalDegree
        (pushArakelovDivisor chart D) (pushArakelovDivisor chart T) =
      arakelovPairingReverse
        (originalCartierMeeting_actualTwoPrimeKernel C E F hGeneric
          selfFinite green)
        degree D T)
    ∧
    (arakelovPairingReverse
        (originalCartierMeeting_actualTwoPrimeKernel C E F hGeneric
          selfFinite green)
        degree D T =
      arakelovPairingReverse
        (originalCartierMeeting_actualTwoPrimeKernel C E F hGeneric
          selfFinite green)
        degree T D) := by
  constructor
  · exact section1_arithmeticPairing_of_geometric_chart
      C chart globalKernel globalDegree
      (originalCartierMeeting_actualTwoPrimeKernel C E F hGeneric
        selfFinite green)
      degree D T hKernel hDegreeD hDegreeT
  · exact originalCartierMeeting_actualTwoPrimePairing_symm
      C E F hGeneric selfFinite green hGreen degree D T

end ArithCoh.Faltings.Calculus
