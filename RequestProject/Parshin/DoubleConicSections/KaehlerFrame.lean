import RequestProject.Parshin.DoubleConicSections.JacobianFiveAdic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic

/-!
# Distinguished element in the ACTUAL Kahler differential module

This module applies the earlier universally quantified derivation proof
directly to the *actual universal derivation*
`KaehlerDifferential.D R (Chart R a)`.

No substitute differential module, rank-one record, arbitrary
`Omega` symbol, smoothness hypothesis, or supplied canonical section
is introduced.

Proved at this stage: a unique eta in the genuine Kahler differential
module satisfies all three chart differential equations.  This does
NOT yet claim `Omega ≃ A`: a reciprocal actual derivation to A is still
required to establish that eta is a basis.
-/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.DoubleConicSections
open ArithCoh.Parshin.ArithmeticWeierstrassContact

variable {R : Type*} [CommRing R]

/-- This is the genuine, representable differential module, not a new
presentation chosen to satisfy the target theorem. -/
abbrev ChartOmega (a : R) := KaehlerDifferential R (Chart R a)

/-- Explicit local differential frame candidate constructed from the
universal derivation and actual Bezout coefficients. -/
def kaehlerFrameCandidate (a : R) (P Q : Chart R a) : ChartOmega a :=
  P • KaehlerDifferential.D R (Chart R a) (chartY a) +
  Q • KaehlerDifferential.D R (Chart R a) (chartU a)

/-- In the actual Kahler differential module, the three coordinate
differentials have one uniquely specified common coefficient.
The only inputs are scalar inverses; no differential-module properties
are assumed. -/
theorem kaehler_frame_unique_of_scalar_inverses
    (a invTwo invDisc : R)
    (hTwo : invTwo * 2 = 1)
    (hDisc : invDisc * (1-4*a^4)=1) :
    ∃! eta : ChartOmega a,
      KaehlerDifferential.D R (Chart R a) (chartY a) =
        (2 * chartU a -
          4 * algebraMap R (Chart R a) a * chartZ a^3) • eta ∧
      KaehlerDifferential.D R (Chart R a) (chartU a) =
        (8 * chartY a * chartZ a^3) • eta ∧
      KaehlerDifferential.D R (Chart R a) (chartZ a) =
        (4 * chartY a * chartU a) • eta := by
  obtain ⟨P,Q,hPQ⟩ :=
    chart_jacobian_unit_of_scalar_inverses a invTwo invDisc hTwo hDisc
  exact chart_derivation_one_coefficient a
    (KaehlerDifferential.D R (Chart R a)) P Q hPQ

/-- For the actual Z5 test family the coefficient exists uniquely
WITHOUT any supplied invertibility or smoothness premise. -/
theorem z5_kaehler_frame_unique (m : ℕ) (hm : 0 < m) :
    ∃! eta : ChartOmega ((5 : Z5)^m),
      KaehlerDifferential.D Z5 (Chart Z5 ((5 : Z5)^m))
        (chartY ((5 : Z5)^m)) =
        (2 * chartU ((5 : Z5)^m) -
          4 * algebraMap Z5 (Chart Z5 ((5 : Z5)^m)) ((5 : Z5)^m) *
             chartZ ((5 : Z5)^m)^3) • eta ∧
      KaehlerDifferential.D Z5 (Chart Z5 ((5 : Z5)^m))
        (chartU ((5 : Z5)^m)) =
        (8 * chartY ((5 : Z5)^m) * chartZ ((5 : Z5)^m)^3) • eta ∧
      KaehlerDifferential.D Z5 (Chart Z5 ((5 : Z5)^m))
        (chartZ ((5 : Z5)^m)) =
        (4 * chartY ((5 : Z5)^m) * chartU ((5 : Z5)^m)) • eta := by
  exact z5_chart_derivation_one_coefficient m hm
    (KaehlerDifferential.D Z5 (Chart Z5 ((5 : Z5)^m)))

/-- Uniqueness is witnessed specifically by the explicit Bezout
combination of the genuine coordinate differentials. -/
theorem kaehler_candidate_satisfies
    (a : R) (P Q : Chart R a)
    (hPQ : P * (2 * chartU a -
                 4 * algebraMap R (Chart R a) a * chartZ a^3) +
           Q * (8 * chartY a * chartZ a^3) = 1) :
    KaehlerDifferential.D R (Chart R a) (chartY a) =
        (2 * chartU a -
          4 * algebraMap R (Chart R a) a * chartZ a^3) •
           kaehlerFrameCandidate a P Q ∧
    KaehlerDifferential.D R (Chart R a) (chartU a) =
        (8 * chartY a * chartZ a^3) •
           kaehlerFrameCandidate a P Q ∧
    KaehlerDifferential.D R (Chart R a) (chartZ a) =
        (4 * chartY a * chartU a) •
           kaehlerFrameCandidate a P Q := by
  obtain ⟨eta, he, hu⟩ :=
    chart_derivation_one_coefficient a (KaehlerDifferential.D R (Chart R a)) P Q hPQ
  have hc : kaehlerFrameCandidate a P Q = eta := by
    dsimp [kaehlerFrameCandidate]
    have hh := hu (kaehlerFrameCandidate a P Q)
    -- The canonical witness was chosen by the previous proof as P*d(y)+Q*d(u).
    -- Solve directly from the generator equations by Bezout.
    rcases he with ⟨hy, huz, _⟩
    calc
      _ = P • ((2*chartU a -
                4 * algebraMap R (Chart R a) a * chartZ a^3) • eta) +
          Q • ((8*chartY a*chartZ a^3) • eta) := by
            rw [←hy, ←huz]
      _ = eta := by
        rw [smul_smul, smul_smul, ← add_smul, hPQ, one_smul]
  rw [hc]
  exact he

end ArithCoh.Parshin.DoubleConicSections
