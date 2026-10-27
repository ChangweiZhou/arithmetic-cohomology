import GateANativeThetaOriginalNodeEvaluation
import GateANodePolynomialForward

/-!
Source-only. Literal original polynomial evaluation at the constructed integer
node point commutes with the actual completed-node map. This supplies the local
source tau/cusp polynomial comparison without assuming its scalar value or
identifying the point with markedGamma. No remote scalar theorem is duplicated.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalPolynomialEvaluation
open NumberField Iut.LocalConstruct FormalSpectrum
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints
open ActualNativeTateBase GateANativeThetaOriginalMarkedCoordinate
open GateANativeThetaOriginalNodeEvaluation GateANativeThetaSourceIntegerMap
open GateANodePolynomialForward
universe u

private theorem polynomial_X0 (R : Type u) [CommRing R] (I : Ideal R) (q : R) :
    nodePolynomialMap R I q (MvPolynomial.X (0 : Fin 2)) = overlapX R I q := by
  rw [nodePolynomialMap, MvPolynomial.eval₂Hom_X']
  rfl

private theorem polynomial_X1 (R : Type u) [CommRing R] (I : Ideal R) (q : R) :
    nodePolynomialMap R I q (MvPolynomial.X (1 : Fin 2)) = overlapY R I q := by
  rw [nodePolynomialMap, MvPolynomial.eval₂Hom_X']
  rfl
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)

def sourcePolynomialPoint (j : ℕ) : Fin 2 → Integers D (D.V.sectFin w) :=
  ![fixedChartIntegerX h27 D htwo w z tau htau hw hb j,
    fixedChartIntegerY h27 D htwo w z tau htau hw hb j]

def sourcePolynomialEval (j : ℕ) :
    MvPolynomial (Fin 2) (Integers D (D.V.sectFin w)) →+* Integers D (D.V.sectFin w) :=
  MvPolynomial.eval₂Hom (RingHom.id _) (sourcePolynomialPoint h27 D htwo w hw hb z tau htau j)

/-- Actual polynomial naturality of the constructed ORIGINAL node evaluation. -/
theorem original_polynomial_commutes (j : ℕ) :
    (originalNodeEval h27 D htwo w hw hb prime z tau htau j).comp
      (nodePolynomialMap (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb)) =
      (originalIntegerMap D (D.V.sectFin w) prime).comp
        (sourcePolynomialEval h27 D htwo w hw hb z tau htau j) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, nodePolynomialMap, sourcePolynomialEval,
      MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    exact originalNodeEval_base h27 D htwo w hw hb prime z tau htau j a
  · intro i
    fin_cases i
    · change ((originalNodeEval h27 D htwo w hw hb prime z tau htau j).comp
        (nodePolynomialMap (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
          (parameter D (D.V.sectFin w) htwo hb))) (MvPolynomial.X (0 : Fin 2)) =
        ((originalIntegerMap D (D.V.sectFin w) prime).comp
          (sourcePolynomialEval h27 D htwo w hw hb z tau htau j)) (MvPolynomial.X (0 : Fin 2))
      have hr := MvPolynomial.eval₂Hom_X' (RingHom.id (Integers D (D.V.sectFin w)))
        (sourcePolynomialPoint h27 D htwo w hw hb z tau htau j) (0 : Fin 2)
      exact (congrArg (originalNodeEval h27 D htwo w hw hb prime z tau htau j)
        (polynomial_X0 (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
          (parameter D (D.V.sectFin w) htwo hb))).trans
          ((originalNodeEval_X h27 D htwo w hw hb prime z tau htau j).trans
            (congrArg (originalIntegerMap D (D.V.sectFin w) prime) hr).symm)
    · change ((originalNodeEval h27 D htwo w hw hb prime z tau htau j).comp
        (nodePolynomialMap (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
          (parameter D (D.V.sectFin w) htwo hb))) (MvPolynomial.X (1 : Fin 2)) =
        ((originalIntegerMap D (D.V.sectFin w) prime).comp
          (sourcePolynomialEval h27 D htwo w hw hb z tau htau j)) (MvPolynomial.X (1 : Fin 2))
      have hr := MvPolynomial.eval₂Hom_X' (RingHom.id (Integers D (D.V.sectFin w)))
        (sourcePolynomialPoint h27 D htwo w hw hb z tau htau j) (1 : Fin 2)
      exact (congrArg (originalNodeEval h27 D htwo w hw hb prime z tau htau j)
        (polynomial_X1 (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
          (parameter D (D.V.sectFin w) htwo hb))).trans
          ((originalNodeEval_Y h27 D htwo w hw hb prime z tau htau j).trans
            (congrArg (originalIntegerMap D (D.V.sectFin w) prime) hr).symm)

end Iut.SourceFaithful.GateANativeThetaOriginalPolynomialEvaluation
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalPolynomialEvaluation.sourcePolynomialPoint
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalPolynomialEvaluation.sourcePolynomialEval
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalPolynomialEvaluation.original_polynomial_commutes
