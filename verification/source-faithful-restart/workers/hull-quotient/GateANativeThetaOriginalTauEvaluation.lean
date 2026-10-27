import GateANativeThetaOriginalPolynomialEvaluation
import GateANativeThetaOriginalScalarSpecialization
import GateANativeThetaOriginalEmbeddingBounds
import ActualQuadraticThetaDivisor

/-! SOURCE ONLY. Bind the literal original localEquation polynomial to its
checked original tau Laurent scalar through the CONSTRUCTED node evaluation.
No cover/marked-fibre/E identification or extra normalization is inferred. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalTauEvaluation
open NumberField Iut.LocalConstruct LaurentPolynomial
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationPoints ActualOriginalThetaQEvaluationAnalytic ActualNativeTateBase
open GateANativeThetaOriginalMarkedCoordinate GateANativeThetaOriginalScalarSpecialization
open GateANativeThetaOriginalNodeEvaluation GateANativeThetaOriginalPolynomialEvaluation
open GateANativeThetaOriginalEmbeddingBounds GateANativeThetaSourceIntegerMap
open GateANodePolynomialForward GateAOriginalScalarComparison
universe u
private theorem forward_X0 (R : Type u) [CommRing R] (q : R) :
    GateANodePolynomialForward.forward R q (MvPolynomial.X (0 : Fin 2)) = LaurentPolynomial.T 1 := by
  rw [GateANodePolynomialForward.forward, MvPolynomial.eval₂Hom_X']
  rfl
private theorem forward_X1 (R : Type u) [CommRing R] (q : R) :
    GateANodePolynomialForward.forward R q (MvPolynomial.X (1 : Fin 2)) =
      LaurentPolynomial.C q * LaurentPolynomial.T (-1) := by
  rw [GateANodePolynomialForward.forward, MvPolynomial.eval₂Hom_X']
  rfl
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w) = prime)]
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1)

/-- Actual original polynomial evaluation factors through the actual forward Laurent chart. -/
theorem original_polynomial_laurent_square (j : ℕ) :
    (LaurentPolynomial.eval₂ (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w))
      (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau)).comp
      (ActualQuadraticThetaDivisor.forward D (D.V.sectFin w) htwo hb) =
    (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w)).comp
      (sourcePolynomialEval h27 D htwo w hw hb z tau htau j) := by
  change (LaurentPolynomial.eval₂ (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w))
      (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau)).comp
      (GateANodePolynomialForward.forward (Integers D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb)) = _
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, GateANodePolynomialForward.forward,
      MvPolynomial.eval₂Hom_C, LaurentPolynomial.eval₂_C, sourcePolynomialEval, RingHom.id_apply]
  · intro i
    fin_cases i
    · change ((LaurentPolynomial.eval₂ (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w))
        (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau)).comp
          (GateANodePolynomialForward.forward (Integers D (D.V.sectFin w))
            (parameter D (D.V.sectFin w) htwo hb))) (MvPolynomial.X (0 : Fin 2)) =
        ((algebraMap (Integers D (D.V.sectFin w)) (K h27 D w)).comp
          (sourcePolynomialEval h27 D htwo w hw hb z tau htau j)) (MvPolynomial.X (0 : Fin 2))
      have hl := congrArg (LaurentPolynomial.eval₂
        (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w))
        (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau))
        (forward_X0 (Integers D (D.V.sectFin w)) (parameter D (D.V.sectFin w) htwo hb))
      have he : LaurentPolynomial.eval₂ (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w))
          (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau) (LaurentPolynomial.T 1) =
            fixedChartX h27 D htwo w z tau j := by
        rw [LaurentPolynomial.eval₂_T, zpow_one]
        exact originalChartUnit_val h27 D htwo w z tau j
      have hr := MvPolynomial.eval₂Hom_X' (RingHom.id (Integers D (D.V.sectFin w)))
        (sourcePolynomialPoint h27 D htwo w hw hb z tau htau j) (0 : Fin 2)
      exact (hl.trans he).trans
        (congrArg (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w)) hr).symm
    · change ((LaurentPolynomial.eval₂ (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w))
        (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau)).comp
          (GateANodePolynomialForward.forward (Integers D (D.V.sectFin w))
            (parameter D (D.V.sectFin w) htwo hb))) (MvPolynomial.X (1 : Fin 2)) =
        ((algebraMap (Integers D (D.V.sectFin w)) (K h27 D w)).comp
          (sourcePolynomialEval h27 D htwo w hw hb z tau htau j)) (MvPolynomial.X (1 : Fin 2))
      have hl := congrArg (LaurentPolynomial.eval₂
        (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w))
        (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau))
        (forward_X1 (Integers D (D.V.sectFin w)) (parameter D (D.V.sectFin w) htwo hb))
      have he : LaurentPolynomial.eval₂ (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w))
          (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau)
          (LaurentPolynomial.C (parameter D (D.V.sectFin w) htwo hb) * LaurentPolynomial.T (-1)) =
            fixedChartY h27 D htwo w z tau j := by
        rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_neg_one,
          Units.val_inv_eq_inv_val]
        change Iut.qrootOf D (D.V.sectFin w) *
          (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau : K h27 D w)⁻¹ = _
        rw [originalChartUnit_val, fixedChartY, div_eq_mul_inv]
      have hr := MvPolynomial.eval₂Hom_X' (RingHom.id (Integers D (D.V.sectFin w)))
        (sourcePolynomialPoint h27 D htwo w hw hb z tau htau j) (1 : Fin 2)
      exact (hl.trans he).trans
        (congrArg (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w)) hr).symm

/-- Exact source localEquation at chart -j is the ORIGINAL tau Laurent scalar. -/
theorem original_tau_laurent_value (j : ℕ) :
    LaurentPolynomial.eval₂ (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w))
      (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau)
      (ActualQuadraticThetaDivisor.forward D (D.V.sectFin w) htwo hb
        (ActualQuadraticThetaDivisor.localEquation D (D.V.sectFin w) htwo hb (-(j : ℤ)))) =
      (originalTauScalar h27 D htwo w z tau j : K h27 D w) := by
  rw [ActualQuadraticThetaDivisor.forward_localEquation, map_mul,
    LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
  change Iut.qrootOf D (D.V.sectFin w) ^ (((-(j : ℤ) + 1)^2).toNat) *
      (((chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau) ^
        (-(2 * (-(j : ℤ)) + 1)) : (K h27 D w)ˣ) : K h27 D w) = _
  rw [← zpow_natCast, ActualQuadraticThetaDivisor.square_toNat]
  simpa only [originalTauScalar, tauAt, tauLaurent, Units.val_mul,
    Units.val_zpow_eq_zpow_val, qrootUnit, Units.val_mk0]

/-- The actual completed-node map evaluates the literal ORIGINAL tau polynomial,
with no replacement local function or assumed desired scalar value. -/
theorem native_tau_polynomial (j : ℕ) :
    ((originalNodeEval h27 D htwo w hw hb prime z tau htau j
      (nodePolynomialMap (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb)
        (ActualQuadraticThetaDivisor.localEquation D (D.V.sectFin w) htwo hb (-(j : ℤ)))) :
      GateANativeThetaCompletedIntegers.CompletedIntegers prime) : ℂ_[prime]) =
    baseFieldMap D (D.V.sectFin w) prime (originalTauScalar h27 D htwo w z tau j : K h27 D w) := by
  let p := ActualQuadraticThetaDivisor.localEquation D (D.V.sectFin w) htwo hb (-(j : ℤ))
  have hp := RingHom.congr_fun (original_polynomial_commutes h27 D htwo w hw hb prime z tau htau j) p
  change originalNodeEval h27 D htwo w hw hb prime z tau htau j
      (nodePolynomialMap (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        (parameter D (D.V.sectFin w) htwo hb) p) =
    originalIntegerMap D (D.V.sectFin w) prime (sourcePolynomialEval h27 D htwo w hw hb z tau htau j p) at hp
  have hf := RingHom.congr_fun (original_polynomial_laurent_square h27 D htwo w hw hb z tau htau j) p
  change LaurentPolynomial.eval₂ (algebraMap (Integers D (D.V.sectFin w)) (K h27 D w))
      (chartUnit D.ℓ j (qrootUnit D htwo (D.V.sectFin w)) z.val tau)
      (ActualQuadraticThetaDivisor.forward D (D.V.sectFin w) htwo hb p) =
    algebraMap (Integers D (D.V.sectFin w)) (K h27 D w)
      (sourcePolynomialEval h27 D htwo w hw hb z tau htau j p) at hf
  rw [show p = ActualQuadraticThetaDivisor.localEquation D (D.V.sectFin w) htwo hb (-(j : ℤ)) from rfl,
    original_tau_laurent_value] at hf
  change ((originalNodeEval h27 D htwo w hw hb prime z tau htau j
    (nodePolynomialMap (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
      (parameter D (D.V.sectFin w) htwo hb) p) :
    GateANativeThetaCompletedIntegers.CompletedIntegers prime) : ℂ_[prime]) = _
  rw [hp, ← baseFieldMap_integer]
  exact congrArg (baseFieldMap D (D.V.sectFin w) prime) hf.symm

end Iut.SourceFaithful.GateANativeThetaOriginalTauEvaluation
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalTauEvaluation.original_polynomial_laurent_square
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalTauEvaluation.original_tau_laurent_value
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalTauEvaluation.native_tau_polynomial
