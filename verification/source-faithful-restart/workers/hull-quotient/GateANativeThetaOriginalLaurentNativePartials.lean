import GateANativeThetaOriginalLaurentCoefficients
import GateANativeThetaOriginalCoarseNodePoint
import GateANativeThetaOriginalEmbeddingContinuity

/-! SOURCE ONLY. Explicit finite-polynomial evaluation through the ACTUAL
original coarse point and retained coefficient map. Fundamental block j<ell;
no chart0 assertion for arbitrary j. No formal model equivalence is an input. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalLaurentNativePartials
open NumberField Iut.LocalConstruct FormalSpectrum
open ActualHolomorphicPrimeStrip ActualOriginalThetaQEvaluationPoints ActualNativeTateBase
open GateANativeThetaOriginalLaurentCoefficients GateANativeThetaOriginalLaurentFamilies
open GateANativeThetaOriginalMarkedCoordinate GateANativeThetaOriginalCoarseNodePoint
open GateANativeThetaOriginalNodeEvaluation GateANativeThetaOriginalChartContraction
open GateANativeThetaOriginalEmbeddingBounds GateANativeThetaLaurentFormalSection
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w∈D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (prime : Nat.Primes) [Fact (residueChar (D.V.sectFin w)=prime)]
  (z : rootFiber D htwo (D.V.sectFin w)) (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

def originalPartialEval (j : ℕ) (hj : j<D.ℓ) :
    RestrictedPowerSeries (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w)) 2 →+* ℂ_[prime] :=
  (NormedField.valuation (K := ℂ_[prime])).integer.subtype.comp
    ((originalCoarsePoint h27 D htwo w hw hb prime z tau htau j hj).comp
      (annulusMk (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))
        ((parameter D (D.V.sectFin w) htwo hb)^D.ℓ)).toRingHom)

theorem originalPartialEval_base (j : ℕ) (hj : j<D.ℓ) (a : Integers D (D.V.sectFin w)) :
    originalPartialEval h27 D htwo w hw hb prime z tau htau j hj (algebraMap _ _ a) =
      baseFieldMap D (D.V.sectFin w) prime (a : K h27 D w) := by
  change ((originalCoarsePoint h27 D htwo w hw hb prime z tau htau j hj
    (annulusMk _ _ _ (algebraMap _ _ a)) : GateANativeThetaCompletedIntegers.CompletedIntegers prime) : ℂ_[prime]) = _
  rw [AlgHom.commutes]
  change ((originalNodeEval h27 D htwo w hw hb prime z tau htau j
    (contractionMap _ _ _ _ _ _ (algebraMap _ _ a)) :
      GateANativeThetaCompletedIntegers.CompletedIntegers prime) : ℂ_[prime]) = _
  rw [contractionMap_base,originalNodeEval_base]
  exact (baseFieldMap_integer D (D.V.sectFin w) prime a).symm

theorem originalPartialEval_X (j : ℕ) (hj : j<D.ℓ) :
    originalPartialEval h27 D htwo w hw hb prime z tau htau j hj
      (annulusX (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))) =
      baseFieldMap D (D.V.sectFin w) prime (fixedEllCoordinate h27 D htwo w z tau j : K h27 D w) :=
  originalCoarsePoint_X h27 D htwo w hw hb prime z tau htau j hj

theorem originalPartialEval_Y (j : ℕ) (hj : j<D.ℓ) :
    originalPartialEval h27 D htwo w hw hb prime z tau htau j hj
      (annulusY (Integers D (D.V.sectFin w)) (maximalIdeal D (D.V.sectFin w))) =
      baseFieldMap D (D.V.sectFin w) prime
        ((Iut.qrootOf D (D.V.sectFin w))^D.ℓ/(fixedEllCoordinate h27 D htwo w z tau j : K h27 D w)) :=
  originalCoarsePoint_Y h27 D htwo w hw hb prime z tau htau j hj

private theorem negative_term {F : Type*} [Field F] (a b Q u : F)
    (hQ : Q≠0) (hu : u≠0) (n : ℕ) :
    (a*(b/Q^n))*(Q/u)^n=a*b*u^(-(n : ℤ)) := by
  rw [div_pow,zpow_neg,zpow_natCast]
  field_simp [hQ,hu]
  <;> ring

private theorem map_partial_actual
    (cplus cminus : ℕ→Integers D (D.V.sectFin w)) (bp bm : ℕ→K h27 D w)
    (hp : ∀ n,(cplus n : K h27 D w)=bp n)
    (hm : ∀ n,(cminus n : K h27 D w)=bm n)
    (j : ℕ) (hj : j<D.ℓ) (M : ℕ) :
    originalPartialEval h27 D htwo w hw hb prime z tau htau j hj
      (partial cplus cminus (annulusX _ _) (annulusY _ _) M) =
    baseFieldMap D (D.V.sectFin w) prime
      ((∑ n ∈ Finset.range M,bp n*(fixedEllCoordinate h27 D htwo w z tau j : K h27 D w)^n)+
        ∑ n ∈ Finset.range M,bm (n+1)*
          ((Iut.qrootOf D (D.V.sectFin w))^D.ℓ/(fixedEllCoordinate h27 D htwo w z tau j : K h27 D w))^(n+1)) := by
  simp only [partial,map_add,map_sum,map_mul,map_pow,originalPartialEval_base,
    originalPartialEval_X,originalPartialEval_Y,hp,hm]

/-- Exact finite original Laurent partials through the constructed point, including negative signs. -/
theorem originalX_partial (j : ℕ) (hj : j<D.ℓ) (M : ℕ) :
    originalPartialEval h27 D htwo w hw hb prime z tau htau j hj
      (partial (xPlus h27 D htwo w hb) (xMinus h27 D htwo w hb) (annulusX _ _) (annulusY _ _) M) =
    baseFieldMap D (D.V.sectFin w) prime
      ((∑ n ∈ Finset.range M,(Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*
        originalXcoeff h27 D htwo w hb n*(fixedEllCoordinate h27 D htwo w z tau j : K h27 D w)^n)+
      ∑ n ∈ Finset.range M,(Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*
        originalXcoeff h27 D htwo w hb (-((n+1 : ℕ) : ℤ))*
          (fixedEllCoordinate h27 D htwo w z tau j : K h27 D w)^(-((n+1 : ℕ) : ℤ))) := by
  have hp := map_partial_actual h27 D htwo w hw hb prime z tau htau
    (xPlus h27 D htwo w hb) (xMinus h27 D htwo w hb)
    (fun n => (Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*
      originalXcoeff h27 D htwo w hb n)
    (fun n => (Iut.qrootOf D (D.V.sectFin w))^(scaleLevel h27 D htwo w hb)*
      (originalXcoeff h27 D htwo w hb (-(n : ℤ))/
        ((GateAFiniteThetaDivisionSourceLift.divisionSourceParameter h27 D htwo w hb).q : K h27 D w)^n))
    (fun n => rfl) (xMinus_value h27 D htwo w hb) j hj M
  rw [hp]
  apply congrArg (baseFieldMap D (D.V.sectFin w) prime)
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [← divisionParameter_q_coe h27 D htwo w hb]
  exact negative_term _ _ _ _ (GateAFiniteThetaDivisionSourceLift.divisionSourceParameter h27 D htwo w hb).q.ne_zero
    (fixedEllCoordinate h27 D htwo w z tau j).ne_zero (n+1)

end Iut.SourceFaithful.GateANativeThetaOriginalLaurentNativePartials
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentNativePartials.originalPartialEval
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentNativePartials.originalPartialEval_base
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentNativePartials.originalPartialEval_X
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentNativePartials.originalPartialEval_Y
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalLaurentNativePartials.originalX_partial
