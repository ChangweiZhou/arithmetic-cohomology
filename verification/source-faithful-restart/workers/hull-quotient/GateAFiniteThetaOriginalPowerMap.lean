import GateAFiniteThetaOriginalSourceParameter
import GateAFiniteThetaActualPowerFractions

/-! SOURCE ONLY. Bind the algebraic power-map construction to the SAME retained
source parameter and literal fixedell marked scalar. No model or tempered
marked-fibre comparison is inferred from this coordinate algebra map. -/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaOriginalPowerMap
open TateCurvesTheta
open GateAFiniteThetaCoordinateEvaluation GateAFiniteThetaSourcePunctures
open GateAFiniteThetaOriginalSourceParameter GateAFiniteThetaActualPowerFractions
section Generic
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

lemma power_offOrbit (T : TateParameter K) (N : ℕ) (u : Kˣ)
    (hu : ¬ sourceCusp T N u) :
    ∀ k : ℤ, (T.q : K)^k * ((u^(2*N) : Kˣ) : K) ≠ 1 := by
  intro k hk
  have he := congrArg (fun x : K => (T.q : K)^(-k)*x) hk
  apply hu
  refine ⟨-k,?_⟩
  simpa only [Units.val_pow_eq_pow_val,← mul_assoc,← zpow_add₀ (Units.ne_zero T.q),
    neg_add_cancel,zpow_zero,one_mul,mul_one] using he

lemma source_offOrbit (T C : TateParameter K) (N : ℕ)
    (hroot : C.q^(2*N)=T.q) (u : Kˣ) (hu : ¬ sourceCusp T N u) :
    ∀ k : ℤ, (C.q : K)^k * (u : K) ≠ 1 := by
  intro k hk
  have he := congrArg (fun x : K => (C.q : K)^(-k)*x) hk
  have heq : (u : K)=(C.q : K)^(-k) := by
    simpa only [← mul_assoc,← zpow_add₀ (Units.ne_zero C.q),neg_add_cancel,
      zpow_zero,one_mul,mul_one] using he
  apply hu
  refine ⟨-k,?_⟩
  rw [heq]
  have hp : ((C.q : K)^(-k))^(2*N)=((C.q : K)^(2*N))^(-k) := by
    rw [← zpow_natCast,← zpow_mul,mul_comm (-k),zpow_mul,zpow_natCast]
  rw [hp]
  apply congrArg (fun x : K => x^(-k))
  simpa only [Units.val_pow_eq_pow_val] using
    congrArg (fun x : Kˣ => (x : K)) hroot

end Generic

open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualInitialThetaGaussianPilot ActualOriginalThetaQEvaluationPoints
open GateANativeThetaOriginalMarkedCoordinate
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

/-- No arbitrary cusp-free witness: use literal original tau^ell*z^j. -/
def originalWitness (j : ℕ) : OffOrbit (sourceParameter h27 D htwo w hb) :=
  ⟨fixedEllCoordinate h27 D htwo w z tau j,
    source_offOrbit (localTate h27 D w hw).t (sourceParameter h27 D htwo w hb) D.ℓ
      (sourceParameter_power h27 D htwo w hw hb z) _
      (originalMarked_not_cusp h27 D htwo w hw hb z tau htau j)⟩

include z tau htau in
/-- ORIGINAL fixedell source-to-target coordinate algebra, including actual
X/Y fraction formulas. Native orbifold/model/path comparison remains separate. -/
theorem exists_originalPowerAlgebraMap (j : ℕ) :
    ∃ A B d : WeierstrassCurve.Affine.CoordinateRing
        (Curve (sourceParameter h27 D htwo w hb)), d ≠ 0 ∧
      ∃ g : WeierstrassCurve.Affine.CoordinateRing (Curve (localTate h27 D w hw).t) →ₐ[K h27 D w]
        Localization.Away d,
        g (GateAKernels.TateFraction.xGen (localTate h27 D w hw).t.tateCurve) =
          GateAKernels.TateFraction.xFrac (sourceParameter h27 D htwo w hb).tateCurve A d ∧
        g (GateAKernels.TateFraction.yGen (localTate h27 D w hw).t.tateCurve) =
          GateAKernels.TateFraction.yFrac (sourceParameter h27 D htwo w hb).tateCurve B d := by
  exact exists_actualPowerAlgebraMap (localTate h27 D w hw).t
    (sourceParameter h27 D htwo w hb) D.ℓ D.prime.ℓ_prime.pos
    (sourceParameter_power h27 D htwo w hw hb z) (by norm_num)
    (originalWitness h27 D htwo w hw hb z tau htau j)
    (power_offOrbit (localTate h27 D w hw).t D.ℓ _
      (originalMarked_not_cusp h27 D htwo w hw hb z tau htau j))

end Iut.SourceFaithful.GateAFiniteThetaOriginalPowerMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalPowerMap.originalWitness
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalPowerMap.exists_originalPowerAlgebraMap
