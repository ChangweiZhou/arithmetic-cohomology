import GateAFiniteThetaOriginalPowerMap
import GateAGraphCharacter
import Iut.Cor312.ThetaData.VariableChangePoint

/-! SOURCE ONLY: transport the actual power-map fractions through the ORIGINAL
Tate model change, preserving denominator and source cusp locus. No equality
between this curve ring and the native orbifold integral closure is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaOriginalModelMap
open TateCurvesTheta Iut.Anabelian
open GateAFiniteThetaCoordinateEvaluation GateAFiniteThetaPuncturedEvaluation
open GateAFiniteThetaActualPowerFractions
section Generic
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- Actual source coordinate fractions in the original Weierstrass model.
The relation is derived on SAME actual cusp complement via equation_vc. -/
theorem exists_modelChangedPowerMap (T C : TateParameter K) (N : ℕ)
    (hN : 0 < N) (hroot : C.q^(2*N)=T.q) (h12 : (12 : K) ≠ 0)
    (u0 : OffOrbit C)
    (hu0 : ∀ k : ℤ, (T.q : K)^k * ((u0.1^(2*N) : Kˣ) : K) ≠ 1)
    (W : WeierstrassCurve K) (V : WeierstrassCurve.VariableChange K)
    (hV : V • W = T.tateCurve) :
    ∃ A0 B0 D : WeierstrassCurve.Affine.CoordinateRing (Curve C), D ≠ 0 ∧
      ∃ g : W.toAffine.CoordinateRing →ₐ[K] Localization.Away D,
        g (GateAKernels.TateFraction.xGen W) = GateAKernels.TateFraction.xFrac C.tateCurve A0 D ∧
        g (GateAKernels.TateFraction.yGen W) = GateAKernels.TateFraction.yFrac C.tateCurve B0 D := by
  obtain ⟨A,B,D,hd,hvals⟩ := exists_actual_power_fractions T C N hN hroot h12
  let R := WeierstrassCurve.Affine.CoordinateRing (Curve C)
  let A0 : R := algebraMap K R ((V.u : K)^2)*A + algebraMap K R V.r*D
  let B0 : R := algebraMap K R ((V.u : K)^3)*B +
    algebraMap K R ((V.u : K)^2*V.s)*A*D + algebraMap K R V.t*D^2
  have hD : D ≠ 0 := by
    intro hz
    exact (hvals u0 hu0).1 (by simp [hz])
  let ev := restrictedEvaluation C h12 D
  let X : ({u : OffOrbit C // evaluationAlg C h12 D u ≠ 0} → K) :=
    fun u => (V.u : K)^2*T.X (u.1.1^(2*N)) + V.r
  let Y : ({u : OffOrbit C // evaluationAlg C h12 D u ≠ 0} → K) :=
    fun u => (V.u : K)^3*T.Y (u.1.1^(2*N)) +
      (V.u : K)^2*V.s*T.X (u.1.1^(2*N)) + V.t
  have hu (u : {u : OffOrbit C // evaluationAlg C h12 D u ≠ 0}) :
      ∀ k : ℤ, (T.q : K)^k * ((u.1.1^(2*N) : Kˣ) : K) ≠ 1 := by
    apply offOrbit_of_theta_neg_ne_zero T
    intro hz
    apply u.2
    rw [hd,hz,zero_pow (by decide : 2 ≠ 0),zero_div]
  have hc : GateAKernels.TateFraction.cubicAt W X Y = 0 := by
    funext u
    have he : W.toAffine.Equation (X u) (Y u) := by
      apply (equation_vc V W (X u) (Y u)).mpr
      dsimp [X,Y]
      rw [vcX_of,vcY_of,hV]
      exact T.tatePoint_mem' h12 (hu u)
    change GateAKernels.TateFraction.cubicAt W (X u) (Y u) = 0
    simpa only [GateAKernels.TateFraction.cubicAt,Algebra.algebraMap_self_apply]
      using (WeierstrassCurve.Affine.equation_iff' _ _).mp he
  have hscalar (u : OffOrbit C) (a : K) : evaluationAlg C h12 (algebraMap K R a) u = a := by
    change evaluation C h12 (algebraMap K R a) u = a
    exact evaluation_algebraMap C h12 a u
  have hA0 : ev A0 = X * ev D := by
    funext u
    change evaluationAlg C h12 A0 u.1 = X u * evaluationAlg C h12 D u.1
    dsimp [A0,X]
    simp only [map_add,map_mul,AlgHom.commutes,Pi.add_apply,Pi.mul_apply,
      Pi.algebraMap_apply,Algebra.algebraMap_self_apply,hscalar]
    rw [(hvals u.1 (hu u)).2.1]
    ring
  have hB0 : ev B0 = Y * ev D^2 := by
    funext u
    change evaluationAlg C h12 B0 u.1 = Y u * evaluationAlg C h12 D u.1^2
    dsimp [B0,Y]
    simp only [map_add,map_mul,map_pow,AlgHom.commutes,Pi.add_apply,Pi.mul_apply,
      Pi.pow_apply,Pi.algebraMap_apply,Algebra.algebraMap_self_apply,hscalar]
    rw [(hvals u.1 (hu u)).2.1,(hvals u.1 (hu u)).2.2]
    ring
  have hrel := GateAKernels.TateFraction.clearedRel_eq_zero_of_eval W C.tateCurve A0 B0 D
    ev (restrictedEvaluation_injective C h12 D hD) X Y hc hA0 hB0
  refine ⟨A0,B0,D,hD,GateAKernels.TateFraction.fractionMap W C.tateCurve A0 B0 D hrel hD,?_,?_⟩
  · exact GateAKernels.TateFraction.fractionMap_xGen W C.tateCurve A0 B0 D hrel hD
  · exact GateAKernels.TateFraction.fractionMap_yGen W C.tateCurve A0 B0 D hrel hD

end Generic

open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualInitialThetaGaussianPilot ActualOriginalThetaQEvaluationPoints
open GateAFiniteThetaOriginalSourceParameter GateAFiniteThetaOriginalPowerMap
open GateANativeThetaOriginalMarkedCoordinate GateATateModel
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

include hw z tau htau in
/-- ORIGINAL localCurve.E model, original root and literal scalar witness;
no arbitrary model-equivalence premise is introduced. -/
theorem exists_originalModelPowerMap (j : ℕ) :
    ∃ A0 B0 d : WeierstrassCurve.Affine.CoordinateRing
        (Curve (sourceParameter h27 D htwo w hb)), d ≠ 0 ∧
      ∃ g : (localCurve h27 D w).E.toAffine.CoordinateRing →ₐ[K h27 D w] Localization.Away d,
        g (GateAKernels.TateFraction.xGen (localCurve h27 D w).E) =
          GateAKernels.TateFraction.xFrac (sourceParameter h27 D htwo w hb).tateCurve A0 d ∧
        g (GateAKernels.TateFraction.yGen (localCurve h27 D w).E) =
          GateAKernels.TateFraction.yFrac (sourceParameter h27 D htwo w hb).tateCurve B0 d := by
  exact exists_modelChangedPowerMap (localTate h27 D w hw).t
    (sourceParameter h27 D htwo w hb) D.ℓ D.prime.ℓ_prime.pos
    (sourceParameter_power h27 D htwo w hw hb z) (by norm_num)
    (originalWitness h27 D htwo w hw hb z tau htau j)
    (power_offOrbit (localTate h27 D w hw).t D.ℓ _
      (originalMarked_not_cusp h27 D htwo w hw hb z tau htau j))
    (localCurve h27 D w).E (modelChange h27 D w hw) (modelChange_smul h27 D w hw)

end Iut.SourceFaithful.GateAFiniteThetaOriginalModelMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalModelMap.exists_modelChangedPowerMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalModelMap.exists_originalModelPowerMap
