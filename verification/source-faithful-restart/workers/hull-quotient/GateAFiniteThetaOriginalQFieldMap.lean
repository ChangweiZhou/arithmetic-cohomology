import GateAFiniteThetaModelFunctionField
import GateAFiniteThetaFractionInjectivity
import GateAFiniteThetaDivisionSourceLift
import GateAFiniteThetaOriginalModelMap
import ActualOriginalThetaDivisionChartFieldEquiv

/-! SOURCE ONLY. Original QFieldX embedding from CONSTRUCTED coefficient map,
corrected u² source, original model change and the existing marked field
isomorphism. This is a component field construction, NOT identification of the
whole original formal cover: all other components/Galois descent stay owed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaOriginalQFieldMap
open TateCurvesTheta GateAFiniteThetaCoordinateEvaluation
open GateAFiniteThetaActualPowerFractions GateAFiniteThetaPuncturedEvaluation
section Values
variable {k : Type*} [NormedField k] [CompleteSpace k] [IsUltrametricDist k]

/-- Derived scalar relation for the SAME constructed numerator tuple. -/
lemma clearedRelation_from_values (T C : TateParameter k) (h12 : (12 : k) ≠ 0)
    (m : ℕ) (A B D : WeierstrassCurve.Affine.CoordinateRing (Curve C)) (hD : D ≠ 0)
    (hd : ∀ u : OffOrbit C, evaluationAlg C h12 D u =
      T.theta (-(u.1^m))^2 / C.theta (-u.1)^(m*2))
    (hcoords : ∀ u : OffOrbit C,
      (∀ a : ℤ, (T.q : k)^a * ((u.1^m : kˣ) : k) ≠ 1) →
      evaluationAlg C h12 A u = T.X (u.1^m)*evaluationAlg C h12 D u ∧
      evaluationAlg C h12 B u = T.Y (u.1^m)*evaluationAlg C h12 D u^2) :
    GateAKernels.TateFraction.clearedRel T.tateCurve A B D = 0 := by
  let ev := restrictedEvaluation C h12 D
  let X : ({u : OffOrbit C // evaluationAlg C h12 D u ≠ 0} → k) := fun u => T.X (u.1.1^m)
  let Y : ({u : OffOrbit C // evaluationAlg C h12 D u ≠ 0} → k) := fun u => T.Y (u.1.1^m)
  have hu (u : {u : OffOrbit C // evaluationAlg C h12 D u ≠ 0}) :
      ∀ a : ℤ, (T.q : k)^a * ((u.1.1^m : kˣ) : k) ≠ 1 := by
    apply offOrbit_of_theta_neg_ne_zero T
    intro hz
    apply u.2
    rw [hd,hz,zero_pow (by decide : 2 ≠ 0),zero_div]
  have hc : GateAKernels.TateFraction.cubicAt T.tateCurve X Y=0 := by
    funext u
    have he := (T.tateCurve_equation_iff _ _).mp (T.tatePoint_mem' h12 (hu u))
    change GateAKernels.TateFraction.cubicAt T.tateCurve (X u) (Y u)=0
    simp only [GateAKernels.TateFraction.cubicAt,Algebra.algebraMap_self_apply,
      TateParameter.tateCurve_a₁,TateParameter.tateCurve_a₂,TateParameter.tateCurve_a₃,
      TateParameter.tateCurve_a₄,TateParameter.tateCurve_a₆,one_mul,zero_mul,add_zero]
    dsimp [X,Y]
    linear_combination he
  have hA : ev A=X*ev D := by
    funext u
    exact (hcoords u.1 (hu u)).1
  have hB : ev B=Y*ev D^2 := by
    funext u
    exact (hcoords u.1 (hu u)).2
  exact GateAKernels.TateFraction.clearedRel_eq_zero_of_eval T.tateCurve C.tateCurve A B D
    ev (restrictedEvaluation_injective C h12 D hD) X Y hc hA hB
end Values

open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualInitialThetaGaussianPilot ActualOriginalThetaQEvaluationPoints
open GateAFiniteThetaOriginalSourceParameter GateAFiniteThetaDivisionSourceLift
open GateAFiniteThetaOriginalPowerMap GateAFiniteThetaFractionInjectivity
open GateAFiniteThetaModelFunctionField GateATateModel
open ActualOriginalThetaDivisionChartFieldEquiv
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

include hw z tau htau in
/-- No externally supplied original field embedding: compose the actual
coefficient-derived map, literal model change, and ORIGINAL markedFieldEquiv. -/
theorem exists_originalQFieldMap (j : ℕ) :
    ∃ d : WeierstrassCurve.Affine.CoordinateRing (Curve (divisionSourceParameter h27 D htwo w hb)),
      d ≠ 0 ∧ Nonempty
        (Iut.Anabelian.Genuine.QFieldX (localCurve h27 D w).E (localCurve h27 D w).level →ₐ[K h27 D w]
          FractionRing (Localization.Away d)) := by
  let T := (localTate h27 D w hw).t
  let C := divisionSourceParameter h27 D htwo w hb
  have hroot : C.q^(2*1)=T.q := by
    simpa only [Nat.mul_one] using divisionSourceParameter_square h27 D htwo w hw hb z
  have h12 : (12 : K h27 D w) ≠ 0 := by norm_num
  obtain ⟨A,B,d,hd,hvals⟩ := exists_actual_power_fractions T C 1 (by decide) hroot h12
  let u0 := divisionWitness h27 D htwo w hw hb z tau htau j
  have hu0 := power_offOrbit T 1 _
    (originalMarked_not_divisionCusp h27 D htwo w hw hb z tau htau j)
  have hD : d ≠ 0 := by
    intro hz
    exact (hvals u0 hu0).1 (by simp [hz])
  have hc : GateAKernels.TateFraction.clearedRel T.tateCurve A B d=0 :=
    clearedRelation_from_values T C h12 2 A B d hD hd (fun u hu => (hvals u hu).2)
  let ψT := actual_functionFieldMap T C 2 (by decide) hroot h12 A B d hc hD hd
    (fun u hu => (hvals u hu).2)
  letI : IsDomain (Localization.Away d) := IsLocalization.Away.isDomain _ hD
  let ψE := modelFunctionFieldMap (localCurve h27 D w).E
    (modelChange h27 D w hw) T.tateCurve (modelChange_smul h27 D w hw) ψT
  exact ⟨d,hD,⟨ψE.comp (markedFieldEquiv (localCurve h27 D w).E
    (localCurve h27 D w).level).symm.toAlgHom⟩⟩

end Iut.SourceFaithful.GateAFiniteThetaOriginalQFieldMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalQFieldMap.exists_originalQFieldMap
