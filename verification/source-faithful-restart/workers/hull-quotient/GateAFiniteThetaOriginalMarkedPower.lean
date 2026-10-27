import GateAFiniteThetaDivisionSourceLift
import GateAFiniteThetaOriginalQFieldMap
import GateAFiniteThetaLocalizedEvaluation
import ActualOriginalThetaResidueConstruction
import ActualOriginalThetaDivisionChartOpenCriterion

/-! SOURCE ONLY. The corrected source power map has the literal original
elliptic marking, not the auxiliary fixed two-torsion projection. These are
point equations on the original Tate uniformization; algebraic-model,
TempObj and markedGamma comparisons are NOT inferred. -/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaOriginalMarkedPower
attribute [local instance low] Classical.propDecidable
open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualInitialThetaGaussianPilot ActualOriginalThetaQEvaluationPoints
open GateAFiniteThetaDivisionSourceLift GateANativeThetaOriginalMarkedCoordinate
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

/-- The actual scalar witness on the corrected source projects to the
ORIGINAL j-th elliptic point via u², preserving z and its original label. -/
theorem divisionWitness_to_originalPoint (j : ℕ) :
    (localTate h27 D w hw).ofUnit
      ((divisionWitness h27 D htwo w hw hb z tau htau j).1^2) =
      evaluationPoint h27 D htwo w hw z j := by
  change (localTate h27 D w hw).ofUnit
    (fixedEllCoordinate h27 D htwo w z tau j^2) =
    (localTate h27 D w hw).ofUnit (evaluationUnit h27 D htwo w z j)
  rw [fixedEllCoordinate_square h27 D htwo w z tau htau j]

/-- All original labels lie above the SAME original mu-minus base point;
this is the [ell] projection of the derived u² point, not an assumed fibre. -/
theorem divisionWitness_over_original_commonBase (j : ℕ) :
    D.ℓ • (localTate h27 D w hw).ofUnit
      ((divisionWitness h27 D htwo w hw hb z tau htau j).1^2) =
      muMinus h27 D w hw := by
  rw [divisionWitness_to_originalPoint h27 D htwo w hw hb z tau htau j]
  exact evaluationPoint_over_muMinus h27 D htwo w hw hb z j

/-- ONE coefficient-derived affine map works at ALL original labels. Its
actual localized evaluation equals the literal original target-point
coordinate evaluation, rather than a separately assumed marking square. -/
theorem exists_commonOriginalMarkedFractionMap :
    ∃ d : WeierstrassCurve.Affine.CoordinateRing
      (GateAFiniteThetaCoordinateEvaluation.Curve (divisionSourceParameter h27 D htwo w hb)),
      d ≠ 0 ∧ ∃ g : WeierstrassCurve.Affine.CoordinateRing
        (GateAFiniteThetaCoordinateEvaluation.Curve (localTate h27 D w hw).t) →ₐ[K h27 D w]
        Localization.Away d,
        ∀ j : ℕ, ∃ hdj : GateAFiniteThetaCoordinateEvaluation.evaluationAlg
          (divisionSourceParameter h27 D htwo w hb) (by norm_num : (12 : K h27 D w) ≠ 0)
          d (divisionWitness h27 D htwo w hw hb z tau htau j) ≠ 0,
          ∃ v : GateAFiniteThetaCoordinateEvaluation.OffOrbit (localTate h27 D w hw).t,
          v.1 = evaluationUnit h27 D htwo w z j ∧
          (GateAFiniteThetaLocalizedEvaluation.localizedEvaluation
            (divisionSourceParameter h27 D htwo w hb) (by norm_num) d
            (divisionWitness h27 D htwo w hw hb z tau htau j) hdj).comp g =
              GateAFiniteThetaLocalizedEvaluation.pointEvaluation
                (localTate h27 D w hw).t (by norm_num) v := by
  let T := (localTate h27 D w hw).t
  let C := divisionSourceParameter h27 D htwo w hb
  have h12 : (12 : K h27 D w) ≠ 0 := by norm_num
  have hroot : C.q^(2*1)=T.q := by
    simpa only [Nat.mul_one] using divisionSourceParameter_square h27 D htwo w hw hb z
  obtain ⟨A,B,d,hd,hvals⟩ :=
    GateAFiniteThetaActualPowerFractions.exists_actual_power_fractions T C 1 (by decide) hroot h12
  let u (j : ℕ) := divisionWitness h27 D htwo w hw hb z tau htau j
  have hu (j : ℕ) := GateAFiniteThetaOriginalPowerMap.power_offOrbit T 1 _
    (originalMarked_not_divisionCusp h27 D htwo w hw hb z tau htau j)
  have hD : d ≠ 0 := by
    intro hz
    exact (hvals (u 0) (hu 0)).1 (by simp [hz])
  have hc := GateAFiniteThetaOriginalQFieldMap.clearedRelation_from_values
    T C h12 2 A B d hD hd (fun v hv => (hvals v hv).2)
  let g := GateAKernels.TateFraction.fractionMap T.tateCurve C.tateCurve A B d hc hD
  refine ⟨d,hD,g,fun j => ?_⟩
  let v : GateAFiniteThetaCoordinateEvaluation.OffOrbit T := ⟨(u j).1^2,hu j⟩
  refine ⟨(hvals (u j) (hu j)).1,v,?_,?_⟩
  · exact fixedEllCoordinate_square h27 D htwo w z tau htau j
  · exact GateAFiniteThetaLocalizedEvaluation.localizedEvaluation_fractionMap
      T C h12 A B d hc hD (u j) (hvals (u j) (hu j)).1 v
      (hvals (u j) (hu j)).2.1 (hvals (u j) (hu j)).2.2

include hb tau htau in
/-- The affine model formulas retained by the constructed ring map are
EXACTLY the coordinates of the ORIGINAL evaluationPoint, including every
original variable-change coefficient. No point/model comparison is assumed. -/
theorem original_evaluationPoint_modelCoordinates (j : ℕ) :
    Iut.Anabelian.ptX (evaluationPoint h27 D htwo w hw z j) =
      ((localTate h27 D w hw).C.u : K h27 D w)^2 *
        (localTate h27 D w hw).t.X (evaluationUnit h27 D htwo w z j)+
        (localTate h27 D w hw).C.r ∧
    Iut.Anabelian.ptY (evaluationPoint h27 D htwo w hw z j) =
      ((localTate h27 D w hw).C.u : K h27 D w)^3 *
        (localTate h27 D w hw).t.Y (evaluationUnit h27 D htwo w z j)+
      ((localTate h27 D w hw).C.u : K h27 D w)^2 *
        (localTate h27 D w hw).C.s *
        (localTate h27 D w hw).t.X (evaluationUnit h27 D htwo w z j)+
        (localTate h27 D w hw).C.t := by
  let S := localTate h27 D w hw
  let u := evaluationUnit h27 D htwo w z j
  have hu : ∀ n : ℤ, (S.t.q : K h27 D w)^n*(u : K h27 D w) ≠ 1 := by
    have h := GateAFiniteThetaOriginalPowerMap.power_offOrbit S.t 1 _
      (originalMarked_not_divisionCusp h27 D htwo w hw hb z tau htau j)
    simpa only [Nat.mul_one,fixedEllCoordinate_square h27 D htwo w z tau htau j] using h
  have hp : evaluationPoint h27 D htwo w hw z j ≠ 0 := by
    intro hz
    apply muMinus_ne_zero h27 D w hw
    rw [← evaluationPoint_over_muMinus h27 D htwo w hw hb z j,hz,nsmul_zero]
  have hx := S.iso_x u hu
  have hy := S.iso_y u hu
  change Iut.xCoord S.C (evaluationPoint h27 D htwo w hw z j)=S.t.X u at hx
  change Iut.yCoord S.C (evaluationPoint h27 D htwo w hw z j)=S.t.Y u at hy
  have hSome : ∃ a b : K h27 D w, ∃ ha : (localCurve h27 D w).E.toAffine.Nonsingular a b,
      evaluationPoint h27 D htwo w hw z j=WeierstrassCurve.Affine.Point.some a b ha := by
    cases h : evaluationPoint h27 D htwo w hw z j with
    | zero => exact (hp h).elim
    | some a b ha => exact ⟨a,b,ha,rfl⟩
  obtain ⟨a,b,ha,hP⟩ := hSome
  rw [hP] at hx hy ⊢
  change (a-S.C.r)/(S.C.u : K h27 D w)^2=S.t.X u at hx
  change (b-S.C.t-S.C.s*(a-S.C.r))/(S.C.u : K h27 D w)^3=S.t.Y u at hy
  have hx' := (div_eq_iff (pow_ne_zero 2 S.C.u.ne_zero)).mp hx
  have hy' := (div_eq_iff (pow_ne_zero 3 S.C.u.ne_zero)).mp hy
  constructor
  · change a=(S.C.u : K h27 D w)^2*S.t.X u+S.C.r
    linear_combination hx'
  · change b=(S.C.u : K h27 D w)^3*S.t.Y u+
      (S.C.u : K h27 D w)^2*S.C.s*S.t.X u+S.C.t
    linear_combination hy'+S.C.s*hx'

/-- The ADDITIONAL original native PsiSq puncture is avoided at every
literal marked point, from the proved [ell]P_j=muMinus nonzero theorem. -/
theorem original_evaluationPoint_avoids_nativePsi (j : ℕ) :
    ((localCurve h27 D w).E.ΨSq
      (Iut.Anabelian.Genuine.effLevel (localCurve h27 D w).level : ℤ)).eval
        (Iut.Anabelian.ptX (evaluationPoint h27 D htwo w hw z j)) ≠ 0 := by
  have hne := ActualOriginalThetaResidueConstruction.ell_smul_evaluationPoint_ne_zero
    h27 D w htwo hw z j
  cases hP : evaluationPoint h27 D htwo w hw z j with
  | zero =>
    exact (hne (by
      rw [hP]
      change D.ℓ • (0 : (localCurve h27 D w).E.toAffine.Point)=0
      exact nsmul_zero D.ℓ)).elim
  | some a b ha =>
    have hn : D.ℓ • WeierstrassCurve.Affine.Point.some a b ha ≠ 0 := by
      simpa only [hP] using hne
    have hPsi : ((localCurve h27 D w).E.ΨSq D.ℓ).eval a ≠ 0 := by
      intro hz
      exact hn ((ActualOriginalThetaDivisionChartOpenCriterion.nsmul_eq_zero_iff_ΨSq D.ℓ ha).mpr hz)
    simpa only [hP,Iut.Anabelian.ptX,
      ActualOriginalThetaResidueConstruction.effLevel_local_level h27 D w hw] using hPsi

end Iut.SourceFaithful.GateAFiniteThetaOriginalMarkedPower
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalMarkedPower.divisionWitness_to_originalPoint
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalMarkedPower.divisionWitness_over_original_commonBase

#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalMarkedPower.exists_commonOriginalMarkedFractionMap

#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalMarkedPower.original_evaluationPoint_modelCoordinates

#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalMarkedPower.original_evaluationPoint_avoids_nativePsi
