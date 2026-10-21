import LocalTemperedRationalPoint
import ActualOriginalThetaResidueFibres
import ActualOriginalThetaResidueConstruction
import Iut.Anabelian.AdicCompletion
import LocalTemperedConstructedPath
import Pi1.Orbifold.Smooth

/-!
# Rational-point tempered action on the original native cover category

The rational point is the original evaluation of the native coordinate ring. All objects of
`TempObj` are unchanged. Only the geometric-point algebra is the rational evaluation, rather
than the generic embedding. No tempered transport between those endpoints is claimed.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry Pi1.Orbifold NumberField
open TemperedFundamentalGroups Iut.Anabelian
namespace Iut.SourceFaithful.LocalTemperedNativePoint
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaResidueLocal ActualOriginalThetaResidueFibres
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot

variable (h27 : AffOrbicurve.CanLift27.{0})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27) (w : Index h27 D)

abbrev Base := Iut.localCompletion (D.V.sectFin w)
abbrev Closure := PadicAlgCl (ActualNonarchPrimeStrip.prime D w)
abbrev Coordinate := (nativeAffine h27 D w).R
abbrev Acting := (nativeAffine h27 D w).A
abbrev BaseValuation := canonicalValuationSubring (Base h27 D w)

/-- The retained native GK operations and topology are those of the original Krull group. -/
instance nativeGaloisTopologicalGroup : IsTopologicalGroup (GK h27 D w) :=
  inferInstanceAs (IsTopologicalGroup
    (Iut.Frobenioid.PAdicGalois.GK (ActualNonarchPrimeStrip.prime D w)
      (ActualNonarchPrimeStrip.localField D w)))

local instance padicBaseAlgebra : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w]
    (Base h27 D w) := Iut.LocalConstruct.padicAlgebra (ActualNonarchPrimeStrip.primeFact D w).out

local instance completionClosureAlgebra : Algebra (Base h27 D w) (Closure h27 D w) :=
  (ActualLocalFieldRealization.completionEmbedding
    (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toAlgebra

local instance padicCompletionClosureTower :
    IsScalarTower ℚ_[ActualNonarchPrimeStrip.prime D w] (Base h27 D w) (Closure h27 D w) :=
  IsScalarTower.of_algebraMap_eq fun x =>
    (ActualLocalFieldRealization.completionEmbedding
      (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).commutes x |>.symm

local instance algebraicClosure : Algebra.IsAlgebraic (Base h27 D w) (Closure h27 D w) :=
  Algebra.IsAlgebraic.tower_top (K := ℚ_[ActualNonarchPrimeStrip.prime D w]) _

/-- Native Galois automorphisms fix the original completion, using its retained embedding. -/
def nativeAut : GK h27 D w →* (Closure h27 D w ≃ₐ[Base h27 D w] Closure h27 D w) where
  toFun sigma :=
    { (galoisAction h27 D w sigma).toRingEquiv with
      commutes' x := (galoisAction h27 D w sigma).commutes
        (ActualLocalFieldRealization.completionImageEquiv
          (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w) x) }
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

variable (e : RationalEvaluationPoint h27 D w)

def pointBaseAlgebra : Algebra (Coordinate h27 D w) (Base h27 D w) :=
  e.1.toAlgebra
def pointClosureAlgebra : Algebra (Coordinate h27 D w) (Closure h27 D w) :=
  (evaluationEmbedding h27 D w e).toAlgebra
def basePointClosureTower :
    letI := pointClosureAlgebra h27 D w e
    IsScalarTower (Base h27 D w) (Coordinate h27 D w) (Closure h27 D w) := by
  letI := pointClosureAlgebra h27 D w e
  exact IsScalarTower.of_algebraMap_eq fun x => (evaluationEmbedding_base h27 D w e x).symm
def pointBaseClosureTower :
    letI := pointBaseAlgebra h27 D w e
    letI := pointClosureAlgebra h27 D w e
    IsScalarTower (Coordinate h27 D w) (Base h27 D w) (Closure h27 D w) := by
  letI := pointBaseAlgebra h27 D w e
  letI := pointClosureAlgebra h27 D w e
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Valuation at the rational geometric point, extending the SAME canonical base valuation. -/
def pointValuation : ValuationSubring (Closure h27 D w) :=
  (TemperedFundamentalGroups.ValuationSubring.exists_comap_eq
    (Ω := Closure h27 D w) (BaseValuation h27 D w)).choose

theorem pointValuation_comap :
    (pointValuation h27 D w).comap (algebraMap (Base h27 D w) (Closure h27 D w)) =
      BaseValuation h27 D w :=
  (TemperedFundamentalGroups.ValuationSubring.exists_comap_eq
    (Ω := Closure h27 D w) (BaseValuation h27 D w)).choose_spec

/-- The original whole tempered category, evaluated at the actual native rational point. -/
abbrev pointFibre :=
  letI := pointClosureAlgebra h27 D w e
  letI := basePointClosureTower h27 D w e
  tempFibre (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)
    (pointValuation h27 D w) (pointValuation_comap h27 D w)

/-- Every native Galois automorphism preserves this valuation: a theorem, not an input. -/
theorem pointValuation_native_invariant (sigma : GK h27 D w) (x : Closure h27 D w) :
    galoisAction h27 D w sigma x ∈ pointValuation h27 D w ↔ x ∈ pointValuation h27 D w :=
  LocalTemperedRationalPoint.mem_valuation_iff (BaseValuation h27 D w) (pointValuation h27 D w)
    (pointValuation_comap h27 D w) (nativeAut h27 D w sigma) x

/-- The full native GK action on the actual tempered fibre at the rational point. -/
def pointAction : GK h27 D w →* FibreAut (pointFibre h27 D w e) := by
  letI := pointBaseAlgebra h27 D w e
  letI := pointClosureAlgebra h27 D w e
  letI := basePointClosureTower h27 D w e
  letI := pointBaseClosureTower h27 D w e
  exact (LocalTemperedRationalPoint.rationalAction (BaseValuation h27 D w)
    (Coordinate h27 D w) (Acting h27 D w) (pointValuation h27 D w)
    (pointValuation_comap h27 D w)).comp (nativeAut h27 D w)

/-- The original tempered-to-etale map at this rational endpoint. -/
def pointComparison :
    letI := pointClosureAlgebra h27 D w e
    letI := basePointClosureTower h27 D w e
    FibreAut (pointFibre h27 D w e) →*
      etalePi1 (Coordinate h27 D w) (Acting h27 D w) (Closure h27 D w) := by
  letI := pointClosureAlgebra h27 D w e
  letI := basePointClosureTower h27 D w e
  exact temperedToEtale (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)
    (pointValuation h27 D w) (pointValuation_comap h27 D w)

/-- Restricting this action to finite-etale covers gives literal native Galois postcomposition. -/
theorem pointComparison_action (sigma : GK h27 D w) :
    letI := pointBaseAlgebra h27 D w e
    letI := pointClosureAlgebra h27 D w e
    letI := basePointClosureTower h27 D w e
    letI := pointBaseClosureTower h27 D w e
    pointComparison h27 D w e (pointAction h27 D w e sigma) =
      galoisToEtale (Coordinate h27 D w) (Acting h27 D w) (Closure h27 D w)
        (LocalTemperedRationalPoint.rationalAut (Coordinate h27 D w) (nativeAut h27 D w sigma)) := by
  letI := pointBaseAlgebra h27 D w e
  letI := pointClosureAlgebra h27 D w e
  letI := basePointClosureTower h27 D w e
  letI := pointBaseClosureTower h27 D w e
  exact LocalTemperedRationalPoint.rationalAction_comparison _ _ _ _ _ _

/-- Continuity is derived from algebraic-coordinate stabilizers in the original native GK. -/
theorem pointAction_continuous : Continuous (pointAction h27 D w e) := by
  classical
  letI := pointBaseAlgebra h27 D w e
  letI := pointClosureAlgebra h27 D w e
  letI := basePointClosureTower h27 D w e
  letI := pointBaseClosureTower h27 D w e
  refine FibreAut.continuous_of_stabilizer _ _ fun T => ?_
  let q (p : Σ X : TempObj (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w),
      (pointFibre h27 D w e).obj X) := Quotient.out p.2
  let U : Set (GK h27 D w) := ⋂ p ∈ T, ⋂ i : Fin p.1.Lv.L.n,
    {sigma | galoisAction h27 D w sigma
        ((q p).1.1 (Ideal.Quotient.mk p.1.Lv.L.I (MvPolynomial.X i))) =
      (q p).1.1 (Ideal.Quotient.mk p.1.Lv.L.I (MvPolynomial.X i))}
  have hU : IsOpen U := isOpen_biInter_finset fun p _ => isOpen_iInter_of_finite fun i =>
    isOpen_value_stabilizer h27 D w _
  refine Filter.mem_of_superset (hU.mem_nhds ?_) ?_
  · simp only [U, Set.mem_iInter, Set.mem_setOf_eq]
    intro p hp i
    rfl
  · intro sigma hs p hp
    simp only [U, Set.mem_iInter, Set.mem_setOf_eq] at hs
    have ht : ((LocalTemperedRationalPoint.rationalAut (Coordinate h27 D w)
        (nativeAut h27 D w sigma) : Closure h27 D w →ₐ[Coordinate h27 D w] Closure h27 D w).comp
          (q p).1.1) = (q p).1.1 := by
      apply Ideal.Quotient.algHom_ext _
      apply MvPolynomial.algHom_ext
      intro i
      exact hs p hp i
    have hpq : Quotient.mk _ (q p) = p.2 := Quotient.out_eq _
    rw [← hpq]
    change (LocalTemperedRationalPoint.rationalAction _ _ _ _ _
      (nativeAut h27 D w sigma)).app _ (Quotient.mk _ (q p)) = _
    refine (LocalTemperedRationalPoint.rationalAction_app_mk
      (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)
      (pointValuation h27 D w) (pointValuation_comap h27 D w)
      (nativeAut h27 D w sigma) p.1 (q p)).trans ?_
    congr 1
    apply Subtype.ext
    change (_, (q p).1.2) = ((q p).1.1, (q p).1.2)
    exact congrArg (fun t => (t, (q p).1.2)) ht

/-- The actual constructed residue endpoint, with no arbitrary rational evaluation input. -/
abbrev originalPointFibre (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
    (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :=
  pointFibre h27 D w (nativeEvaluation h27 D w htwo hw z j
    (ActualOriginalThetaResidueConstruction.originalPointResidue h27 D w htwo hw z j))

/-- Full native Galois action at the source's original constructed residue point. -/
def originalPointAction (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
    (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :
    GK h27 D w →* FibreAut (originalPointFibre h27 D w htwo hw z j) :=
  pointAction h27 D w (nativeEvaluation h27 D w htwo hw z j
    (ActualOriginalThetaResidueConstruction.originalPointResidue h27 D w htwo hw z j))

theorem originalPointAction_continuous (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
    (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :
    Continuous (originalPointAction h27 D w htwo hw z j) :=
  pointAction_continuous h27 D w _

/-- The original rational tempered endpoint is connected to the ORIGINAL generic endpoint.
All smooth-curve and canonical complete-DVR prerequisites are discharged by the existing
Galois-data and completion theorems. No path, compatible family, alternate valuation,
or analytic interpretation of the chosen generic valuation is supplied as an input.
Pending the serialized compiler check of the constructed-path dependency chain. -/
theorem pointPath_nonempty :
    Nonempty (pointFibre h27 D w e ≅
      tempFibre (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)
        ((nativeAffine h27 D w).V (BaseValuation h27 D w))
        ((nativeAffine h27 D w).V_comap (BaseValuation h27 D w))) := by
  letI := pointClosureAlgebra h27 D w e
  letI := basePointClosureTower h27 D w e
  letI : IsDomain (Coordinate h27 D w) := by
    change IsDomain (localCurve h27 D w).temperedPresentation.1.R
    rw [Orbicurve.temperedPresentation_of_charZero]
    change IsDomain (Genuine.galoisData (localCurve h27 D w).E
      (localCurve h27 D w).level (localCurve h27 D w).M (localCurve h27 D w).pm).R
    infer_instance
  letI : Algebra.Smooth (Base h27 D w) (Coordinate h27 D w) := by
    change Algebra.Smooth (Base h27 D w) (localCurve h27 D w).temperedPresentation.1.R
    rw [Orbicurve.temperedPresentation_of_charZero]
    exact (Genuine.galoisData (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M (localCurve h27 D w).pm).smooth_R
  letI : IsSepClosed (nativeAffine h27 D w).Ω := by
    change IsSepClosed (localCurve h27 D w).temperedPresentation.1.Ω
    rw [Orbicurve.temperedPresentation_of_charZero]
    change IsSepClosed (Genuine.Ω (localCurve h27 D w).E)
    infer_instance
  have hR : ringKrullDim (Coordinate h27 D w) = 1 := by
    change ringKrullDim (localCurve h27 D w).temperedPresentation.1.R = 1
    rw [Orbicurve.temperedPresentation_of_charZero]
    exact (Genuine.galoisData (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M (localCurve h27 D w).pm).ringKrullDim_R
  obtain ⟨p, hp, hpm⟩ :=
    Iut.Anabelian.AdicCompletion.exists_prime_canonical (D.V.sectFin w).maximalIdeal
  exact LocalTemperedConstructedPath.nonempty_orbifoldEndpointIso
    (K := Base h27 D w) (R := Coordinate h27 D w) (A := Acting h27 D w)
    (pointValuation h27 D w) (pointValuation_comap h27 D w)
    ((nativeAffine h27 D w).V (BaseValuation h27 D w))
    ((nativeAffine h27 D w).V_comap (BaseValuation h27 D w)) p hp hpm hR

/-- Specialize the constructed endpoint path to the source's ORIGINAL marked residue.
No arbitrary rational point or path remains among this theorem's inputs. -/
theorem originalPointPath_nonempty (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
    (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :
    Nonempty (originalPointFibre h27 D w htwo hw z j ≅
      tempFibre (BaseValuation h27 D w) (Coordinate h27 D w) (Acting h27 D w)
        ((nativeAffine h27 D w).V (BaseValuation h27 D w))
        ((nativeAffine h27 D w).V_comap (BaseValuation h27 D w))) :=
  pointPath_nonempty h27 D w (nativeEvaluation h27 D w htwo hw z j
    (ActualOriginalThetaResidueConstruction.originalPointResidue h27 D w htwo hw z j))

end Iut.SourceFaithful.LocalTemperedNativePoint
#print axioms Iut.SourceFaithful.LocalTemperedNativePoint.pointValuation_native_invariant
#print axioms Iut.SourceFaithful.LocalTemperedNativePoint.pointAction
#print axioms Iut.SourceFaithful.LocalTemperedNativePoint.pointComparison_action

#print axioms Iut.SourceFaithful.LocalTemperedNativePoint.originalPointAction_continuous
#print axioms Iut.SourceFaithful.LocalTemperedNativePoint.pointPath_nonempty
#print axioms Iut.SourceFaithful.LocalTemperedNativePoint.originalPointPath_nonempty
