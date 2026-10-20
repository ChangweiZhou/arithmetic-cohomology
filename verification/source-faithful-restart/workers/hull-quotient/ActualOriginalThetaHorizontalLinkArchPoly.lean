import ActualOriginalThetaHorizontalLinkArch
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Full actual compact-unit poly-action on EVERY archimedean torsion stage

IUT II Definition4.9(v), and I Example3.4(ii)/Definition5.2: the entire finite-N
Kummer system uses ONE compact-circle map, not independently selected arrows
at its stages. Here the literal Circle/N-torsion quotient is identified with
the ACTUAL CAF N-stage unit group, and every continuous multiplicative circle
automorphism acts compatibly at ALL stages. In particular, restriction of
every FULL source TM^> automorphism acts; no field/ring automorphism constraint
is imposed. Both directions and quotient topologies are retained.

This is the arithmetic compact-unit component. It does not supply a whole
horizontal F-prime-strip, choose a Lambda independently of its vertical source,
or assert source-pilot membership, SHE, or a degree comparison.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly
open ActualOriginalThetaHorizontalLinkArch


/-- The inherited radial splitting is an ACTUAL group homomorphism, not only
an assignment of a divisor coordinate. -/
def radialHom (N : ℕ+) : ℝ →+ Functions N where
  toFun := radial N
  map_zero' := by
    change functionMap N (ActualArchimedeanCAF.radialFunction 0) = 0
    have h : ActualArchimedeanCAF.radialFunction 0 = 0 := by
      apply Units.ext
      simp [ActualArchimedeanCAF.radialFunction]
    rw [h,map_zero]
  map_add' x y := by
    change functionMap N (ActualArchimedeanCAF.radialFunction (x+y)) =
      functionMap N (ActualArchimedeanCAF.radialFunction x) +
        functionMap N (ActualArchimedeanCAF.radialFunction y)
    rw [← map_add]
    apply congrArg (functionMap N)
    apply Units.ext
    change Complex.exp (-((x+y : ℝ) : ℂ)) =
      Complex.exp (-(x : ℂ)) * Complex.exp (-(y : ℂ))
    rw [Complex.ofReal_add,neg_add,Complex.exp_add]

/-- The real divisor map splits on this SAME native radial homomorphism. -/
theorem radialHom_section (N : ℕ+) :
    Function.LeftInverse (fun u => (stageOrd N u : ℝ)) (radialHom N) :=
  radial_divisor N

/-- Source splitting continuity uses the genuine complex exponential/topology. -/
theorem radialHom_continuous (N : ℕ+) : Continuous (radialHom N) := by
  have h : Continuous ActualArchimedeanCAF.radialFunction := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous (fun r : ℝ => Complex.exp (-(r : ℂ)))
      exact Complex.continuous_exp.comp Complex.continuous_ofReal.neg
    · change Continuous (fun r : ℝ => (Complex.exp (-(r : ℂ)))⁻¹)
      exact (Complex.continuous_exp.comp Complex.continuous_ofReal.neg).inv₀
        (fun r => Complex.exp_ne_zero _)
  exact (functionMap_continuous N).comp h

/-- Genuine N-torsion inside the SAME actual compact circle. -/
def circleTorsion (N : ℕ+) : Subgroup Circle := (powMonoidHom (N : ℕ) : Circle →* Circle).ker
abbrev CircleStage (N : ℕ+) := Circle ⧸ circleTorsion N

def circleMap (N : ℕ+) : Circle →* CircleStage N := QuotientGroup.mk' _

/-- The source Kummer kernel is exactly this subgroup, before choosing any lift. -/
theorem circleTorsion_eq_kernel (N : ℕ+) : circleTorsion N = (kummer N).ker := by
  ext z
  exact (kummer_kernel N z).symm

/-- The literal quotient-circle is the actual stage units, not a replacement model. -/
def stageUnitsEquiv (N : ℕ+) : CircleStage N ≃* Multiplicative (UnitsAt N) :=
  QuotientGroup.liftEquiv (circleTorsion N) (kummer_surjective N) (circleTorsion_eq_kernel N)

@[simp] theorem stageUnitsEquiv_map (N : ℕ+) (z : Circle) :
    stageUnitsEquiv N (circleMap N z) = kummer N z := rfl

theorem stageUnitsEquiv_continuous (N : ℕ+) : Continuous (stageUnitsEquiv N) := by
  apply (QuotientGroup.isQuotientMap_mk (circleTorsion N)).continuous_iff.mpr
  exact kummer_continuous N

/-- The multiplicative tag retains the actual Hausdorff stage topology. -/
instance stageUnits_T2 (N : ℕ+) : T2Space (Multiplicative (UnitsAt N)) :=
  inferInstanceAs (T2Space (UnitsAt N))

/-- Both quotient topologies are the actual source topologies. -/
def stageUnitsHomeomorph (N : ℕ+) : CircleStage N ≃ₜ* Multiplicative (UnitsAt N) where
  __ := stageUnitsEquiv N
  continuous_toFun := stageUnitsEquiv_continuous N
  continuous_invFun :=
    (((stageUnitsEquiv N).toEquiv.toHomeomorphOfContinuousClosed
      (stageUnitsEquiv_continuous N) (stageUnitsEquiv_continuous N).isClosedMap)).continuous_invFun

/-- ALL actual circle automorphisms preserve the actual finite torsion subgroups. -/
theorem circleTorsion_map (N : ℕ+) (e : Circle ≃ₜ* Circle) :
    circleTorsion N ≤ (circleTorsion N).comap e.toMonoidHom := by
  intro z hz
  change (e z) ^ (N : ℕ) = 1
  change z ^ (N : ℕ) = 1 at hz
  rw [← map_pow,hz,map_one]

/-- Quotient action of the SAME e at EVERY stage. -/
def stageMap (N : ℕ+) (e : Circle ≃ₜ* Circle) : CircleStage N →* CircleStage N :=
  QuotientGroup.map _ _ e.toMonoidHom (circleTorsion_map N e)

@[simp] theorem stageMap_map (N : ℕ+) (e : Circle ≃ₜ* Circle) (z : Circle) :
    stageMap N e (circleMap N z) = circleMap N (e z) := rfl

theorem stageMap_continuous (N : ℕ+) (e : Circle ≃ₜ* Circle) : Continuous (stageMap N e) := by
  apply (QuotientGroup.isQuotientMap_mk (circleTorsion N)).continuous_iff.mpr
  exact QuotientGroup.continuous_mk.comp e.continuous

/-- ENTIRE actual topological multiplicative poly-isomorphism component. -/
def stageEquiv (N : ℕ+) (e : Circle ≃ₜ* Circle) : CircleStage N ≃ₜ* CircleStage N where
  toFun := stageMap N e
  invFun := stageMap N e.symm
  left_inv x := by
    induction x using QuotientGroup.induction_on with
    | H z => change circleMap N (e.symm (e z)) = circleMap N z; rw [e.symm_apply_apply]
  right_inv x := by
    induction x using QuotientGroup.induction_on with
    | H z => change circleMap N (e (e.symm z)) = circleMap N z; rw [e.apply_symm_apply]
  map_mul' := (stageMap N e).map_mul
  continuous_toFun := stageMap_continuous N e
  continuous_invFun := stageMap_continuous N e.symm

/-- Transport acts on the ACTUAL function-quotient units via their proved Kummer chart. -/
def unitEquiv (N : ℕ+) (e : Circle ≃ₜ* Circle) :
    Multiplicative (UnitsAt N) ≃ₜ* Multiplicative (UnitsAt N) :=
  (stageUnitsHomeomorph N).symm.trans ((stageEquiv N e).trans (stageUnitsHomeomorph N))

/-- Kummer equivariance is DERIVED from the actual quotient construction. -/
@[simp] theorem kummer_equivariant (N : ℕ+) (e : Circle ≃ₜ* Circle) (z : Circle) :
    unitEquiv N e (kummer N z) = kummer N (e z) := by
  change stageUnitsHomeomorph N (stageEquiv N e
    ((stageUnitsHomeomorph N).symm (kummer N z))) = _
  rw [← stageUnitsEquiv_map N z]
  change stageUnitsHomeomorph N (stageEquiv N e
    ((stageUnitsHomeomorph N).symm (stageUnitsHomeomorph N (circleMap N z)))) = _
  rw [(stageUnitsHomeomorph N).symm_apply_apply]
  rfl

/-- No independently chosen stage arrows: the ENTIRE inductive system commutes. -/
theorem unitEquiv_transition {N M : ℕ+} (h : (N : ℕ) ∣ (M : ℕ))
    (e : Circle ≃ₜ* Circle) (x : Multiplicative (UnitsAt N)) :
    unitTransition h (unitEquiv N e x) = unitEquiv M e (unitTransition h x) := by
  obtain ⟨z,rfl⟩ := kummer_surjective N x
  rw [kummer_equivariant,kummer_transition,kummer_transition,kummer_equivariant]

/- Existing source TM^> restriction `ActualOriginalArchInd1.circleEquiv`
can be passed to `unitEquiv` directly. No additional source-action wrapper or
extra weighted/geometry import is required for this compact-unit binder. -/

end Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly


-- Exhaustive fresh scoped named-declaration axiom audit.
set_option linter.style.longLine false
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.radialHom
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.radialHom_section
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.radialHom_continuous
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.circleTorsion
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.CircleStage
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.circleMap
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.circleTorsion_eq_kernel
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.stageUnitsEquiv
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.stageUnitsEquiv_map
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.stageUnitsEquiv_continuous
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.stageUnits_T2
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.stageUnitsHomeomorph
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.circleTorsion_map
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.stageMap
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.stageMap_map
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.stageMap_continuous
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.stageEquiv
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.unitEquiv
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.kummer_equivariant
#print axioms Iut.SourceFaithful.ActualOriginalThetaHorizontalLinkArchPoly.unitEquiv_transition
