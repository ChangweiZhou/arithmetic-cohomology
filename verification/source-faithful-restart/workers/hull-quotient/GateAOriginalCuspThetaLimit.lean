import GateACuspThetaSectionCompat
import GateACuspLocalEquation
/-!
# Gate A3: the original truncated cusp products converge to the cusp theta element

Connects the exact Laurent-polynomial algebra of `GateACuspLocalEquation` (the literal
truncated products `truncatedCusp M n = (x^M-1)(y^M-1)∏_{k=1}^n(1-r^{kM}x^M)(1-r^{kM}y^M)` in
the ORIGINAL polynomial chart) with the completed construction:

* `truncatedCusp_tendsto`: in the actual completed node ring, the image of the literal
  `truncatedCusp M n` under the original `nodePolynomialMap` differs from `cuspThetaElement`
  by an element of the `n`-th power of the node ideal of definition (so `cuspThetaElement` is
  their adic limit, and the limit is unique by `GateACuspThetaLimit.thetaCorrection_unique`);
* `cuspThetaElement_eq`: `cuspThetaElement = nodePolynomialMap (cuspPoly M) · u` with `u` the
  infinite theta correction, a unit (`cuspThetaCorrection_isUnit`);
* `nodeSectionFull_cuspThetaElement`: on every actual node chart, the cusp theta node section
  is the original polynomial node section of `cuspPoly M` times a UNIT section. Hence it has the
  same zero locus as the literal cusp equation `(x^M-1)(y^M-1)` on every node.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateAOriginalCuspThetaLimit
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain GateACuspThetaSectionCompat
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

variable {M : ℕ}

/-- The original literal truncated polynomial is the generic one. -/
theorem truncatedCusp_eq (M n : ℕ) :
    GateACuspLocalEquation.truncatedCusp D w htwo hw M n =
      GateANodeCuspTheta.truncatedCuspPolynomial (Integers D w) (parameter D w htwo hw) M n :=
  rfl

/-- The original node polynomial map is the generic one. -/
theorem nodePolynomialMap_eq :
    nodePolynomialMap D w htwo hw =
      GateANodePolynomialForward.nodePolynomialMap (Integers D w) (maximalIdeal D w)
        (parameter D w htwo hw) :=
  rfl

/-- **The literal original truncated cusp products converge adically to the cusp theta
element** in the actual completed node ring. -/
theorem truncatedCusp_tendsto (hM : 0 < M) (n : ℕ) :
    nodePolynomialMap D w htwo hw (GateACuspLocalEquation.truncatedCusp D w htwo hw M n) -
        cuspThetaElement D w htwo hw hM ∈
      annulusIdealOfDefinition (Integers D w) (maximalIdeal D w) (parameter D w htwo hw) ^ n := by
  rw [nodePolynomialMap_eq, truncatedCusp_eq]
  exact GateANodeCuspTheta.nodePolynomial_truncatedCusp_tendsto (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw) (parameter_mem D w htwo hw) hM n

/-- The infinite theta correction on the original node. -/
def cuspThetaCorrection (hM : 0 < M) : NodeRing D w htwo hw :=
  GateANodeCuspTheta.nodeThetaCorrection (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw) (parameter_mem D w htwo hw) hM

theorem cuspThetaCorrection_isUnit (hM : 0 < M) :
    IsUnit (cuspThetaCorrection D w htwo hw hM) :=
  GateANodeCuspTheta.nodeThetaCorrection_isUnit (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw) (parameter_mem D w htwo hw) hM

/-- The cusp theta element is the literal cusp polynomial times the unit correction. -/
theorem cuspThetaElement_eq (hM : 0 < M) :
    cuspThetaElement D w htwo hw hM =
      nodePolynomialMap D w htwo hw (GateACuspLocalEquation.cuspPoly D w M) *
        cuspThetaCorrection D w htwo hw hM := by
  have h := GateANodeCuspTheta.nodePolynomial_truncatedCusp (Integers D w) (maximalIdeal D w)
    (parameter D w htwo hw) M 0
  simp only [GateANodeCuspTheta.truncatedCuspPolynomial, Finset.range_zero, Finset.prod_empty,
    mul_one, GateACuspThetaLimit.partialCorrection] at h
  rw [cuspThetaElement, GateANodeCuspTheta.nodeCuspTheta, GateACuspThetaLimit.cuspTheta,
    cuspThetaCorrection, GateANodeCuspTheta.nodeThetaCorrection, nodePolynomialMap_eq]
  exact congrArg (· * _) h.symm

set_option maxHeartbeats 1000000 in
/-- **On every actual node chart the cusp theta section is the literal cusp-equation section
times a unit section.** -/
theorem nodeSectionFull_cuspThetaElement (hM : 0 < M) (i : ULift.{u} ℤ) :
    nodeSectionFull D w htwo hw i (cuspThetaElement D w htwo hw hM) =
      nodeSection D w htwo hw i (GateACuspLocalEquation.cuspPoly D w M) *
        nodeSectionFull D w htwo hw i (cuspThetaCorrection D w htwo hw hM) ∧
    IsUnit (nodeSectionFull D w htwo hw i (cuspThetaCorrection D w htwo hw hM)) := by
  refine ⟨?_, (cuspThetaCorrection_isUnit D w htwo hw hM).map _⟩
  rw [cuspThetaElement_eq, map_mul]
  rfl

end Iut.SourceFaithful.GateAOriginalCuspThetaLimit
#print axioms Iut.SourceFaithful.GateAOriginalCuspThetaLimit.truncatedCusp_tendsto
#print axioms Iut.SourceFaithful.GateAOriginalCuspThetaLimit.cuspThetaElement_eq
#print axioms Iut.SourceFaithful.GateAOriginalCuspThetaLimit.nodeSectionFull_cuspThetaElement
