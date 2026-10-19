import ActualOriginalThetaQEvaluationPoints
import ActualThetaKummerSourceTypes
import Iut.Anabelian.Genuine.Homs

/-!
# Original marked rational residues on the genuine division-function-field normalization

The native R is the ACTUAL integral closure in the original M-quotient field.
A geometric residue input is pinned by a closed point of the ACTUAL division
normalization, its rational residue-field identification, and regular-fraction
images of BOTH coordinates of the ORIGINAL generic division point Q_ell.
Those images are the already constructed original Tate covering point.
There is no anonymous e:R->K or arbitrary Galois section. Existence of this
ordinary geometric specialization is a precise earlier input, not asserted here.
The native rational evaluation is CONSTRUCTED by restriction along the genuine
normalization inclusion. No eta identity or theta/q containment is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaResidueLocal
open NumberField CategoryTheory WeierstrassCurve Iut.Anabelian AffOrbicurve
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
attribute [local instance low] Classical.propDecidable
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.InitialThetaData (genuineAG h27) (genuineTG h27))
variable (w : Index h27 D)

/-- SAME original elliptic curve used by the genuine native affine presentation. -/
abbrev E := (localCurve h27 D w).E
/-- SAME original division function field, with the original Q_level coordinates. -/
abbrev DivisionField := Genuine.QFieldX (E h27 D w) (localCurve h27 D w).level
/-- Actual integral closure of K[x_generic] in that ORIGINAL division field. -/
abbrev DivisionRing := Pi1.Orbifold.CoordRing (K h27 D w)
  (Genuine.xG (E h27 D w)) (DivisionField h27 D w)
/-- Genuine quotient-field coordinate ring, before choosing any residue. -/
abbrev NativeCoordinateRing := Pi1.Orbifold.CoordRing (K h27 D w)
  (Genuine.xG (E h27 D w))
  (Genuine.geomField (E h27 D w) (localCurve h27 D w).level (localCurve h27 D w).M)

/-- Characteristic-zero native presentation, not a replacement coordinate model. -/
def nativeCoordinateEquiv : (nativeAffine h27 D w).R ≃ₐ[K h27 D w]
    NativeCoordinateRing h27 D w := by
  unfold nativeAffine
  rw [Orbicurve.temperedPresentation_of_charZero]
  exact AlgEquiv.refl

set_option synthInstance.maxHeartbeats 100000 in
-- The original nested fixed fields and their integral closures remain literal.
/-- Actual normalization inclusion induced by the genuine fixed-field inclusion. -/
def nativeToDivision : (nativeAffine h27 D w).R →ₐ[K h27 D w] DivisionRing h27 D w :=
  (AffOrbicurve.ringMap (Genuine.xG (E h27 D w))
    (Genuine.geomField_le_QFieldX (E h27 D w) (localCurve h27 D w).level
      (localCurve h27 D w).M)).comp (nativeCoordinateEquiv h27 D w).toAlgHom

/-- Restriction preserves original completion constants literally. -/
theorem nativeToDivision_base (x : K h27 D w) :
    nativeToDivision h27 D w (algebraMap (K h27 D w) (nativeAffine h27 D w).R x) =
      algebraMap (K h27 D w) (DivisionRing h27 D w) x := by
  exact (nativeToDivision h27 D w).commutes x

/-- Literal inclusion of the actual division normalization into its fraction field. -/
def divisionVal : DivisionRing h27 D w →+* DivisionField h27 D w where
  toFun a := (show AffOrbicurve.coordRing (K h27 D w)
    (Genuine.xG (E h27 D w)) (DivisionField h27 D w) from a).val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Actual original division-point x coordinate, inside its genuine generated field. -/
def divisionX : DivisionField h27 D w :=
  ⟨ptX (Genuine.Qpt (E h27 D w) (localCurve h27 D w).level),
    IntermediateField.subset_adjoin _ _ (by simp)⟩
/-- Actual original division-point y coordinate, without discarding its sign. -/
def divisionY : DivisionField h27 D w :=
  ⟨ptY (Genuine.Qpt (E h27 D w) (localCurve h27 D w).level),
    IntermediateField.subset_adjoin _ _ (by simp)⟩

variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)

set_option maxHeartbeats 1000000 in
-- Retain both original normalization fractions and native Tate point coordinates.
/-- Exact ordinary geometric-point specialization data at the ORIGINAL Tate point.
The regular fractions pin actual Q_level and both original point coordinates.
This is the narrow earlier normalization/rational-point theorem's genuine type;
no inhabitant, canonical eta evaluation, source image or q-bound is postulated. -/
structure OriginalPointResidue where
  ideal : Ideal (DivisionRing h27 D w)
  residue : ((DivisionRing h27 D w) ⧸ ideal) ≃ₐ[K h27 D w] K h27 D w
  xNum : DivisionRing h27 D w
  xDen : DivisionRing h27 D w
  xDen_nonzero : residue (Ideal.Quotient.mk ideal xDen) ≠ 0
  x_fraction : divisionX h27 D w * divisionVal h27 D w xDen = divisionVal h27 D w xNum
  x_residue : residue (Ideal.Quotient.mk ideal xNum) =
    ptX (evaluationPoint h27 D htwo w hw z j) * residue (Ideal.Quotient.mk ideal xDen)
  yNum : DivisionRing h27 D w
  yDen : DivisionRing h27 D w
  yDen_nonzero : residue (Ideal.Quotient.mk ideal yDen) ≠ 0
  y_fraction : divisionY h27 D w * divisionVal h27 D w yDen = divisionVal h27 D w yNum
  y_residue : residue (Ideal.Quotient.mk ideal yNum) =
    ptY (evaluationPoint h27 D htwo w hw z j) * residue (Ideal.Quotient.mk ideal yDen)

/-- Actual residue evaluation on the genuine original DIVISION normalization. -/
def divisionEvaluation (S : OriginalPointResidue h27 D w htwo hw z j) :
    DivisionRing h27 D w →+* K h27 D w :=
  S.residue.toRingHom.comp (Ideal.Quotient.mk S.ideal)

/-- Restriction CONSTRUCTS the rational point of the original M-quotient coordinate ring. -/
def nativeEvaluation (S : OriginalPointResidue h27 D w htwo hw z j) :
    RationalEvaluationPoint h27 D w :=
  ⟨(divisionEvaluation h27 D w htwo hw z j S).comp (nativeToDivision h27 D w).toRingHom,by
    intro x
    rw [RingHom.comp_apply,nativeToDivision_base]
    exact S.residue.commutes x⟩

/-- Original x-coordinate residue identity, before quotienting by the original M. -/
theorem actual_x_residue (S : OriginalPointResidue h27 D w htwo hw z j) :
    divisionEvaluation h27 D w htwo hw z j S S.xNum /
      divisionEvaluation h27 D w htwo hw z j S S.xDen =
        ptX (evaluationPoint h27 D htwo w hw z j) := by
  change S.residue _ / S.residue _ = _
  rw [S.x_residue,mul_div_cancel_right₀ _ S.xDen_nonzero]

/-- Original y-coordinate residue identity, retaining the actual point and its sign. -/
theorem actual_y_residue (S : OriginalPointResidue h27 D w htwo hw z j) :
    divisionEvaluation h27 D w htwo hw z j S S.yNum /
      divisionEvaluation h27 D w htwo hw z j S S.yDen =
        ptY (evaluationPoint h27 D htwo w hw z j) := by
  change S.residue _ / S.residue _ = _
  rw [S.y_residue,mul_div_cancel_right₀ _ S.yDen_nonzero]

/-- Native evaluation is EXACTLY restriction of that actual marked normalization residue. -/
theorem nativeEvaluation_restricts (S : OriginalPointResidue h27 D w htwo hw z j)
    (r : (nativeAffine h27 D w).R) :
    (nativeEvaluation h27 D w htwo hw z j S).val r =
      divisionEvaluation h27 D w htwo hw z j S (nativeToDivision h27 D w r) := rfl

end Iut.SourceFaithful.ActualOriginalThetaResidueLocal
