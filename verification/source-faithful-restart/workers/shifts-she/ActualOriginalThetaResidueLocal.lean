import SourceThetaDataCarrier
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
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)

/-- SAME original elliptic curve used by the genuine native affine presentation. -/
abbrev E := (localCurve h27 D w).E
/-- SAME original division function field, with the original Q_level coordinates. -/
abbrev DivisionField := Genuine.QFieldX (E h27 D w) (localCurve h27 D w).level
/-- Actual integral closure of K[x_generic] in that ORIGINAL division field. -/
def DivisionRing : Type u := Pi1.Orbifold.CoordRing (K h27 D w)
  (Genuine.xG (E h27 D w)) (DivisionField h27 D w)
/-- Use the actual ring instance without unfolding the whole localized curve during search. -/
instance divisionCommRing : CommRing (DivisionRing h27 D w) :=
  inferInstanceAs (CommRing (Pi1.Orbifold.CoordRing (K h27 D w)
    (Genuine.xG (E h27 D w)) (DivisionField h27 D w)))
/-- The literal original completion constants in this actual normalization. -/
instance divisionAlgebra : Algebra (K h27 D w) (DivisionRing h27 D w) :=
  inferInstanceAs (Algebra (K h27 D w) (Pi1.Orbifold.CoordRing (K h27 D w)
    (Genuine.xG (E h27 D w)) (DivisionField h27 D w)))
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
def nativeToDivision : (nativeAffine h27 D w).R →+* DivisionRing h27 D w :=
  (AffOrbicurve.ringMap (Genuine.xG (E h27 D w))
    (Genuine.geomField_le_QFieldX (E h27 D w) (localCurve h27 D w).level
      (localCurve h27 D w).M)).toRingHom.comp (nativeCoordinateEquiv h27 D w).toRingHom

/-- Restriction preserves original completion constants literally. -/
theorem nativeToDivision_base (x : K h27 D w) :
    nativeToDivision h27 D w (algebraMap (K h27 D w) (nativeAffine h27 D w).R x) =
      algebraMap (K h27 D w) (DivisionRing h27 D w) x := by
  exact congrArg
    (AffOrbicurve.ringMap (Genuine.xG (E h27 D w))
      (Genuine.geomField_le_QFieldX (E h27 D w) (localCurve h27 D w).level
        (localCurve h27 D w).M))
    ((nativeCoordinateEquiv h27 D w).commutes x)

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

/-- Rational residue of the actual original division normalization; constants are pinned.
Sigma packaging avoids generating recursors over the full nested geometric instances. -/
def OriginalRationalResidue :=
  Σ ideal : Ideal (DivisionRing h27 D w),
    {e : ((DivisionRing h27 D w) ⧸ ideal) ≃+* K h27 D w //
      ∀ x : K h27 D w,
        e (Ideal.Quotient.mk ideal (algebraMap (K h27 D w) (DivisionRing h27 D w) x)) = x}

/-- Actual x-coordinate of the already verified original covering point. -/
def pointX : K h27 D w := ptX (evaluationPoint h27 D htwo w hw z j)
/-- Actual y-coordinate, with the verified original sign retained. -/
def pointY : K h27 D w := ptY (evaluationPoint h27 D htwo w hw z j)

/-- Original generic division x is regular at this SAME residue and has the actual Tate x-value. -/
def OriginalXResidue (S : OriginalRationalResidue h27 D w) :=
  {f : DivisionRing h27 D w × DivisionRing h27 D w //
    S.2.1 (Ideal.Quotient.mk S.1 f.2) ≠ 0 ∧
    divisionX h27 D w * divisionVal h27 D w f.2 = divisionVal h27 D w f.1 ∧
    S.2.1 (Ideal.Quotient.mk S.1 f.1) =
      pointX h27 D w htwo hw z j * S.2.1 (Ideal.Quotient.mk S.1 f.2)}

/-- Original generic division y is regular at the SAME residue, with the actual Tate sign. -/
def OriginalYResidue (S : OriginalRationalResidue h27 D w) :=
  {f : DivisionRing h27 D w × DivisionRing h27 D w //
    S.2.1 (Ideal.Quotient.mk S.1 f.2) ≠ 0 ∧
    divisionY h27 D w * divisionVal h27 D w f.2 = divisionVal h27 D w f.1 ∧
    S.2.1 (Ideal.Quotient.mk S.1 f.1) =
      pointY h27 D w htwo hw z j * S.2.1 (Ideal.Quotient.mk S.1 f.2)}

/-- Exact ordinary specialization input on the ORIGINAL division normalization.
Both generic coordinates specialize at the SAME rational closed point to the
original Tate covering point. This does not assert existence or a theta/q identity. -/
def OriginalPointResidue :=
  Σ S : OriginalRationalResidue h27 D w,
    OriginalXResidue h27 D w htwo hw z j S × OriginalYResidue h27 D w htwo hw z j S

/-- The zero original covering label is the SAME actual mu-minus point. -/
theorem zero_label_point (z : rootFiber D htwo (D.V.sectFin w)) :
    evaluationPoint h27 D htwo w hw z 0 = muMinus h27 D w hw := by
  simp [evaluationPoint,evaluationUnit,muMinus]

/-- The supplied original residue is an actual rational CLOSED point. -/
theorem ideal_isMaximal (S : OriginalPointResidue h27 D w htwo hw z j) :
    S.1.1.IsMaximal :=
  Ideal.Quotient.maximal_of_isField _
    (S.1.2.1.toMulEquiv.isField (Field.toIsField (K h27 D w)))

/-- Actual residue evaluation on the genuine original DIVISION normalization. -/
def divisionEvaluation (S : OriginalPointResidue h27 D w htwo hw z j) :
    DivisionRing h27 D w →+* K h27 D w :=
  S.1.2.1.toRingHom.comp (Ideal.Quotient.mk S.1.1)

/-- Restriction CONSTRUCTS the rational point of the original M-quotient coordinate ring. -/
def nativeEvaluation (S : OriginalPointResidue h27 D w htwo hw z j) :
    RationalEvaluationPoint h27 D w :=
  ⟨(divisionEvaluation h27 D w htwo hw z j S).comp (nativeToDivision h27 D w),by
    intro x
    rw [RingHom.comp_apply,nativeToDivision_base]
    exact S.1.2.2 x⟩

/-- Original x-coordinate residue identity, before quotienting by the original M. -/
theorem actual_x_residue (S : OriginalPointResidue h27 D w htwo hw z j) :
    divisionEvaluation h27 D w htwo hw z j S S.2.1.1.1 /
      divisionEvaluation h27 D w htwo hw z j S S.2.1.1.2 =
        ptX (evaluationPoint h27 D htwo w hw z j) := by
  change S.1.2.1 _ / S.1.2.1 _ = _
  exact (div_eq_iff S.2.1.2.1).mpr S.2.1.2.2.2

/-- Original y-coordinate residue identity, retaining the actual point and its sign. -/
theorem actual_y_residue (S : OriginalPointResidue h27 D w htwo hw z j) :
    divisionEvaluation h27 D w htwo hw z j S S.2.2.1.1 /
      divisionEvaluation h27 D w htwo hw z j S S.2.2.1.2 =
        ptY (evaluationPoint h27 D htwo w hw z j) := by
  change S.1.2.1 _ / S.1.2.1 _ = _
  exact (div_eq_iff S.2.2.2.1).mpr S.2.2.2.2.2

/-- Native evaluation is EXACTLY restriction of that actual marked normalization residue. -/
theorem nativeEvaluation_restricts (S : OriginalPointResidue h27 D w htwo hw z j)
    (r : (nativeAffine h27 D w).R) :
    (nativeEvaluation h27 D w htwo hw z j S).val r =
      divisionEvaluation h27 D w htwo hw z j S (nativeToDivision h27 D w r) := rfl

end Iut.SourceFaithful.ActualOriginalThetaResidueLocal
