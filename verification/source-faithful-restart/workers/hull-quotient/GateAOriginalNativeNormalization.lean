import GateAFiniteThetaOriginalQFieldMap
import Iut.SourceFaithful.Algebra.OriginalIdentificationKernels
import ActualOriginalThetaResidueLocal

/-! SOURCE ONLY. The target normalization is CONSTRUCTED from the actual
coefficient-derived component field map. It is not an input field substituted
for the original source cover. Finiteness/etaleness, formal source/model
comparison and all-component/Galois/marked-fibre association remain owed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAOriginalNativeNormalization
open Iut.Anabelian Iut.Anabelian.Genuine AffOrbicurve
section Component
universe u
variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)
  {F : Type u} [CommRing F] [Algebra k F]

/-- Base action is induced by the ACTUAL original xG image under Φ. Exact
geometric power-map compatibility is proved separately, never assumed here. -/
def sourceBaseAlgebra (Φ : QFieldX E n →ₐ[k] F) : Algebra (A₀ k (xG E)) F :=
  (Φ.toRingHom.comp (algebraMap (A₀ k (xG E)) (QFieldX E n))).toAlgebra

def SourceNormalization (Φ : QFieldX E n →ₐ[k] F) : Type u := by
  letI := sourceBaseAlgebra E n Φ
  exact integralClosure (A₀ k (xG E)) F

noncomputable instance sourceNormalizationCommRing (Φ : QFieldX E n →ₐ[k] F) :
    CommRing (SourceNormalization E n Φ) := by
  letI := sourceBaseAlgebra E n Φ
  exact inferInstanceAs (CommRing (integralClosure (A₀ k (xG E)) F))

/-- Literal value in the CONSTRUCTED component field. -/
def normalizationValue (Φ : QFieldX E n →ₐ[k] F) : SourceNormalization E n Φ →+* F := by
  letI := sourceBaseAlgebra E n Φ
  exact (integralClosure (A₀ k (xG E)) F).val.toRingHom

/-- Restrict the actual Φ to the ORIGINAL native invariant subfield and
transport its integral closure, rather than identifying nativeR with k[E]. -/
def nativeNormalizationMap (M : AddSubgroup E.toAffine.Point)
    (Φ : QFieldX E n →ₐ[k] F) :
    Pi1.Orbifold.CoordRing k (xG E) (geomField E n M) →+* SourceNormalization E n Φ := by
  letI := sourceBaseAlgebra E n Φ
  let ΦA : QFieldX E n →ₐ[A₀ k (xG E)] F :=
    { toRingHom := Φ.toRingHom
      commutes' := fun _ => rfl }
  let i : geomField E n M →ₐ[A₀ k (xG E)] QFieldX E n :=
    (IntermediateField.inclusion (geomField_le_QFieldX E n M)).restrictScalars (A₀ k (xG E))
  change integralClosure (A₀ k (xG E)) (geomField E n M) →+*
    integralClosure (A₀ k (xG E)) F
  exact (GateAKernels.OrigIdent.transport
    (B := integralClosure (A₀ k (xG E)) F) (ΦA.comp i)).toRingHom
/-- Exact original invariant-field value, inherited from the proved transport. -/
theorem nativeNormalizationMap_value (M : AddSubgroup E.toAffine.Point)
    (Φ : QFieldX E n →ₐ[k] F)
    (r : Pi1.Orbifold.CoordRing k (xG E) (geomField E n M)) :
    normalizationValue E n Φ (nativeNormalizationMap E n M Φ r) =
      Φ (IntermediateField.inclusion (geomField_le_QFieldX E n M)
        (show integralClosure (A₀ k (xG E)) (geomField E n M) from r).val) := by
  letI := sourceBaseAlgebra E n Φ
  let ΦA : QFieldX E n →ₐ[A₀ k (xG E)] F :=
    { toRingHom := Φ.toRingHom
      commutes' := fun _ => rfl }
  let i : geomField E n M →ₐ[A₀ k (xG E)] QFieldX E n :=
    (IntermediateField.inclusion (geomField_le_QFieldX E n M)).restrictScalars (A₀ k (xG E))
  change algebraMap (integralClosure (A₀ k (xG E)) F) F
    (GateAKernels.OrigIdent.transport (B := integralClosure (A₀ k (xG E)) F)
      (ΦA.comp i) (show integralClosure (A₀ k (xG E)) (geomField E n M) from r)) = _
  exact GateAKernels.OrigIdent.algebraMap_transport (B := integralClosure (A₀ k (xG E)) F) (ΦA.comp i) r

/-- This is an inclusion into the constructed normalization, not a quotient
or collapsed replacement of the actual native ring. -/
theorem nativeNormalizationMap_injective [Nontrivial F]
    (M : AddSubgroup E.toAffine.Point) (Φ : QFieldX E n →ₐ[k] F) :
    Function.Injective (nativeNormalizationMap E n M Φ) := by
  intro r s hrs
  have he := congrArg (normalizationValue E n Φ) hrs
  rw [nativeNormalizationMap_value,nativeNormalizationMap_value] at he
  have hi := (IntermediateField.inclusion (geomField_le_QFieldX E n M)).injective (Φ.injective he)
  change (show integralClosure (A₀ k (xG E)) (geomField E n M) from r) =
    (show integralClosure (A₀ k (xG E)) (geomField E n M) from s)
  exact Subtype.ext hi

/-- Original completion constants map LITERALLY to their original field image. -/
theorem nativeNormalizationMap_base (M : AddSubgroup E.toAffine.Point)
    (Φ : QFieldX E n →ₐ[k] F) (a : k) :
    normalizationValue E n Φ (nativeNormalizationMap E n M Φ
      (algebraMap k (Pi1.Orbifold.CoordRing k (xG E) (geomField E n M)) a)) = algebraMap k F a := by
  rw [nativeNormalizationMap_value]
  change Φ (algebraMap k (QFieldX E n) a)=algebraMap k F a
  exact Φ.commutes a

end Component

open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualInitialThetaGaussianPilot ActualOriginalThetaQEvaluationPoints
open GateAFiniteThetaDivisionSourceLift GateAFiniteThetaCoordinateEvaluation
open GateAFiniteThetaOriginalQFieldMap ActualOriginalThetaResidueLocal
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

include hw z tau htau in
/-- Native normalization map with NO supplied original field embedding: Φ
comes from actual original coefficient/model/marked-field constructions. The
normalization object uses the literal common-zero witness, not fresh j-dependent
objects or a new root choice. -/
theorem exists_originalNativeNormalization :
    ∃ d : WeierstrassCurve.Affine.CoordinateRing (Curve (divisionSourceParameter h27 D htwo w hb)),
      d ≠ 0 ∧ ∃ Φ : QFieldX (localCurve h27 D w).E (localCurve h27 D w).level →ₐ[K h27 D w]
        FractionRing (Localization.Away d),
        ∃ f : (nativeAffine h27 D w).R →+*
          SourceNormalization (localCurve h27 D w).E (localCurve h27 D w).level Φ,
          Function.Injective f ∧ ∀ a : K h27 D w,
            normalizationValue (localCurve h27 D w).E (localCurve h27 D w).level Φ
              (f (algebraMap (K h27 D w) (nativeAffine h27 D w).R a)) =
              algebraMap (K h27 D w) (FractionRing (Localization.Away d)) a := by
  obtain ⟨d,hd,⟨Φ⟩⟩ := exists_originalQFieldMap h27 D htwo w hw hb z tau htau 0
  let f := (nativeNormalizationMap (localCurve h27 D w).E (localCurve h27 D w).level
    (localCurve h27 D w).M Φ).comp (nativeCoordinateEquiv h27 D w).toRingHom
  letI : IsDomain (Localization.Away d) := IsLocalization.Away.isDomain _ hd
  refine ⟨d,hd,Φ,f,?_,fun a => ?_⟩
  · exact (nativeNormalizationMap_injective (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M Φ).comp (nativeCoordinateEquiv h27 D w).injective
  · change normalizationValue (localCurve h27 D w).E (localCurve h27 D w).level Φ
      (nativeNormalizationMap (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M Φ ((nativeCoordinateEquiv h27 D w)
          (algebraMap (K h27 D w) (nativeAffine h27 D w).R a))) = _
    rw [AlgEquiv.commutes]
    exact nativeNormalizationMap_base (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M Φ a

include hw z in
/-- Close the fourth-root premise from the ORIGINAL global data, retaining
one common-zero normalization and every original z-root choice. -/
theorem exists_canonicalOriginalNativeNormalization :
    ∃ d : WeierstrassCurve.Affine.CoordinateRing (Curve (divisionSourceParameter h27 D htwo w hb)),
      d ≠ 0 ∧ ∃ Φ : QFieldX (localCurve h27 D w).E (localCurve h27 D w).level →ₐ[K h27 D w]
        FractionRing (Localization.Away d),
        ∃ f : (nativeAffine h27 D w).R →+*
          SourceNormalization (localCurve h27 D w).E (localCurve h27 D w).level Φ,
          Function.Injective f ∧ ∀ a : K h27 D w,
            normalizationValue (localCurve h27 D w).E (localCurve h27 D w).level Φ
              (f (algebraMap (K h27 D w) (nativeAffine h27 D w).R a)) =
              algebraMap (K h27 D w) (FractionRing (Localization.Away d)) a := by
  exact exists_originalNativeNormalization h27 D htwo w hw hb z
    (ActualOriginalThetaQEvaluationAnalytic.fourthRootUnit h27 D w)
    (ActualOriginalThetaQEvaluationAnalytic.fourthRootUnit_sq h27 D w)

end Iut.SourceFaithful.GateAOriginalNativeNormalization
#print axioms Iut.SourceFaithful.GateAOriginalNativeNormalization.nativeNormalizationMap
#print axioms Iut.SourceFaithful.GateAOriginalNativeNormalization.nativeNormalizationMap_value
#print axioms Iut.SourceFaithful.GateAOriginalNativeNormalization.nativeNormalizationMap_base
#print axioms Iut.SourceFaithful.GateAOriginalNativeNormalization.nativeNormalizationMap_injective
#print axioms Iut.SourceFaithful.GateAOriginalNativeNormalization.exists_originalNativeNormalization

#print axioms Iut.SourceFaithful.GateAOriginalNativeNormalization.exists_canonicalOriginalNativeNormalization
