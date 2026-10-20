import Iut.Concrete.ThetaLocalConstruct.Data

/-!
# Original bad-place compatibility for the actual carried scalar structure

IUT I Definition3.1(a),(e) uses the SAME inclusions F_mod ⊂ F ⊂ K.
The existing InitialThetaData.towerModK was elaborated with canonical subtype
SMul, not algebraModK.toSMul. Its printed type is preserved in Inspect.log.
This file identifies the exact ordinary scalar statement and derives the
original selected-place badness from it. No comparison/height hypothesis.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalBadPlaceCompatibility
open NumberField WeierstrassCurve

section Canonical
variable (F : Type u) [Field F] [NumberField F] (E : WeierstrassCurve F) [E.IsElliptic]
variable {Fbar : Type u} [Field Fbar] [Algebra F Fbar]
variable (K : IntermediateField F Fbar)

/-- Freeze the SAME original subtype algebra used by IsBadPlace, before arbitrary data instances. -/
@[reducible] def canonicalModAlgebra : Algebra ↥(fieldOfModuli F E) ↥K := inferInstance

/-- The frozen original inclusion factors through the original field F. -/
theorem canonical_map_factorization :
    (canonicalModAlgebra F E K).algebraMap =
      (algebraMap F ↥K).comp (algebraMap ↥(fieldOfModuli F E) F) := rfl
end Canonical

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)

/-- The actual original field of moduli; no copied field. -/
abbrev ModField := ↥(fieldOfModuli D.F D.E)

/-- Exact ordinary scalar-map compatibility intended in the source theta-data tuple. -/
def ScalarMapCompatibility : Prop :=
  D.algebraModK.algebraMap = (canonicalModAlgebra D.F D.E D.prime.torsionField).algebraMap

/-- Correctly pinned tower: the THIRD action is EXPLICITLY the carried algebra's action. -/
def ExactCarriedTower : Prop :=
  @IsScalarTower (ModField D) D.F D.Kt
    (inferInstance : Algebra (ModField D) D.F).toSMul
    (inferInstance : Algebra D.F D.Kt).toSMul
    D.algebraModK.toSMul

/-- The EXISTING stored tower concerns the canonical action, exactly as its printed type shows. -/
theorem storedTower_isCanonical :
    @IsScalarTower (ModField D) D.F D.Kt
      (inferInstance : Algebra (ModField D) D.F).toSMul
      (inferInstance : Algebra D.F D.Kt).toSMul
      (canonicalModAlgebra D.F D.E D.prime.torsionField).toSMul := D.towerModK

/-- Map compatibility is equality of the actual two algebra structures, not proof irrelevance. -/
theorem compatible_iff_algebra_eq : ScalarMapCompatibility D ↔
    D.algebraModK = canonicalModAlgebra D.F D.E D.prime.torsionField := by
  constructor
  · intro h
    exact Algebra.algebra_ext _ _ (RingHom.ext_iff.mp h)
  · intro h
    exact congrArg (fun a : Algebra (ModField D) D.Kt => a.algebraMap) h

/-- The corrected, explicitly pinned tower PROVES the original scalar-map compatibility. -/
theorem compatible_of_exactTower (h : ExactCarriedTower D) : ScalarMapCompatibility D := by
  have hmap : D.algebraModK.algebraMap =
      (algebraMap D.F D.Kt).comp (algebraMap (ModField D) D.F) :=
    @IsScalarTower.algebraMap_eq (ModField D) D.F D.Kt _ _ _ _ _ D.algebraModK h
  exact hmap.trans (canonical_map_factorization D.F D.E D.prime.torsionField).symm

/-- Conversely, that ordinary map compatibility supplies precisely the corrected tower. -/
theorem exactTower_of_compatible (h : ScalarMapCompatibility D) : ExactCarriedTower D := by
  have hmap : D.algebraModK.algebraMap =
      (algebraMap D.F D.Kt).comp (algebraMap (ModField D) D.F) :=
    h.trans (canonical_map_factorization D.F D.E D.prime.torsionField)
  exact @IsScalarTower.of_algebraMap_eq' (ModField D) D.F D.Kt _ _ _ _ _ D.algebraModK hmap

/-- This is an exact characterization of the minimal tower-field correction. -/
theorem compatible_iff_exactTower : ScalarMapCompatibility D ↔ ExactCarriedTower D :=
  ⟨exactTower_of_compatible D,compatible_of_exactTower D⟩

/-- Transport the genuine selected prime's lies-over relation to the SAME canonical inclusions. -/
theorem selected_liesOver (h : ScalarMapCompatibility D) (w : FinitePlace (ModField D)) :
    @Iut.FinitePlace.LiesOver (ModField D) _ _ D.Kt _ _
      (canonicalModAlgebra D.F D.E D.prime.torsionField) (D.V.sectFin w) w := by
  have halg := (compatible_iff_algebra_eq D).mp h
  let selected : FinitePlace D.Kt := D.V.sectFin w
  have hrel := congrArg (fun a : Algebra (ModField D) D.Kt =>
    @Iut.FinitePlace.LiesOver (ModField D) _ _ D.Kt _ _ a selected w) halg
  exact hrel.mp (D.V.sectFin_liesOver w)

/-- The requested ORIGINAL bad-place implication, from the exact ordinary source inclusions. -/
theorem selected_isBad (h : ScalarMapCompatibility D) (w : FinitePlace (ModField D))
    (hw : w ∈ D.VBad) : Iut.IsBadK D (D.V.sectFin w) :=
  ⟨w,hw,selected_liesOver D h w⟩

/-- The corrected tower discharges hb for every original bad selected place. -/
theorem selected_isBad_of_exactTower (h : ExactCarriedTower D)
    (w : FinitePlace (ModField D)) (hw : w ∈ D.VBad) :
    Iut.IsBadK D (D.V.sectFin w) :=
  selected_isBad D (compatible_of_exactTower D h) w hw

end Iut.SourceFaithful.ActualOriginalBadPlaceCompatibility
