import FaltingsRRActualPrimeInverseEvaluation
import FaltingsSpecGammaTensor
import RequestProject.Archimedean.ThetaFamily.FamilyRigidification
import RequestProject.ClosedImmersion.LocalFrameQuasicoherent
import RequestProject.ClosedImmersion.AffineQuasicoherent
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion

/-! Source-only literal map applications for the actual signed metric fold.
No new tensor, inverse, Green, or order theory. These maps introduce no norm
fields: the eventual Green coordinates are arguments of these typed receivers
only, and the full signed metric is not asserted here. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.ClosedImmersion ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The two existing affine theorems at an abstract module boundary.
This converts the named local-rank-one predicate to its original frame
proposition before the module is a concrete double pullback. -/
private theorem actualRRLocallyRankOneCounit_receiver
    (F : (Spec (CommRingCat.of ℂ)).Modules) (hF : LocallyRankOne F) :
    IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) F) := by
  letI : F.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames F hF
  exact Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := CommRingCat.of ℂ) F

#print axioms actualRRLocallyRankOneCounit_receiver

/-- Direct scalar-coordinate consumer of the three existing tensor maps.
The actual result fibre is let-bound as a ModuleCat object and its canonical
additive and scalar-action fields are passed explicitly to LinearEquiv. This
bisects only instance inference on the same literal carrier. The three map
applications below are unchanged; no tensor map, frame, or metric is added. -/
private def actualRRLiteralTensorPointCoordinates_receiver
    {X Y : Scheme.{0}} (f : Y ⟶ X)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (eM : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) q ≃ₗ[ℂ] ℂ)
    (eN : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj N) q ≃ₗ[ℂ] ℂ) :
    let V : ModuleCat ℂ :=
      GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj (sheafTensor M N)) q
    @LinearEquiv ℂ ℂ inferInstance inferInstance (RingHom.id ℂ)
      (RingHom.id ℂ) inferInstance inferInstance
      V ℂ V.isAddCommGroup.toAddCommMonoid inferInstance V.isModule inferInstance := by
  let M' : Y.Modules := (Scheme.Modules.pullback f).obj M
  let N' : Y.Modules := (Scheme.Modules.pullback f).obj N
  let A : (Spec (CommRingCat.of ℂ)).Modules := (Scheme.Modules.pullback q).obj M'
  let B : (Spec (CommRingCat.of ℂ)).Modules := (Scheme.Modules.pullback q).obj N'
  have hM' : LocallyRankOne M' := pullback_locallyRankOne f M hM
  have hN' : LocallyRankOne N' := pullback_locallyRankOne f N hN
  have hA : LocallyRankOne A := pullback_locallyRankOne q M' hM'
  have hB : LocallyRankOne B := pullback_locallyRankOne q N' hN'
  dbg_trace "SIGNED SCALAR: DOUBLE PULLBACK RANKS BOUND"
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) A) := actualRRLocallyRankOneCounit_receiver A hA
  dbg_trace "SIGNED SCALAR: FIRST OPAQUE COUNIT APPLIED"
  letI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ) B) := actualRRLocallyRankOneCounit_receiver B hB
  dbg_trace "SIGNED SCALAR: SECOND OPAQUE COUNIT APPLIED"
  let VA : ModuleCat ℂ := (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj A
  let VB : ModuleCat ℂ := (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj B
  let a : VA ≃ₗ[ℂ] ℂ := eM
  let b : VB ≃ₗ[ℂ] ℂ := eN
  let T : ModuleCat ℂ := ModuleCat.of ℂ (VA ⊗[ℂ] VB)
  let scalar : T ≃ₗ[ℂ] ℂ := (TensorProduct.congr a b).trans (TensorProduct.lid ℂ ℂ)
  dbg_trace "SIGNED SCALAR: SCALAR COORDINATE BOUND"
  let e₁ := (Scheme.Modules.pullback q).mapIso (lineTensorPullbackIso f M N hM hN)
  dbg_trace "SIGNED SCALAR: FIRST TENSOR PULLBACK BOUND"
  let e₂ := lineTensorPullbackIso q M' N' hM' hN'
  dbg_trace "SIGNED SCALAR: SECOND TENSOR PULLBACK BOUND"
  let e₃ := specGammaTensorIso (R := CommRingCat.of ℂ) A B a b
  dbg_trace "SIGNED SCALAR: GAMMA TENSOR ISO BOUND"
  let eΓ := (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso (e₁ ≪≫ e₂) ≪≫ e₃
  dbg_trace "SIGNED SCALAR: FINAL LINEAR COMPOSITION"
  exact eΓ.toLinearEquiv.trans scalar

#print axioms actualRRLiteralTensorPointCoordinates_receiver
end ArithCoh.Faltings.RiemannRochConstruction
