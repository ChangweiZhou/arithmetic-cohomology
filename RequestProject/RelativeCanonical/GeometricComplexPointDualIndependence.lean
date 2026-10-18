import RequestProject.RelativeCanonical.GeometricComplexPointDualEvaluation

/-! Independence of the original point-dual comparison from the frame and
point lift on a fixed open. The two comparisons act on the original sheaf
pullback carriers and preserve the independently defined section evaluation. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
  (hp : pU ≫ U.ι = p) (hpU : Set.range p ⊆ (U : Set X))
  (ξ : Γ(F, U)) (hξ : IsFrameOn ξ U)

include pU hp in
/-- Both original point-fibre frame images are generators, so a bilinear
pairing on the actual carriers is fixed by its value on that pair. -/
theorem geometricComplexPointPairing_ext
    (B B' : GeometricComplexPointFibre (dual F) p →ₗ[ℂ]
      Module.Dual ℂ (GeometricComplexPointFibre F p))
    (h : B (geometricComplexPointSection (dual F) p U hpU (dualFrame ξ hξ))
        (geometricComplexPointSection F p U hpU ξ) =
      B' (geometricComplexPointSection (dual F) p U hpU (dualFrame ξ hξ))
        (geometricComplexPointSection F p U hpU ξ)) : B = B' := by
  let c := geometricComplexPointFibreCoordinates F p U pU hp
    (sectionFrameRestrictionUnitIso F U ξ hξ)
  let cD := geometricComplexPointDualFrameCoordinates F p U pU hp ξ hξ
  let v := geometricComplexPointSection F p U hpU ξ
  let d := geometricComplexPointSection (dual F) p U hpU (dualFrame ξ hξ)
  have hv : c v = 1 :=
    geometricComplexPointFibreCoordinates_section F p U pU hp hpU ξ hξ
  have hd : cD d = 1 :=
    geometricComplexPointFibreCoordinates_section (dual F) p U pU hp hpU
      (dualFrame ξ hξ) (isFrameOn_dualFrame ξ hξ)
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  have hf : f = cD f • d := by
    apply cD.injective
    rw [cD.map_smul, hd, smul_eq_mul, mul_one]
  have hx : x = c x • v := by
    apply c.injective
    rw [c.map_smul, hv, smul_eq_mul, mul_one]
  rw [hf, hx, B.map_smul, B'.map_smul]
  change cD f • (B d (c x • v)) = cD f • (B' d (c x • v))
  rw [(B d).map_smul, (B' d).map_smul]
  exact congrArg (fun z : ℂ => cD f • (c x • z)) h

include hpU in
/-- Changing the original frame or its lift leaves the actual point-dual
comparison unchanged. No pairing-coherence premise is supplied. -/
theorem geometricComplexPointDualComparisonOfFrame_independent
    (pU' : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp' : pU' ≫ U.ι = p)
    (ξ' : Γ(F, U)) (hξ' : IsFrameOn ξ' U) :
    geometricComplexPointDualComparisonOfFrame F p U pU hp ξ hξ =
      geometricComplexPointDualComparisonOfFrame F p U pU' hp' ξ' hξ' := by
  apply LinearEquiv.toLinearMap_injective
  apply geometricComplexPointPairing_ext F p U pU hp hpU ξ hξ
  change geometricComplexPointDualComparisonOfFrame F p U pU hp ξ hξ _ _ =
    geometricComplexPointDualComparisonOfFrame F p U pU' hp' ξ' hξ' _ _
  rw [geometricComplexPointDualComparisonOfFrame_generators,
    geometricComplexPointDualComparisonOfFrame_sections F p U pU' hp' hpU ξ' hξ',
    dualFrame_eval_frame, map_one, map_one]

end ArithCoh.RelativeCanonical
