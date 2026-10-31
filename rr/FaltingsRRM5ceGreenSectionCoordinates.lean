import FaltingsRRM5ceGreenCoordinates
import FaltingsRRHorizontalTraceFramePointTensor
import FaltingsRRM5ceGreenChartAnalytic

/-! # M5ce-close, Green dictionary, step 2a (generic): coordinates of point values of sections

For `f : Y ⟶ X`, a complex point `p` of `Y` and a section `s` of an `𝒪_X`-module `M` on `U`
(`p` over `U`), `pv(s)` is the point value at `p` of the pull-back section `f^* s`
(`geometricComplexPointSection` of the adjunction unit).

* `m5ce_unitEval_pointSection`: the unit coordinate of the point value of a regular function
  `c` on `Y` is its evaluation `actualPointEvaluation p V c`.
* `m5ce_unitCoord_pointSection`: the unit coordinate (the two unit pull-backs) of `pv(b)`,
  `b ∈ Γ(X, U)`, is the evaluation of `f^* b`.
* `m5ce_unitHomCoord_pointSection`: for `φ : M ⟶ 𝒪_X`, the functional
  `unit coordinate ∘ (φ at p)` on `pv(s)` is the evaluation of `f^*(φ s)` (`pointMap_section`).
* `m5ce_tau_pointSection`: the canonical point tensor of two point values is the point value of
  the pure tensor section (`receiver_pointSection_tmul`, `m5ce_tensorCoordinate_tau`, and
  injectivity of the receiver).

No private declaration of another module is named in this file, except through the macro
`nrc%` (`actualRRLiteralTensorPointCoordinates_receiver`, `FaltingsRRActualSignedTensorScalarReceiver`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.SerreLambda
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization ArithCoh.Archimedean.ThetaFamily
open ArithCoh.Faltings.RootCoordinateRefinement
open ArithCoh.Faltings.RiemannRochConstruction.TraceFramePointNorms
open scoped Classical TensorProduct

local macro "nrc%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

section Generic
variable {X Y : Scheme.{0}}

/-- The point value of `f^* s`. -/
abbrev m5cePv (f : Y ⟶ X) (p : Spec (CommRingCat.of ℂ) ⟶ Y) (M : X.Modules) (U : X.Opens)
    (hU : Set.range p ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y)) (s : Γ(M, U)) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) p :=
  geometricComplexPointSection ((Scheme.Modules.pullback f).obj M) p (f ⁻¹ᵁ U) hU
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U s)

/-- **The unit coordinate of the point value of a regular function is its evaluation.** -/
theorem m5ce_unitEval_pointSection (p : Spec (CommRingCat.of ℂ) ⟶ Y) (V : Y.Opens)
    (hr : Set.range p ⊆ (V : Set Y)) (c : Γ(Y, V)) :
    geometricComplexUnitFibreIso.hom
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map (pullbackUnitIso p).hom
        (geometricComplexPointSection (SheafOfModules.unit Y.ringCatSheaf) p V hr c)) =
      actualPointEvaluation p V hr c := by
  have htop : ⊤ ≤ p ⁻¹ᵁ V := fun x _ => hr ⟨x, rfl⟩
  have hnat := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf (pullbackUnitIso p).hom).naturality (homOfLE htop).op)
    (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
      (SheafOfModules.unit Y.ringCatSheaf)).app V c)
  change geometricComplexUnitFibreIso.hom ((pullbackUnitIso p).hom.app ⊤
    (((Scheme.Modules.pullback p).obj (SheafOfModules.unit Y.ringCatSheaf)).presheaf.map
      (homOfLE htop).op (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
        (SheafOfModules.unit Y.ringCatSheaf)).app V c))) = _
  change (pullbackUnitIso p).hom.app ⊤ _ = (Spec (CommRingCat.of ℂ)).presheaf.map
    (homOfLE htop).op ((pullbackUnitIso p).hom.app (p ⁻¹ᵁ V) _) at hnat
  rw [hnat, originalPullbackUnit_scalar, geometricComplexUnitFibreIso_hom_apply]
  rfl

/-- **The unit coordinate of the point value of `f^* b`.** -/
theorem m5ce_unitCoord_pointSection (f : Y ⟶ X) (p : Spec (CommRingCat.of ℂ) ⟶ Y)
    (U : X.Opens) (hU : Set.range p ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y)) (b : Γ(X, U)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback p).mapIso (pullbackUnitIso f) ≪≫ pullbackUnitIso p) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv
      (m5cePv f p (SheafOfModules.unit X.ringCatSheaf) U hU b) =
    actualPointEvaluation p (f ⁻¹ᵁ U) hU (f.app U b) := by
  simp only [Iso.toLinearEquiv_apply, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    ConcreteCategory.comp_apply]
  rw [pointMap_section, originalPullbackUnit_scalar, m5ce_unitEval_pointSection]

/-- **A unit-valued functional on point values.** -/
theorem m5ce_unitHomCoord_pointSection (f : Y ⟶ X) (p : Spec (CommRingCat.of ℂ) ⟶ Y)
    (M : X.Modules) (φ : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (U : X.Opens) (hU : Set.range p ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y)) (s : Γ(M, U)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback p).mapIso (pullbackUnitIso f) ≪≫ pullbackUnitIso p) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv
      ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        ((Scheme.Modules.pullback p).map ((Scheme.Modules.pullback f).map φ))
        (m5cePv f p M U hU s)) =
    actualPointEvaluation p (f ⁻¹ᵁ U) hU (f.app U (φ.app U s)) := by
  rw [← m5ce_unitCoord_pointSection f p U hU]
  congr 1
  unfold m5cePv
  rw [pointMap_section, pullbackUnit_naturality]

/-- **The canonical point tensor of point values is the point value of the pure tensor.** -/
theorem m5ce_tau_pointSection (f : Y ⟶ X) (p : Spec (CommRingCat.of ℂ) ⟶ Y)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (eM : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) p ≃ₗ[ℂ] ℂ)
    (eN : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj N) p ≃ₗ[ℂ] ℂ)
    (U : X.Opens) (hU : Set.range p ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y)) (a : Γ(M, U))
    (b : Γ(N, U)) :
    m5ceTau f p M N hM hN (m5cePv f p M U hU a) (m5cePv f p N U hU b) =
      m5cePv f p (sheafTensor M N) U hU (sheafTensorSection M N U (a ⊗ₜ[Γ(X, U)] b)) := by
  apply ((nrc% actualRRLiteralTensorPointCoordinates_receiver) f p M N hM hN eM eN).injective
  rw [m5ce_tensorCoordinate_tau]
  exact (receiver_pointSection_tmul f p M N hM hN eM eN U hU a b).symm

end Generic

end ArithCoh.Faltings.RiemannRochConstruction
