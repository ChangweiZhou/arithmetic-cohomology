import FaltingsRRActualResiduePointTensorRaw

/-! Attach the SAME sequential native E-then-point section to the actual
omegaAdj/Cartier tensor arrow. Immediate metric call site: native raw section
through actual point pullback,then SAME global-e J relation and ξ(t)=1. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
private theorem residueSequentialPullback_unit {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
      (Scheme.Modules.pushforward (f ≫ g)).map
        ((Scheme.Modules.pullbackComp f g).inv.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
        (Scheme.Modules.pushforward g).map
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            ((Scheme.Modules.pullback g).obj M)) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app
          ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)) := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  simpa only [Scheme.Modules.conjugateEquiv_pullbackComp_inv,
    Adjunction.comp_unit_app,Functor.comp_obj,Category.assoc] using h.symm

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)

/-- Sequential ACTUAL native E-restriction and point pullback,not a separate
chosen composite section. The tensor arrow has exact unit normalization. -/
theorem actualHorizontalResiduePointTensorIso_sequential_section
    (k : actualResidueFrameIndex C) (W : C.X.Opens)
    (hW : W ≤ actualResidueFrameOpen C E k)
    (x : Γ(omegaAdj C,W))
    (y : Γ(lineInverse (immersionIdealSheaf E.ι) E.cartier,W)) :
    let p := actualHorizontalResidueDivisorPoint C E σ i
    let f := p ≫ E.ι
    let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit
    (actualHorizontalResiduePointTensorIso C E σ i).hom.app (f ⁻¹ᵁ W)
      ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
        (actualHorizontalResidueRestriction C E)).app (E.ι ⁻¹ᵁ W))
        ((((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app
          (actualHorizontalResidueLine C E)).app W)
          (sheafTensorSection (omegaAdj C) (lineInverse (immersionIdealSheaf E.ι) E.cartier) W
            (x ⊗ₜ[Γ(C.X,W)] y)))) =
    sheafTensorSection ((Scheme.Modules.pullback f).obj (omegaAdj C))
      ((Scheme.Modules.pullback f).obj (lineInverse (immersionIdealSheaf E.ι) E.cartier)) (f ⁻¹ᵁ W)
      (((η.app (omegaAdj C)).app W x) ⊗ₜ[Γ(Spec (CommRingCat.of ℂ),f ⁻¹ᵁ W)]
        ((η.app (lineInverse (immersionIdealSheaf E.ι) E.cartier)).app W y)) := by
  dsimp only
  let p := actualHorizontalResidueDivisorPoint C E σ i
  let N := actualHorizontalResidueLine C E
  let s := sheafTensorSection (omegaAdj C) (lineInverse (immersionIdealSheaf E.ι) E.cartier) W
    (x ⊗ₜ[Γ(C.X,W)] y)
  have hc := congrArg (fun q => q.app W s) (residueSequentialPullback_unit p E.ι N)
  change ((Scheme.Modules.pullbackComp p E.ι).inv.app N).app ((p ≫ E.ι) ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction (p ≫ E.ι)).unit.app N).app W s) =
    (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
      ((Scheme.Modules.pullback E.ι).obj N)).app (E.ι ⁻¹ᵁ W))
      (((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N).app W s) at hc
  have ht := congrArg
    (fun z => (actualHorizontalResiduePointTensorIso C E σ i).hom.app ((p ≫ E.ι) ⁻¹ᵁ W) z) hc
  exact ht.symm.trans (actualHorizontalResiduePointTensorIso_section C E σ i k W hW x y)
/-- The actual native raw restriction section at its SAME point splits into
exactly the original raw omegaAdj and inverse-Cartier factors. This is the
normalization consumed by J*e(raw beta)=dt and ξ(t)=1 in the metric. -/
theorem actualHorizontalResiduePointTensorIso_native_raw
    (k : actualResidueFrameIndex C) :
    let U := actualResidueFrameOpen C E k
    let p := actualHorizontalResidueDivisorPoint C E σ i
    let f := p ≫ E.ι
    let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit
    (actualHorizontalResiduePointTensorIso C E σ i).hom.app (f ⁻¹ᵁ U)
      ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
        (actualHorizontalResidueRestriction C E)).app (E.ι ⁻¹ᵁ U))
        (actualHorizontalResidueRestrictionRawGenerator C E k)) =
    sheafTensorSection ((Scheme.Modules.pullback f).obj (omegaAdj C))
      ((Scheme.Modules.pullback f).obj (lineInverse (immersionIdealSheaf E.ι) E.cartier)) (f ⁻¹ᵁ U)
      (((η.app (omegaAdj C)).app U (actualResidueOmegaRawGenerator C E k U le_rfl))
        ⊗ₜ[Γ(Spec (CommRingCat.of ℂ),f ⁻¹ᵁ U)]
        ((η.app (lineInverse (immersionIdealSheaf E.ι) E.cartier)).app U
          (((actualResidueInverseCoordinates C E k).e U le_rfl).symm 1))) := by
  dsimp only
  rw [actualHorizontalResidueRestrictionRawGenerator_tensor]
  exact actualHorizontalResiduePointTensorIso_sequential_section C E σ i k
    (actualResidueFrameOpen C E k) le_rfl
    (actualResidueOmegaRawGenerator C E k (actualResidueFrameOpen C E k) le_rfl)
    (((actualResidueInverseCoordinates C E k).e (actualResidueFrameOpen C E k) le_rfl).symm 1)

end ArithCoh.Faltings.RiemannRochConstruction
