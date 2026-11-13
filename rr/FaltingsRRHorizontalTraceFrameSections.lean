import FaltingsRRHorizontalTraceFrameCarrier
import FaltingsRRActualGlobalNativeCartierTensorPointMetric

/-! Phase A3, carrier on local sections: the carrier `actualRRTraceFrameCarrier`
sends the native point value of (the E-pullback of) a local section `β` of `S`
on an open `W ⊆ C.X` to OUR point value of (the complex-fibre pullback of) `β`.
This is the input needed to evaluate both metrics of
`ActualRRTraceFramePointNorm` on the SAME pure-tensor section `s ⊗ t`. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical
local macro "nativeTransport%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualGlobalNativeCartierTensorPointMetric
    (`ArithCoh.Faltings.RiemannRochConstruction.NativePointTransport ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCarrier
local notation "Γp" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)

/-- Generic: the canonical E-then-point → fibre-then-point map on point values
of local sections. -/
theorem carrier_pointSection {X D Fb : Scheme.{0}} (ι : D ⟶ X) (πf : Fb ⟶ X) (F : X.Modules)
    (a : Spec (CommRingCat.of ℂ) ⟶ D) (q₀ : Spec (CommRingCat.of ℂ) ⟶ Fb)
    (hq : a ≫ ι = q₀ ≫ πf) (W : X.Opens) (hW : Set.range (q₀ ≫ πf) ⊆ (W : Set X))
    (hWa : Set.range a ⊆ (ι ⁻¹ᵁ W : Set D)) (hWq : Set.range q₀ ⊆ (πf ⁻¹ᵁ W : Set Fb))
    (β : Γ(F, W)) :
    ((Γp).mapIso ((Scheme.Modules.pullbackComp a ι).app F ≪≫
        (Scheme.Modules.pullbackCongr hq).app F ≪≫
        (Scheme.Modules.pullbackComp q₀ πf).symm.app F)).hom
      (geometricComplexPointSection ((Scheme.Modules.pullback ι).obj F) a (ι ⁻¹ᵁ W) hWa
        (((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app F).app W β)) =
    geometricComplexPointSection ((Scheme.Modules.pullback πf).obj F) q₀ (πf ⁻¹ᵁ W) hWq
      (((Scheme.Modules.pullbackPushforwardAdjunction πf).unit.app F).app W β) := by
  have h₁ := (nativeTransport% root_pointSection_pullbackComp) ι F a W (ι ⁻¹ᵁ W) le_rfl hWa β
  have h₂ := (nativeTransport% root_pointSection_pullbackComp) πf F q₀ W (πf ⁻¹ᵁ W) le_rfl hWq β
  have hid : ∀ {Y : Scheme.{0}} (G : Y.Modules) (U : Y.Opens) (s : Γ(G, U)),
      G.presheaf.map (homOfLE (le_refl U)).op s = s := fun G U s =>
    ConcreteCategory.congr_hom (G.presheaf.map_id _) s
  rw [hid] at h₁ h₂
  have h₃ := (nativeTransport% pointSectionCongr) F hq W
    (by rintro _ ⟨x, rfl⟩; exact hWa ⟨x, rfl⟩) hW β
  rw [Functor.mapIso_trans, Functor.mapIso_trans, Iso.trans_hom, Iso.trans_hom,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h₁, h₃, ← h₂]
  change ((Γp).map ((Scheme.Modules.pullbackComp q₀ πf).hom.app F ≫
    (Scheme.Modules.pullbackComp q₀ πf).inv.app F)) _ = _
  rw [Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCarrier

open NumberField ArithCoh.Curves ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
open TraceFrameCarrier
attribute [local instance] actualBasicSectionsCoordinateAlgebra RestrictScalars.moduleOrig
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier
local instance sectionsGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
attribute [local instance] coordinateAlgebra
variable (j : actualHorizontalResidueSupportIndex C E σ)

/-- The carrier on point values of local sections of `S`. -/
theorem actualRRTraceFrameCarrier_pointSection (W : C.X.Opens)
    (hW : Set.range ((primeHorizontalOriginalPoint C₀ E σ j).val ≫ complexFibreι C₀ σ) ⊆
      (W : Set C.X)) (β : Γ(S, W)) :
    actualRRTraceFrameCarrier C E σ j
        (geometricComplexPointSection ((Scheme.Modules.pullback E.ι).obj S)
          (actualHorizontalResidueDivisorPoint C E σ j) (E.ι ⁻¹ᵁ W)
          (by
            rintro _ ⟨x, rfl⟩
            change (actualHorizontalResidueDivisorPoint C E σ j ≫ E.ι) x ∈ (W : Set C.X)
            rw [← actualHorizontalResidueDivisorPoint_arithmetic]
            exact hW ⟨x, rfl⟩)
          (((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app S).app W β)) =
      geometricComplexPointSection (complexLine C₀ σ S) (primeHorizontalOriginalPoint C₀ E σ j).val
        (complexFibreι C₀ σ ⁻¹ᵁ W) (by rintro _ ⟨x, rfl⟩; exact hW ⟨x, rfl⟩)
        (((Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C₀ σ)).unit.app S).app W β) := by
  rw [actualRRTraceFrameCarrier_apply]
  exact carrier_pointSection E.ι (complexFibreι C₀ σ) S (actualHorizontalResidueDivisorPoint C E σ j)
    (primeHorizontalOriginalPoint C₀ E σ j).val
    (actualHorizontalResidueDivisorPoint_arithmetic C E σ j).symm W hW _ _ β

end ArithCoh.Faltings.RiemannRochConstruction
