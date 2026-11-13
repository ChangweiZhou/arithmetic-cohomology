import FaltingsRRActualResidueComplexTensor
import RequestProject.RelativeCanonical.GeometricComplexPointSection
import Mathlib.CategoryTheory.Adjunction.Mates

/-! SAME original arithmetic/complex point-section factor triangle.
Narrow private body reuse of root's checked pullback-composition unit proof;
public consumer is the actual original arithmetic-surface support square.
This attaches native Ω,Cartier inverse and N factor sections to SAME e.
No point/evaluation/tensor/frame compatibility premise is supplied. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResidueComplexFactorSections
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Modules)

private theorem unit_section (W : Z.Opens) (s : Γ(F,W)) :
    ((Scheme.Modules.pullbackComp f g).hom.app F).app ((f ≫ g) ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj F)).app (g ⁻¹ᵁ W)
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app W s)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app F).app W s := by
  have hu := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv F
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hu
  have hv := congrArg (fun α => α ≫ (Scheme.Modules.pushforward (f ≫ g)).map
    ((Scheme.Modules.pullbackComp f g).hom.app F)) hu
  simp only [Category.assoc,← Functor.map_comp,Iso.inv_hom_id_app] at hv
  rw [Adjunction.comp_unit_app] at hv
  have he := ConcreteCategory.congr_hom (congrArg (fun α => α.app W) hv) s
  exact he


variable {A B : Scheme.{0}} (f : B ⟶ A) (F : A.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ B)

private theorem point_section_comp (W : A.Opens) (U : B.Opens)
    (hU : U ≤ f ⁻¹ᵁ W) (hpU : Set.range p ⊆ (U : Set B)) (β : Γ(F,W)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map (((Scheme.Modules.pullbackComp p f).app F).hom))
      (geometricComplexPointSection ((Scheme.Modules.pullback f).obj F) p U hpU
        (((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE hU).op
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W β))) =
      geometricComplexPointSection F (p ≫ f) W
        (by rintro _ ⟨x,rfl⟩; exact hU (hpU ⟨x,rfl⟩)) β := by
  rw [geometricComplexPointSection_restrict]
  let e := (Scheme.Modules.pullbackComp p f).hom.app F
  let hp : ⊤ ≤ p ⁻¹ᵁ (f ⁻¹ᵁ W) := by
    intro x _
    exact hU (hpU ⟨x,rfl⟩)
  let b := (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
      ((Scheme.Modules.pullback f).obj F)).app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W β))
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf e).naturality (homOfLE hp).op) b
  dsimp only [geometricComplexPointSection]
  change e.app ⊤
    (((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback f).obj F)).presheaf.map
      (homOfLE hp).op b) = _
  change e.app ⊤
    (((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback f).obj F)).presheaf.map
      (homOfLE hp).op b) =
    ((Scheme.Modules.pullback (p ≫ f)).obj F).presheaf.map (homOfLE hp).op
      (e.app (p ⁻¹ᵁ (f ⁻¹ᵁ W)) b) at hn
  rw [hn]
  dsimp only [e,b]
  exact congrArg (fun s => ((Scheme.Modules.pullback (p ≫ f)).obj F).presheaf.map
    (homOfLE hp).op s) (unit_section p f F W β)


private theorem point_section_congr {X : Scheme.{0}} (F : X.Modules)
    {p q : Spec (CommRingCat.of ℂ) ⟶ X} (h : p = q)
    (W : X.Opens) (hp : Set.range p ⊆ (W : Set X))
    (hq : Set.range q ⊆ (W : Set X)) (s : Γ(F,W)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullbackCongr h).app F)).hom
      (geometricComplexPointSection F p W hp s) = geometricComplexPointSection F q W hq s := by
  cases h
  simp [Scheme.Modules.pullbackCongr]
end ResidueComplexFactorSections
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)
  (W : C.X.Opens) (U : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
  (hU : U ≤ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ W)
  (hpU : Set.range (actualHorizontalResidueSupportPoint C E σ i).val ⊆
    (U : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)))

include U hU hpU in
/-- Arithmetic support factorization produces range membership;no original
section/frame compatibility is input. -/
theorem actualHorizontalResidueFactorPoint_range :
    Set.range (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι) ⊆ (W : Set C.X) := by
  rw [← actualHorizontalResidueDivisorPoint_arithmetic C E σ i]
  rintro _ ⟨x,rfl⟩
  exact hU (hpU ⟨x,rfl⟩)

/-- The EXACT previously published complex/arithmetic factor iso carries
point pullback of the restricted complex adjunction-unit section to the
SAME original arithmetic point section. Specialize F=omegaAdj,inverseI,N.
No replacement point/vector map or scalar comparison premise occurs. -/
theorem actualHorizontalResidueComplexFactor_section (F : C.X.Modules) (β : Γ(F,W)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (actualHorizontalResidueComplexFactorSheafIso C E σ i F)).hom
      (geometricComplexPointSection (complexLine C.toProjectiveFlatRelativeCurve σ F)
        (actualHorizontalResidueSupportPoint C E σ i).val U hpU
        ((complexLine C.toProjectiveFlatRelativeCurve σ F).presheaf.map (homOfLE hU).op
          (((Scheme.Modules.pullbackPushforwardAdjunction
            (complexFibreι C.toProjectiveFlatRelativeCurve σ)).unit.app F).app W β))) =
    geometricComplexPointSection F (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι) W
      (actualHorizontalResidueFactorPoint_range C E σ i W U hU hpU) β := by
  simp only [actualHorizontalResidueComplexFactorSheafIso,complexLine,Functor.mapIso_hom,
    Iso.trans_hom,Functor.map_comp,ConcreteCategory.comp_apply]
  have hs := ResidueComplexFactorSections.point_section_comp
    (complexFibreι C.toProjectiveFlatRelativeCurve σ) F
    (actualHorizontalResidueSupportPoint C E σ i).val W U hU hpU β
  let hpW : Set.range ((actualHorizontalResidueSupportPoint C E σ i).val ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ) ⊆ (W : Set C.X) := by
    rintro _ ⟨x,rfl⟩
    exact hU (hpU ⟨x,rfl⟩)
  have hc := ResidueComplexFactorSections.point_section_congr F
    (actualHorizontalResidueDivisorPoint_arithmetic C E σ i) W hpW
    (actualHorizontalResidueFactorPoint_range C E σ i W U hU hpU) β
  exact (congrArg (fun v =>
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
      (((Scheme.Modules.pullbackCongr (actualHorizontalResidueDivisorPoint_arithmetic C E σ i)).app F).hom)) v)
    hs).trans hc
end ArithCoh.Faltings.RiemannRochConstruction
