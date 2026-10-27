import FaltingsRROriginalIdealAffinePullbackComposition
import RequestProject.Archimedean.OriginalLinePullbackSectionRefinement

/-! SOURCE ONLY / UNCOMPILED. Section-level application of the already
specified affine ideal receiver. All source opens are genuine original opens;
the two spectrum maps below need not be open immersions. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory
open ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ActualOmegaTensorRefinement
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {X Y : Scheme.{0}} (i : X ⟶ Y)
  [(immersionIdealSheaf i).IsQuasicoherent]
  (U : Y.Opens) (hU : IsAffineOpen U)
  {B A : CommRingCat.{0}} (δ : Γ(Y,U) ⟶ B)
local notation "I" => immersionIdealSheaf i
local notation "J" => ModuleCat.of Γ(Y,U) (RingHom.ker (i.app U).hom)

/-- Actual section in the prescribed original ideal tensor presentation. -/
def originalIdealAffinePullbackSection (V : Y.Opens)
    (hV : ⊤ ≤ (Spec.map δ ≫ hU.fromSpec) ⁻¹ᵁ V) (s : Γ(I,V)) :
    (ModuleCat.extendScalars δ.hom).obj J :=
  (tilde.isoTop _).inv ((originalIdealAffinePullbackIso i U hU δ).hom.app ⊤
    (pullbackSectionTop (Spec.map δ ≫ hU.fromSpec) I V hV s))

/-- A change of equal scalar expressions transports the actual section,
not only its ambient scalar value. -/
theorem originalIdealAffinePullbackSection_congr {δ' : Γ(Y,U) ⟶ B} (h : δ = δ')
    (V : Y.Opens) (hV : ⊤ ≤ (Spec.map δ ≫ hU.fromSpec) ⁻¹ᵁ V)
    (hV' : ⊤ ≤ (Spec.map δ' ≫ hU.fromSpec) ⁻¹ᵁ V) (s : Γ(I,V)) :
    (eqToIso (congrArg (fun d : Γ(Y,U) ⟶ B =>
      (ModuleCat.extendScalars d.hom).obj J) h)).hom
        (originalIdealAffinePullbackSection i U hU δ V hV s) =
      originalIdealAffinePullbackSection i U hU δ' V hV' s := by
  subst δ'
  rfl

/-- Pulling the actual section through a second scalar map gives its
literal tensor unit, with the canonical scalar-extension associator. -/
theorem originalIdealAffinePullbackSection_comp (ε : B ⟶ A)
    (V : Y.Opens) (hV : ⊤ ≤ (Spec.map δ ≫ hU.fromSpec) ⁻¹ᵁ V)
    (hV' : ⊤ ≤ (Spec.map (δ ≫ ε) ≫ hU.fromSpec) ⁻¹ᵁ V)
    (s : Γ(I,V)) :
    (ModuleCat.extendScalarsComp δ.hom ε.hom).hom.app J
      (originalIdealAffinePullbackSection i U hU (δ ≫ ε) V hV' s) =
    (1 : A) ⊗ₜ[B,ε.hom]
      (originalIdealAffinePullbackSection i U hU δ V hV s) := by
  let e := originalIdealAffinePullbackIso i U hU δ
  let z := originalIdealAffinePullbackSection i U hU δ V hV s
  have hz : tilde.toOpen _ ⊤ z =
      e.hom.app ⊤ (pullbackSectionTop (Spec.map δ ≫ hU.fromSpec) I V hV s) :=
    (tilde.isoTop _).inv_hom_id_apply _
  let heq : Spec.map ε ≫ (Spec.map δ ≫ hU.fromSpec) =
      Spec.map (δ ≫ ε) ≫ hU.fromSpec := by rw [Spec.map_comp,Category.assoc]
  let hc : ⊤ ≤ (Spec.map ε ≫ (Spec.map δ ≫ hU.fromSpec)) ⁻¹ᵁ V := by
    rw [heq]
    exact hV'
  have hcomp := congrArg
    (fun m => m.app ⊤
      (pullbackSectionTop (Spec.map ε)
        ((Scheme.Modules.pullback (Spec.map δ ≫ hU.fromSpec)).obj I)
        ⊤ (by simp)
        (pullbackSectionTop (Spec.map δ ≫ hU.fromSpec) I V hV s)))
    (originalIdealAffinePullbackIso_comp i U hU δ ε)
  have hp := pullbackSectionTop_comp (Spec.map ε)
    (Spec.map δ ≫ hU.fromSpec) I V hV hc s
  have hg := pullbackSectionTop_congr heq I V hc hV' s
  have hn := pullbackSectionTop_map (Spec.map ε) e.hom ⊤ (by simp)
    (pullbackSectionTop (Spec.map δ ≫ hU.fromSpec) I V hV s)
  have ht := affineTildePullbackIso_sectionTop ε
    ((ModuleCat.extendScalars δ.hom).obj J) z
  rw [hz] at ht
  simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply] at hcomp
  rw [hn] at hcomp
  replace hcomp := ht.symm.trans hcomp
  have hinv : ∀ x, ((Scheme.Modules.pullbackComp (Spec.map ε)
      (Spec.map δ ≫ hU.fromSpec)).hom.app I).app ⊤
      (((Scheme.Modules.pullbackComp (Spec.map ε) (Spec.map δ ≫ hU.fromSpec)).inv.app I).app ⊤
        x) = x := by
    intro x
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id_app]
    rfl
  rw [← hp, hinv, hg] at hcomp
  have hm := congrArg
    (fun m => m (originalIdealAffinePullbackSection i U hU (δ ≫ ε) V hV' s))
    (tilde.toOpen_map_app
      ((ModuleCat.extendScalarsComp δ.hom ε.hom).hom.app J) ⊤)
  apply (ConcreteCategory.bijective_of_isIso (tilde.isoTop _).hom).injective
  exact hm.symm.trans hcomp.symm

/-- Only the composite must lie in the original open. In particular this
applies to the original embedding followed by the prescribed packet. -/
theorem originalPullbackSectionTop_unit_comp
    {Z : Scheme.{0}} (p : Z ⟶ X) (M : Y.Modules)
    (V : Y.Opens) (hV : ⊤ ≤ (p ≫ i) ⁻¹ᵁ V) (s : Γ(M,V)) :
    ((Scheme.Modules.pullbackComp p i).inv.app M).app ⊤
      (pullbackSectionTop (p ≫ i) M V hV s) =
    pullbackSectionTop p ((Scheme.Modules.pullback i).obj M) (i ⁻¹ᵁ V) hV
      (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app V s) := by
  rw [pullbackProjection_sectionTop,pullbackComp_unit_section]
  rfl

/-- Restricting a genuine original section to a common open does not change
its actual global pullback-unit section. -/
theorem originalPullbackSectionTop_restrict
    {Z : Scheme.{0}} (p : Z ⟶ Y) (M : Y.Modules) {V V' : Y.Opens}
    (h : V' ≤ V) (hV : ⊤ ≤ p ⁻¹ᵁ V) (hV' : ⊤ ≤ p ⁻¹ᵁ V') (s : Γ(M,V)) :
    pullbackSectionTop p M V' hV' (M.presheaf.map (homOfLE h).op s) =
      pullbackSectionTop p M V hV s := by
  unfold pullbackSectionTop
  rw [pullbackUnit_restrict]
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction
