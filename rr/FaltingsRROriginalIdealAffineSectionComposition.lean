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

private theorem originalIdealAffineSection_generic {A : CommRingCat.{0}}
    {P Q Q' T1 : (Spec A).Modules} {M3 N : ModuleCat.{0} A}
    (a : P ⟶ Q) (ai : Q ⟶ P) (hai : ai ≫ a = 𝟙 Q) (b : Q ⟶ Q') (e3 : Q' ⟶ tilde M3)
    (f : M3 ⟶ N) (m : P ⟶ T1) (aff : T1 ⟶ tilde N)
    (hcomp : m ≫ aff = a ≫ b ≫ e3 ≫ (tilde.functor A).map f)
    (x : Γ(P, ⊤)) (y : Γ(Q, ⊤)) (y' : Γ(Q', ⊤)) (x1 : Γ(T1, ⊤)) (u : M3) (v : N)
    (hp : ai.app ⊤ y = x) (hg : b.app ⊤ y = y') (hn : m.app ⊤ x = x1)
    (ht : @Eq Γ(tilde N, ⊤) (aff.app ⊤ x1) (tilde.toOpen N ⊤ v))
    (hu : (tilde.isoTop M3).hom u = e3.app ⊤ y') : f u = v := by
  apply (ConcreteCategory.bijective_of_isIso (tilde.isoTop N).hom).injective
  have hy : a.app ⊤ (ai.app ⊤ y) = y := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, hai]; rfl
  have key : (m ≫ aff).app ⊤ x = ((tilde.functor A).map f).app ⊤ (e3.app ⊤ y') := by
    rw [hcomp, ← hp, ← hg]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hy]
    rfl
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hn, ht, ← hu] at key
  have h1 := congrArg (fun k => k u) (tilde.toOpen_map_app f ⊤)
  exact h1.symm.trans key.symm

private theorem originalIdealAffineSection_generic₂ {T R S : CommRingCat.{0}}
    (d : T ⟶ R) (k : R ⟶ S) (L : ModuleCat.{0} T) {Z : Scheme.{0}}
    (I' : Z.Modules) (g : Spec R ⟶ Z) (f2 : Spec S ⟶ Z) (hb : Spec.map k ≫ g = f2)
    (e : (Scheme.Modules.pullback g).obj I' ⟶ tilde ((ModuleCat.extendScalars d.hom).obj L))
    (e3 : (Scheme.Modules.pullback f2).obj I' ⟶
      tilde ((ModuleCat.extendScalars (d ≫ k).hom).obj L))
    (hcomp : (Scheme.Modules.pullback (Spec.map k)).map e ≫
        (affineTildePullbackIso k).hom.app ((ModuleCat.extendScalars d.hom).obj L) =
      (Scheme.Modules.pullbackComp (Spec.map k) g).hom.app I' ≫
        (Scheme.Modules.pullbackCongr hb).hom.app I' ≫ e3 ≫ (tilde.functor S).map
        ((ModuleCat.extendScalarsComp d.hom k.hom).hom.app L))
    (V : Z.Opens) (s : Γ(I', V)) (hV : ⊤ ≤ g ⁻¹ᵁ V) (hV' : ⊤ ≤ f2 ⁻¹ᵁ V)
    (u : (ModuleCat.extendScalars (d ≫ k).hom).obj L)
    (z : (ModuleCat.extendScalars d.hom).obj L)
    (hz : (tilde.isoTop _).hom z = e.app ⊤ (pullbackSectionTop g I' V hV s))
    (hu : (tilde.isoTop _).hom u = e3.app ⊤ (pullbackSectionTop f2 I' V hV' s)) :
    (ModuleCat.extendScalarsComp d.hom k.hom).hom.app L u = (1 : S) ⊗ₜ[R,k.hom] z := by
  have hc : ⊤ ≤ (Spec.map k ≫ g) ⁻¹ᵁ V := by rw [hb]; exact hV'
  have hp := pullbackSectionTop_comp (Spec.map k) g I' V hV hc s
  have hg := pullbackSectionTop_congr hb I' V hc hV' s
  have hn := pullbackSectionTop_map (Spec.map k) e ⊤ (by simp)
    (pullbackSectionTop g I' V hV s)
  have ht := affineTildePullbackIso_sectionTop k ((ModuleCat.extendScalars d.hom).obj L) z
  rw [show tilde.toOpen _ ⊤ z = e.app ⊤ (pullbackSectionTop g I' V hV s) from hz] at ht
  exact originalIdealAffineSection_generic _ _
    (Iso.inv_hom_id_app (Scheme.Modules.pullbackComp (Spec.map k) g) I') _ e3 _ _ _ hcomp
    _ _ _ _ u _ hp hg hn ht hu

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
  have hz : (tilde.isoTop _).hom (originalIdealAffinePullbackSection i U hU δ V hV s) =
      (originalIdealAffinePullbackIso i U hU δ).hom.app ⊤
        (pullbackSectionTop (Spec.map δ ≫ hU.fromSpec) I V hV s) :=
    (tilde.isoTop _).inv_hom_id_apply _
  have hu : (tilde.isoTop _).hom
      (originalIdealAffinePullbackSection i U hU (δ ≫ ε) V hV' s) =
      (originalIdealAffinePullbackIso i U hU (δ ≫ ε)).hom.app ⊤
        (pullbackSectionTop (Spec.map (δ ≫ ε) ≫ hU.fromSpec) I V hV' s) :=
    (tilde.isoTop _).inv_hom_id_apply _
  exact originalIdealAffineSection_generic₂ δ ε J I (Spec.map δ ≫ hU.fromSpec)
    (Spec.map (δ ≫ ε) ≫ hU.fromSpec) _ (originalIdealAffinePullbackIso i U hU δ).hom
    (originalIdealAffinePullbackIso i U hU (δ ≫ ε)).hom
    (originalIdealAffinePullbackIso_comp i U hU δ ε) V s hV hV' _ _ hz hu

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
