import RequestProject.Archimedean.OriginalTensorPullbackNormalization
import RequestProject.Archimedean.OriginalPullbackSectionComposition

/-! The original tensor comparison retains its actual section generators
under refinement. No tensor-pullback compatibility is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open scoped TensorProduct

namespace ArithCoh.Archimedean.OriginalTensorPullbackNormalization

variable {X Y Z : Scheme.{0}}

private theorem sheafNatIso_hom_inv_apply {I : Type*} [Category I]
    {P Q : I ⥤ X.Modules} (e : P ≅ Q) (a : I)
    (W : X.Opens) (z : Γ(Q.obj a,W)) :
    (e.hom.app a).app W ((e.inv.app a).app W z) = z := by
  exact congrArg (fun t : Q.obj a ⟶ Q.obj a => t.app W z) (e.app a).inv_hom_id

/-- Restriction of the actual sheafification-unit tensor section is the
unit tensor of the two actual restrictions. -/
theorem sheafTensorSection_restrict (F G : X.Modules) {V W : X.Opens}
    (h : V ≤ W) (x : Γ(F,W)) (y : Γ(G,W)) :
    (sheafTensor F G).presheaf.map (homOfLE h).op
      (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)) =
    sheafTensorSection F G V
      (F.presheaf.map (homOfLE h).op x ⊗ₜ[Γ(X,V)]
        G.presheaf.map (homOfLE h).op y) := by
  exact (congrArg (fun z => z (x ⊗ₜ[Γ(X,W)] y))
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) F.val G.val)).naturality
        (homOfLE h).op)).symm

variable (f : X ⟶ Y) {ι : Type} (U : ι → Y.Opens) {F G : Y.Modules}
    (A : ∀ i, ModuleTrivialOn F (U i)) (B : ∀ i, ModuleTrivialOn G (U i))
    (hU : (⨆ i,U i) = ⊤)

/-- The constructed tensor comparison preserves the original pure section
on the full refined source, with its two original pullback units explicit. -/
theorem originalTensorPullbackIso_sectionTop
    (i : ι) (W : Y.Opens) (hW : W ≤ U i) (hTop : ⊤ ≤ f ⁻¹ᵁ W)
    (x : Γ(F,W)) (y : Γ(G,W)) :
    (originalTensorPullbackIso f U A B hU).hom.app ⊤
      (pullbackSectionTop f (sheafTensor F G) W hTop
        (sheafTensorSection F G W (x ⊗ₜ[Γ(Y,W)] y))) =
    sheafTensorSection ((Scheme.Modules.pullback f).obj F)
      ((Scheme.Modules.pullback f).obj G) ⊤
      (pullbackSectionTop f F W hTop x ⊗ₜ[Γ(X,⊤)]
        pullbackSectionTop f G W hTop y) := by
  rw [pullbackProjection_sectionTop,
    originalTensorPullbackIso_unit_tmul f U A B hU i W hW,
    sheafTensorSection_restrict]
  rfl

/-- On actual original tensor sections, a refinement follows the canonical
pullback-composition maps on both factors. This is derived from their unit
normalizations, without an independent monoidal comparison premise. -/
theorem originalTensorPullbackIso_composite_sectionTop
    (p : Z ⟶ X) (i : ι) (W : Y.Opens) (hW : W ≤ U i)
    (hTop : ⊤ ≤ f ⁻¹ᵁ W) (hComp : ⊤ ≤ (p ≫ f) ⁻¹ᵁ W)
    (x : Γ(F,W)) (y : Γ(G,W)) :
    (originalTensorPullbackIso (p ≫ f) U A B hU).hom.app ⊤
      (pullbackSectionTop (p ≫ f) (sheafTensor F G) W hComp
        (sheafTensorSection F G W (x ⊗ₜ[Γ(Y,W)] y))) =
    sheafTensorSection ((Scheme.Modules.pullback (p ≫ f)).obj F)
      ((Scheme.Modules.pullback (p ≫ f)).obj G) ⊤
      (((Scheme.Modules.pullbackComp p f).hom.app F).app ⊤
        (pullbackSectionTop p ((Scheme.Modules.pullback f).obj F) ⊤
          (by simp only [Scheme.Hom.preimage_top]; exact le_rfl)
          (pullbackSectionTop f F W hTop x)) ⊗ₜ[Γ(Z,⊤)]
       ((Scheme.Modules.pullbackComp p f).hom.app G).app ⊤
        (pullbackSectionTop p ((Scheme.Modules.pullback f).obj G) ⊤
          (by simp only [Scheme.Hom.preimage_top]; exact le_rfl)
          (pullbackSectionTop f G W hTop y))) := by
  rw [originalTensorPullbackIso_sectionTop (p ≫ f) U A B hU i W hW]
  rw [← pullbackSectionTop_comp p f F W hTop hComp x,
    ← pullbackSectionTop_comp p f G W hTop hComp y]
  rw [sheafNatIso_hom_inv_apply (Scheme.Modules.pullbackComp p f) F,
    sheafNatIso_hom_inv_apply (Scheme.Modules.pullbackComp p f) G]

end ArithCoh.Archimedean.OriginalTensorPullbackNormalization
