import RequestProject.Archimedean.AffineTildePullbackUnitNormalization
import RequestProject.RelativeCanonical.OriginalPullbackTopSection

/-! The actual affine comparison sends the actual pullback of every tilde
section to its scalar-extension unit. No section normalization is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.RelativeCanonical

private theorem transportedAdjunction_unit_app
    {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G H : D ⥤ C} (a : F ⊣ G) (e : G ≅ H) (X : C) :
    (a.ofNatIsoRight e).unit.app X = a.unit.app X ≫ e.hom.app (F.obj X) := by
  simp only [Adjunction.ofNatIsoRight, Adjunction.mkOfHomEquiv_unit_app,
    Equiv.trans_apply, Adjunction.equivHomsetRightOfNatIso_apply,
    Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
  change (a.unit.app X ≫ 𝟙 _) ≫ e.hom.app (F.obj X) = _
  rw [Category.comp_id]

variable {T B : CommRingCat.{0}} (β : T ⟶ B) (M : ModuleCat.{0} T)

/-- The actual transported source unit is the literal top-section pullback. -/
theorem affineTildePullbackSourceAdjunction_unit_section (m : M) :
    (affineTildePullbackSourceAdjunction β).unit.app M m =
      pullbackSectionTop (Spec.map β) (tilde M) ⊤
        (by simp only [Scheme.Hom.preimage_top]; exact le_rfl)
        (tilde.toOpen M ⊤ m) := by
  rw [affineTildePullbackSourceAdjunction, transportedAdjunction_unit_app,
    Adjunction.comp_unit_app]
  change (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)).unit.app
      (tilde M)).app ⊤ (tilde.toOpen M ⊤ m)) =
    ((Scheme.Modules.pullback (Spec.map β)).obj (tilde M)).presheaf.map (𝟙 _)
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map β)).unit.app
        (tilde M)).app ⊤ (tilde.toOpen M ⊤ m))
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The actual target unit sends a section to its literal tensor `1 ⊗ m`. -/
theorem affineTildePullbackTargetAdjunction_unit_section (m : M) :
    (affineTildePullbackTargetAdjunction β).unit.app M m =
      tilde.toOpen ((ModuleCat.extendScalars β.hom).obj M) ⊤
        ((1 : B) ⊗ₜ[T,β.hom] m) := by
  rw [affineTildePullbackTargetAdjunction, Adjunction.comp_unit_app]
  rfl

private theorem section_of_unit_equation
    {N P : (Spec B).Modules} (q : N ⟶ P)
    (u : M ⟶ (ModuleCat.restrictScalars β.hom).obj
      ((moduleSpecΓFunctor (R := B)).obj N))
    (v : M ⟶ (ModuleCat.restrictScalars β.hom).obj
      ((moduleSpecΓFunctor (R := B)).obj P))
    (h : u ≫ (moduleSpecΓFunctor (R := B) ⋙ ModuleCat.restrictScalars β.hom).map q = v)
    (m : M) (s : Γ(N, ⊤)) (t : Γ(P, ⊤))
    (hu : u m = s) (hv : v m = t) : q.app ⊤ s = t := by
  rw [← hu, ← hv]
  exact congrArg (fun k => k m) h

/-- The actual affine tilde/pullback isomorphism sends every pulled-back tilde
section to the scalar-extension unit section, with no compatibility premise. -/
def affineTildePullbackIso_sectionTop (m : M) :=
  section_of_unit_equation β M ((affineTildePullbackIso β).hom.app M)
    ((affineTildePullbackSourceAdjunction β).unit.app M)
    ((affineTildePullbackTargetAdjunction β).unit.app M)
    (affineTildePullbackIso_unit β M) m
    (pullbackSectionTop (Spec.map β) (tilde M) ⊤
      (by simp only [Scheme.Hom.preimage_top]; exact le_rfl)
      (tilde.toOpen M ⊤ m))
    (tilde.toOpen ((ModuleCat.extendScalars β.hom).obj M) ⊤
      ((1 : B) ⊗ₜ[T,β.hom] m))
    (affineTildePullbackSourceAdjunction_unit_section β M m)
    (affineTildePullbackTargetAdjunction_unit_section β M m)

end ArithCoh.RelativeCanonical
