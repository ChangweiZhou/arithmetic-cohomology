module

public import RequestProject.SerreLambda.ExtAffineSectionRestriction

/-! The existing affine-chart pullback comparison on original sections.
The scalar-restriction calculation is made over abstract affine modules;
the actual two-chart comparison is then one explicit specialization. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u

/-- Evaluate an actual affine unit/section square on one original section.
The module objects and both coefficient rings remain explicit. -/
theorem affinePullbackUnit_generator_of_sections
    {B A : CommRingCat.{u}} (φ : B ⟶ A)
    (HU : (Spec B).Modules) (HV : (Spec A).Modules)
    (SU : ModuleCat.{u} B) (SV : ModuleCat.{u} A)
    (sU : (moduleSpecΓFunctor (R := B)).obj HU ≅ SU)
    (sV : (moduleSpecΓFunctor (R := A)).obj HV ≅ SV)
    (k : SU ⟶ (ModuleCat.restrictScalars φ.hom).obj SV)
    (e : (Scheme.Modules.pullback (Spec.map φ)).obj HU ≅ HV)
    (h : (moduleSpecΓFunctor (R := B)).map
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app HU ≫
          (Scheme.Modules.pushforward (Spec.map φ)).map e.hom) ≫
        (affinePushforwardSectionsNatIso φ).hom.app HV ≫
        (ModuleCat.restrictScalars φ.hom).map sV.hom = sU.hom ≫ k)
    (x : SU) :
    e.hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app HU).app ⊤)
        (sU.inv x)) = sV.inv (k x) := by
  have hx := ConcreteCategory.congr_hom h (sU.inv x)
  change sV.hom
      (e.hom.app ⊤
        ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app HU).app ⊤)
          (sU.inv x))) = k (sU.hom (sU.inv x)) at hx
  apply (ConcreteCategory.bijective_of_isIso sV.hom).1
  simpa only [Iso.inv_hom_id_apply] using hx

/-- The actual affine-chart restriction comparison takes the pullback unit
of an original section to that section's literal presheaf restriction. -/
theorem affineSpecPullbackUnit_generator {Y : Scheme.{u}} (M : Y.Modules)
    {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (x : Γ(M, U)) :
    (affineSpecPullbackRestrictionIso M hU hV h).hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (Y.presheaf.map (homOfLE h).op))).unit.app
          (M.restrict hU.fromSpec)).app ⊤)
        ((affineSpecSectionsIso M U hU).inv x)) =
    (affineSpecSectionsIso M V hV).inv (M.presheaf.map (homOfLE h).op x) := by
  exact affinePullbackUnit_generator_of_sections
    (B := Γ(Y, U)) (A := Γ(Y, V)) (Y.presheaf.map (homOfLE h).op)
    (M.restrict hU.fromSpec) (M.restrict hV.fromSpec)
    (ModuleCat.of Γ(Y, U) Γ(M, U)) (ModuleCat.of Γ(Y, V) Γ(M, V))
    (affineSpecSectionsIso M U hU) (affineSpecSectionsIso M V hV)
    (actualSectionRestriction M h) (affineSpecPullbackRestrictionIso M hU hV h)
    (affineSpecPullbackUnit_sections M hU hV h) x

end ArithCoh.SerreLambda
