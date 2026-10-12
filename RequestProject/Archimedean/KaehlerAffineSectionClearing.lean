import RequestProject.Reuse.AnthropicKaehlerAffineSections
import RequestProject.Vasiu.ModuleOpenImmersionBasicOpenClearing

/-! Actual affine Kähler sections have denominator clearing and power-torsion
control. The proofs use the canonical Kähler localization map and the proved
bijection from differentials to the sections of the sheafification. -/

noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
namespace ArithCoh.Archimedean
universe u
variable {k : Type u} [CommRing k] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) (hU : IsAffineOpen U)

include hU in
 theorem kaehlerAffineSectionClearing :
    Scheme.Modules.HasBasicOpenClearing f.kaehler U := by
  constructor
  · intro a x
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra (X.basicOpen a)
    letI : Algebra Γ(X, U) Γ(X, X.basicOpen a) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom.toAlgebra
    letI : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen a) := by
      refine IsScalarTower.of_algebraMap_eq fun t => ?_
      have h := congrArg (fun φ => φ.hom t)
        (f.constToPresheaf.naturality (homOfLE (X.basicOpen_le a)).op)
      simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
        CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] using h
    letI : IsLocalization.Away a Γ(X, X.basicOpen a) := hU.isLocalization_basicOpen a
    let κ := KaehlerDifferential.map k k Γ(X, U) Γ(X, X.basicOpen a)
    letI : IsLocalizedModule (Submonoid.powers a) κ :=
      KaehlerDifferential.isLocalizedModule_map k Γ(X, U) Γ(X, X.basicOpen a)
        (Submonoid.powers a)
    obtain ⟨w, rfl⟩ :=
      (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f (hU.basicOpen a)).surjective x
    obtain ⟨⟨v, d⟩, hd⟩ := IsLocalizedModule.surj (Submonoid.powers a) κ w
    obtain ⟨n, hn⟩ := d.property
    change a ^ n = (d : Γ(X, U)) at hn
    change algebraMap Γ(X, U) Γ(X, X.basicOpen a) (d : Γ(X, U)) • w = κ v at hd
    rw [← hn, map_pow] at hd
    refine ⟨n, f.kaehlerToSections U v, ?_⟩
    change AnthropicKaehlerAffineSections.res f (X.basicOpen_le a)
      (f.kaehlerToSections U v) = _
    rw [AnthropicKaehlerAffineSections.res_toSh]
    change f.kaehlerToSections (X.basicOpen a) (κ v) = _
    rw [← hd]
    exact (f.kaehlerToSectionsₗ (X.basicOpen a)).map_smul _ _
  · intro a x hx
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra (X.basicOpen a)
    letI : Algebra Γ(X, U) Γ(X, X.basicOpen a) :=
      (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom.toAlgebra
    letI : IsScalarTower k Γ(X, U) Γ(X, X.basicOpen a) := by
      refine IsScalarTower.of_algebraMap_eq fun t => ?_
      have h := congrArg (fun φ => φ.hom t)
        (f.constToPresheaf.naturality (homOfLE (X.basicOpen_le a)).op)
      simpa only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
        CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] using h
    letI : IsLocalization.Away a Γ(X, X.basicOpen a) := hU.isLocalization_basicOpen a
    let κ := KaehlerDifferential.map k k Γ(X, U) Γ(X, X.basicOpen a)
    letI : IsLocalizedModule (Submonoid.powers a) κ :=
      KaehlerDifferential.isLocalizedModule_map k Γ(X, U) Γ(X, X.basicOpen a)
        (Submonoid.powers a)
    obtain ⟨v, rfl⟩ :=
      (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hU).surjective x
    have hv : κ v = κ 0 := by
      apply (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f (hU.basicOpen a)).injective
      rw [map_zero]
      change f.kaehlerToSections (X.basicOpen a) (κ v) =
        (f.kaehlerToSectionsₗ (X.basicOpen a)) 0
      rw [map_zero]
      exact (AnthropicKaehlerAffineSections.res_toSh f (X.basicOpen_le a) v).symm.trans hx
    obtain ⟨d, hd⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers a) (f := κ) hv
    obtain ⟨n, hn⟩ := d.property
    change a ^ n = (d : Γ(X, U)) at hn
    change (d : Γ(X, U)) • v = (d : Γ(X, U)) • (0 : KaehlerDifferential k Γ(X, U)) at hd
    rw [← hn, smul_zero] at hd
    refine ⟨n, ?_⟩
    change a ^ n • (f.kaehlerToSectionsₗ U) v = 0
    rw [← map_smul, hd, map_zero]

end ArithCoh.Archimedean
