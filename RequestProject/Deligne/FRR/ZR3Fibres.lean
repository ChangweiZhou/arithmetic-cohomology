import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.Reuse.AnthropicKaehlerModule
import RequestProject.ClosedImmersion.LocalFrameQuasicoherent
import RequestProject.BaseLinear.SchemeActionCore

/-! # Row Z15 `hdual` (R3) step 3, FRR-free inputs (worker wF1)

Small facts used with FRR's rectangle tensor comparison (`docs/consumer_patches/FaltingsZetaR3Rectangle.lean`):
* `frrR3_restrict_isQuasicoherent`: `E|_{Spec Γ(U)}` is quasicoherent for `E` locally rank one, `U` affine (the instance
  argument of FRR's `tensorModuleEquiv`);
* `frrR3_spec_sectionsAlgebra`: for `Spec φ : Spec B → Spec A`, the `A`-algebra structure on `Γ(Spec B, ⊤)` is `ΓSpecIso⁻¹ ∘ φ`;
* `frrR3_baseSec_eq`: `baseHom f` restricted to `W` is `f.appLE ⊤ W ∘ ΓSpecIso⁻¹` (A06's base action is the projection action);
* `frrR3_genericFibreι_isAffineHom`, `frrR3_complexFibreToGeneric_isAffineHom`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical

namespace ArithCoh.Deligne.FRR

/-- Restriction of a locally rank-one module to an affine open is quasicoherent. -/
theorem frrR3_restrict_isQuasicoherent {X : Scheme.{0}} (E : X.Modules) (hE : LocallyRankOne E) {U : X.Opens}
    (hU : IsAffineOpen U) : (E.restrict hU.fromSpec).IsQuasicoherent := by
  haveI : ((Scheme.Modules.pullback hU.fromSpec).obj E).IsQuasicoherent :=
    ArithCoh.ClosedImmersion.isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne hU.fromSpec E hE)
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app E).symm inferInstance

/-- `Spec` of `φ : A → B` on global sections: the structure algebra map is `ΓSpecIso⁻¹ ∘ φ`. -/
theorem frrR3_spec_sectionsAlgebra {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) :
    (letI := (Spec.map (CommRingCat.ofHom φ)).sectionsAlgebra ⊤;
      algebraMap A Γ(Spec (CommRingCat.of B), ⊤) a) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv (φ a) := by
  have h := congrArg (fun z => z.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
  rw [h]
  change ((Spec.map (CommRingCat.ofHom φ)).appLE ⊤ ⊤ le_top).hom _ = _
  rw [Scheme.Hom.appLE]
  simp [Scheme.Hom.appTop]
  rfl

variable {X : Scheme.{0}} {R : Type} [CommRing R]

/-- `baseHom f` restricted to `W` is `f.appLE ⊤ W ∘ ΓSpecIso⁻¹`. -/
theorem frrR3_baseSec_eq (f : X ⟶ Spec (CommRingCat.of R)) (W : X.Opens) (r : R) :
    baseSec (baseHom f) W r = (f.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) := by
  simp only [baseSec, baseHom, RingHom.comp_apply]
  rw [Scheme.Hom.appLE]
  rfl

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

instance frrR3_genericFibreι_isAffineHom : IsAffineHom (genericFibreι C) :=
  MorphismProperty.pullback_fst _ _ inferInstance

instance frrR3_complexFibreToGeneric_isAffineHom : IsAffineHom (complexFibreToGeneric C σ) :=
  MorphismProperty.pullback_fst _ _ inferInstance

end ArithCoh.Deligne.FRR
