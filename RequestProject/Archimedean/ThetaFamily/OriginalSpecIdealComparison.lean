import RequestProject.Archimedean.OriginalAffineIdealUnitNormalization
import RequestProject.Archimedean.ClosedImmersionIdealQuasicoherent
import RequestProject.Archimedean.ThetaFamily.OriginalClosedIdealInclusion

/-!
# The original ideal on an actual spectrum

The coefficient ring remains the original ring `R`. The actual global-section
ring `Γ(Spec R, ⊤)` is compared with it through `Scheme.ΓSpecIso R`, including
its naturality square with the original ring map. The module action is the
one supplied by `moduleSpecΓFunctor`; it is not rebuilt from a replacement
ring homomorphism.

The sheaf comparison is the inverse of the actual tilde counit followed by
the tilde of this section comparison. Its normalization is the literal
ideal inclusion, proved through the actual tilde adjunction. No generator,
frame, or scalar normalization is an input.
-/

noncomputable section
set_option autoImplicit false
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- `ΓSpecIso` identifies the actual global-section kernel with the original
ring-map kernel. Both directions use the actual naturality square. -/
def originalSpecKernelSectionsAddEquiv :
    RingHom.ker ((Spec.map φ).appTop).hom ≃+ RingHom.ker φ.hom where
  toFun x := ⟨(Scheme.ΓSpecIso R).hom x, by
    change φ ((Scheme.ΓSpecIso R).hom x) = 0
    have hx : (Spec.map φ).appTop x = 0 := x.property
    have h := congrArg (fun f : Γ(Spec R, ⊤) ⟶ S => f x)
      (Scheme.ΓSpecIso_naturality φ)
    change (Scheme.ΓSpecIso S).hom ((Spec.map φ).appTop x) =
      φ ((Scheme.ΓSpecIso R).hom x) at h
    rw [hx, map_zero] at h
    exact h.symm⟩
  invFun x := ⟨(Scheme.ΓSpecIso R).inv x, by
    change (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv x) = 0
    have hx : φ x = 0 := x.property
    have h := congrArg (fun f : R ⟶ Γ(Spec S, ⊤) => f x)
      (Scheme.ΓSpecIso_inv_naturality φ)
    change (Scheme.ΓSpecIso S).inv (φ x) =
      (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv x) at h
    rw [hx, map_zero] at h
    exact h.symm⟩
  left_inv x := by
    apply Subtype.ext
    exact Iso.hom_inv_id_apply (Scheme.ΓSpecIso R) x
  right_inv x := by
    apply Subtype.ext
    exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso R) x
  map_add' x y := by
    apply Subtype.ext
    exact map_add (Scheme.ΓSpecIso R).hom.hom x.val y.val

/-- Global sections of the original sheaf kernel, with the actual
`moduleSpecΓFunctor` action, are the original `R`-linear kernel. -/
def originalSpecIdealSectionsIso :
    (moduleSpecΓFunctor (R := R)).obj (immersionIdealSheaf (Spec.map φ)) ≅
      ModuleCat.of R (RingHom.ker φ.hom) := by
  let I := immersionIdealSheaf (Spec.map φ)
  let e := (originalIdealSectionsIso (Spec.map φ) ⊤).toLinearEquiv.toAddEquiv.trans
    (originalSpecKernelSectionsAddEquiv φ)
  letI : Module R Γ(I, ⊤) :=
    ((moduleSpecΓFunctor (R := R)).obj I).isModule
  refine LinearEquiv.toModuleIso
    (X₁ := (moduleSpecΓFunctor (R := R)).obj I)
    (X₂ := ModuleCat.of R (RingHom.ker φ.hom))
    { __ := e, map_smul' := ?_ }
  intro r s
  apply Subtype.ext
  change (Scheme.ΓSpecIso R).hom
      (((originalIdealSectionsIso (Spec.map φ) ⊤).hom (r • s)).1) =
    r * (Scheme.ΓSpecIso R).hom
      (((originalIdealSectionsIso (Spec.map φ) ⊤).hom s).1)
  rw [Scheme.Modules.smul_Spec_def]
  rw [show (⊤ : (Spec R).Opens).leTop.op = 𝟙 (op ⊤) from Subsingleton.elim _ _,
    (Spec R).presheaf.map_id (op ⊤)]
  simp only [CommRingCat.id_apply]
  rw [map_smul]
  change (Scheme.ΓSpecIso R).hom
      ((Scheme.ΓSpecIso R).inv r *
        ((originalIdealSectionsIso (Spec.map φ) ⊤).hom s).1) = _
  rw [map_mul, Iso.inv_hom_id_apply]

/-- The value of the comparison retains the explicit `ΓSpecIso` bridge. -/
theorem originalSpecIdealSectionsIso_apply
    (s : (moduleSpecΓFunctor (R := R)).obj (immersionIdealSheaf (Spec.map φ))) :
    ((originalSpecIdealSectionsIso φ).hom s).1 =
      (Scheme.ΓSpecIso R).hom
        (((originalIdealSectionsIso (Spec.map φ) ⊤).hom s).1) := rfl

/-- On the structure sheaf the actual tilde unit is the inverse of
`ΓSpecIso`, with no independently chosen section identification. -/
theorem originalSpecTildeSelfUnit_apply (r : R) :
    ((tilde.adjunction (R := R)).unit.app (ModuleCat.of R R)) r =
      (Scheme.ΓSpecIso R).inv r := rfl

/-- The section comparison preserves the original inclusion after the
actual tilde unit identifies `R` with the structure-sheaf sections. -/
theorem originalSpecIdealSectionsIso_inclusion :
    (originalSpecIdealSectionsIso φ).hom ≫
      ModuleCat.ofHom (RingHom.ker φ.hom).subtype ≫
      (tilde.adjunction (R := R)).unit.app (ModuleCat.of R R) =
    (moduleSpecΓFunctor (R := R)).map (immersionIdealInclusion (Spec.map φ)) := by
  ext s
  change ((tilde.adjunction (R := R)).unit.app (ModuleCat.of R R))
      (((originalSpecIdealSectionsIso φ).hom s).1) =
    (immersionIdealInclusion (Spec.map φ)).app ⊤ s
  rw [originalSpecTildeSelfUnit_apply, originalSpecIdealSectionsIso_apply,
    Iso.hom_inv_id_apply, originalIdealSectionsIso_inclusion_apply]

variable [IsClosedImmersion (Spec.map φ)]

/-- The original ideal sheaf on `Spec R` is the tilde of the original
ring-map kernel. Quasicoherence is derived from the closed immersion. -/
def originalSpecIdealTildeIso :
    immersionIdealSheaf (Spec.map φ) ≅ tilde (ModuleCat.of R (RingHom.ker φ.hom)) := by
  let I := immersionIdealSheaf (Spec.map φ)
  haveI := originalClosedImmersionIdeal_isQuasicoherent (Spec.map φ)
  exact (asIso I.fromTildeΓ).symm ≪≫
    (tilde.functor R).mapIso (originalSpecIdealSectionsIso φ)

/-- The inverse comparison is the mate of the inverse section comparison
under the actual tilde adjunction. -/
theorem originalSpecIdealTildeIso_unit :
    (tilde.adjunction (R := R)).unit.app (ModuleCat.of R (RingHom.ker φ.hom)) ≫
      (moduleSpecΓFunctor (R := R)).map (originalSpecIdealTildeIso φ).inv =
    (originalSpecIdealSectionsIso φ).inv := by
  change (tilde.adjunction (R := R)).unit.app (ModuleCat.of R (RingHom.ker φ.hom)) ≫
      (moduleSpecΓFunctor (R := R)).map
        ((tilde.functor R).map (originalSpecIdealSectionsIso φ).inv ≫
          (immersionIdealSheaf (Spec.map φ)).fromTildeΓ) = _
  exact ((tilde.adjunction (R := R)).homEquiv
    (ModuleCat.of R (RingHom.ker φ.hom)) (immersionIdealSheaf (Spec.map φ))).apply_symm_apply
      (originalSpecIdealSectionsIso φ).inv

/-- The inverse comparison carries the tilde of the original kernel
inclusion to the literal sheaf-kernel inclusion. -/
theorem originalSpecIdealTildeIso_inv_inclusion :
    (originalSpecIdealTildeIso φ).inv ≫ immersionIdealInclusion (Spec.map φ) =
      (tilde.functor R).map (ModuleCat.ofHom (RingHom.ker φ.hom).subtype) ≫
        (tildeSelf (R := R)).hom := by
  apply ((tilde.adjunction (R := R)).homEquiv
    (ModuleCat.of R (RingHom.ker φ.hom))
    (SheafOfModules.unit (Spec R).ringCatSheaf)).injective
  change (tilde.adjunction (R := R)).unit.app (ModuleCat.of R (RingHom.ker φ.hom)) ≫
      (moduleSpecΓFunctor (R := R)).map
        ((originalSpecIdealTildeIso φ).inv ≫ immersionIdealInclusion (Spec.map φ)) =
    (tilde.adjunction (R := R)).unit.app (ModuleCat.of R (RingHom.ker φ.hom)) ≫
      (moduleSpecΓFunctor (R := R)).map
        ((tilde.functor R).map (ModuleCat.ofHom (RingHom.ker φ.hom).subtype) ≫ 𝟙 _)
  simp only [Category.comp_id, Functor.map_comp]
  rw [← Category.assoc, originalSpecIdealTildeIso_unit,
    (tilde.adjunction (R := R)).unit_naturality]
  rw [← originalSpecIdealSectionsIso_inclusion]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The actual sheaf isomorphism is normalized on the original ideal
inclusion. In particular it admits no undetected unit-scalar replacement. -/
theorem originalSpecIdealTildeIso_inclusion :
    (originalSpecIdealTildeIso φ).hom ≫
      (tilde.functor R).map (ModuleCat.ofHom (RingHom.ker φ.hom).subtype) ≫
      (tildeSelf (R := R)).hom = immersionIdealInclusion (Spec.map φ) := by
  rw [← originalSpecIdealTildeIso_inv_inclusion]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

section IdealSheafData

variable {A B : CommRingCat.{0}} (ψ : A ⟶ B) [IsClosedImmersion (Spec.map ψ)]

/-- The same comparison for the original closed-subscheme ideal-data
module, using its previously constructed inclusion-preserving comparison. -/
def originalSpecClosedIdealTildeIso :
    (Spec.map ψ).ker.toModules ≅ tilde (ModuleCat.of A (RingHom.ker ψ.hom)) :=
  (originalClosedImmersion_idealModulesIso (Spec.map ψ)).symm ≪≫
    originalSpecIdealTildeIso ψ

/-- The closed-subscheme ideal-data comparison preserves its literal
`toModulesι`, rather than an unrelated ideal inclusion. -/
theorem originalSpecClosedIdealTildeIso_inclusion :
    (originalSpecClosedIdealTildeIso ψ).hom ≫
      (tilde.functor A).map (ModuleCat.ofHom (RingHom.ker ψ.hom).subtype) ≫
      (tildeSelf (R := A)).hom = (Spec.map ψ).ker.toModulesι := by
  simp only [originalSpecClosedIdealTildeIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc]
  rw [originalSpecIdealTildeIso_inclusion, originalClosedIdealIso_inv_inclusion]

end IdealSheafData
end ArithCoh.Archimedean.ThetaFamily
