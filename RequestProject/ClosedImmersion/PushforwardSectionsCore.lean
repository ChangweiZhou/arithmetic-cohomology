module

public import RequestProject.BaseLinear.SchemeActionCore
public import RequestProject.BaseLinear.SectionModuleCore

/-! Actual module-sheaf pushforward sections and restriction compatibility.
These identities apply to every scheme morphism, hence to closed immersions. -/

@[expose] public section

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
namespace ArithCoh.ClosedImmersion
variable {X Y : Scheme.{u}} (i : X ⟶ Y) (M : X.Modules)

abbrev pushforward : Y.Modules := (Scheme.Modules.pushforward i).obj M

/-- CI1: sections of actual module-sheaf pushforward are source sections on preimages. -/
def sectionsEquiv (U : Y.Opens) : Γ(pushforward i M, U) ≃+ Γ(M, i ⁻¹ᵁ U) :=
  AddEquiv.refl _

@[simp] theorem sectionsEquiv_apply (U : Y.Opens) (s : Γ(pushforward i M, U)) :
    sectionsEquiv i M U s = s := rfl

/-- The section comparison commutes with the actual sheaf restriction maps. -/
theorem sectionsEquiv_restrict {U V : Y.Opens} (h : U ⟶ V)
    (s : Γ(pushforward i M, V)) :
    sectionsEquiv i M U ((pushforward i M).presheaf.map h.op s) =
      M.presheaf.map ((Opens.map i.base).map h).op (sectionsEquiv i M V s) := rfl

/-- The comparison is semilinear for the actual structure-sheaf morphism. -/
theorem sectionsEquiv_smul (U : Y.Opens) (r : Γ(Y, U))
    (s : Γ(pushforward i M, U)) :
    sectionsEquiv i M U (r • s) = (i.app U r) • sectionsEquiv i M U s := rfl

/-- CI3, additive form: actual global sections agree. -/
def globalSectionsEquiv : Γ(pushforward i M, ⊤) ≃+ Γ(M, ⊤) :=
  sectionsEquiv i M ⊤

/-- Global scalar compatibility uses the actual map on global functions. -/
theorem globalSectionsEquiv_smul (r : Γ(Y, ⊤)) (s : Γ(pushforward i M, ⊤)) :
    globalSectionsEquiv i M (r • s) = i.appTop r • globalSectionsEquiv i M s := rfl

/-- Naturality in the module sheaf. -/
theorem sectionsEquiv_naturality {N : X.Modules} (φ : M ⟶ N)
    (U : Y.Opens) (s : Γ(pushforward i M, U)) :
    sectionsEquiv i N U (((Scheme.Modules.pushforward i).map φ).app U s) =
      φ.app (i ⁻¹ᵁ U) (sectionsEquiv i M U s) := rfl

open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.Geom

variable {R : Type u} [CommRing R]

/-- Compatibility of base constants with a genuine scheme morphism. -/
theorem baseSec_preimage (φ : R →+* Γ(Y, ⊤)) (U : Y.Opens) (r : R) :
    i.app U (baseSec φ U r) =
      baseSec (i.appTop.hom.comp φ) (i ⁻¹ᵁ U) r := by
  have h := congrArg (fun f : Γ(Y, ⊤) ⟶ Γ(X, i ⁻¹ᵁ U) => f (φ r))
    (i.naturality (homOfLE (show U ≤ ⊤ from le_top)).op)
  exact h

/-- CI1 with the canonical base action, on every open and its actual inverse image. -/
def sectionsLinearEquiv (φ : R →+* Γ(Y, ⊤)) (U : Y.Opens) :
    RSec (baseAction φ (pushforward i M)) U ≃ₗ[R]
      RSec (baseAction (i.appTop.hom.comp φ) M) (i ⁻¹ᵁ U) where
  toFun := fun s => s
  invFun := fun s => s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r s := by
    simpa only [sectionsEquiv_apply, baseSec_preimage] using
      sectionsEquiv_smul i M U (baseSec φ U r) s

/-- CI3 with its canonical base-ring linear structure. -/
def globalSectionsLinearEquiv (φ : R →+* Γ(Y, ⊤)) :
    RSec (baseAction φ (pushforward i M)) ⊤ ≃ₗ[R]
      RSec (baseAction (i.appTop.hom.comp φ) M) ⊤ := sectionsLinearEquiv i M φ ⊤

/-- The composite structure morphism induces exactly the transported base map. -/
theorem baseHom_comp (p : Y ⟶ Spec (CommRingCat.of R)) :
    baseHom (i ≫ p) = i.appTop.hom.comp (baseHom p) := by
  ext r
  simp only [baseHom, Scheme.Hom.comp_appTop, RingHom.comp_apply]
  rfl


/-- The actual module-sheaf pushforward has the expected underlying abelian sheaf. -/
theorem modAb_pushforward :
    modAb (pushforward i M) =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i.base).obj (modAb M) := rfl

/-- Canonical base multiplication commutes with the genuine abelian-sheaf direct image.
This is the scalar-action square needed for the higher-cohomology comparison. -/
theorem baseAct_pushforward (φ : R →+* Γ(Y, ⊤)) (r : R) :
    baseAct φ (pushforward i M) r =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i.base).map
        (baseAct (i.appTop.hom.comp φ) M r) := by
  apply Sheaf.hom_ext
  ext U s
  simpa only [sectionsEquiv_apply, baseSec_preimage] using
    sectionsEquiv_smul i M U.unop (baseSec φ U.unop r) s

end ArithCoh.ClosedImmersion
