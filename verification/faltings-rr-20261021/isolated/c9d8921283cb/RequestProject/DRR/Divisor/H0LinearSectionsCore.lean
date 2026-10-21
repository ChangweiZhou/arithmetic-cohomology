module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.BaseLinear.SchemeActionCore
public import RequestProject.SheafCohomology.H0SectionsCore
public import Mathlib.Algebra.Algebra.RestrictScalars


/-! Exact original H0-to-sections and module-sheaf section equivalences.
Source candidate pending prerequisite validation. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.SheafCoh
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.DRR.Divisor

/-- An isomorphism of module sheaves is a linear equivalence on sections. -/
def appLinearEquiv {X : Scheme.{0}} {M N : X.Modules} (φ : M ≅ N) (W : X.Opens) :
    Γ(M, W) ≃ₗ[Γ(X, W)] Γ(N, W) where
  toFun := φ.hom.app W
  invFun := φ.inv.app W
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul φ.hom
  left_inv x := by
    change (φ.hom.app W ≫ φ.inv.app W) x = x
    rw [← Scheme.Modules.Hom.comp_app, φ.hom_inv_id]
    rfl
  right_inv x := by
    change (φ.inv.app W ≫ φ.hom.app W) x = x
    rw [← Scheme.Modules.Hom.comp_app, φ.inv_hom_id]
    rfl

section H0

variable {R : Type} [CommRing R] {Y : Scheme.{0}} (φ : R →+* Γ(Y, ⊤))

/-- Degree-zero cohomology is global sections, with the target written as `Γ(F, ⊤)`. -/
def H0Sec (F : Y.Modules) : HR φ F 0 ≃+ Γ(F, ⊤) := H0AddEquiv (modAb F) ⊤

/-- `H⁰ ≃ sections` intertwines the `R`-action with multiplication by `φ(r)`. -/
lemma H0Sec_smul (F : Y.Modules) (r : R) (x : HR φ F 0) :
    H0Sec φ F (r • x) = baseSec φ ⊤ r • H0Sec φ F x := by
  have h := H0AddEquiv_comp_mk₀ (⊤ : Y.Opens) (x : (modAb F).H' 0 ⊤) (baseAct φ F r)
  rw [baseAct_app] at h
  exact h

variable [Algebra R Γ(Y, ⊤)]

/-- **`H⁰(Y, F) ≅ Γ(Y, F)` as `R`-modules**, `R` acting on sections through `φ`. -/
def H0LinearEquiv (hφ : ∀ r, algebraMap R Γ(Y, ⊤) r = φ r) (F : Y.Modules) :
    HR φ F 0 ≃ₗ[R] RestrictScalars R Γ(Y, ⊤) Γ(F, ⊤) where
  toFun x := (RestrictScalars.addEquiv R Γ(Y, ⊤) Γ(F, ⊤)).symm (H0Sec φ F x)
  invFun y := (H0Sec φ F).symm (RestrictScalars.addEquiv R Γ(Y, ⊤) Γ(F, ⊤) y)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    rw [RingHom.id_apply, H0Sec_smul, ← RestrictScalars.addEquiv_symm_map_algebraMap_smul,
      hφ, baseSec, resO_refl]
  left_inv x := by simp
  right_inv y := by simp

end H0

/-- `RestrictScalars R S M ≃ M` as `S`-modules. -/
def rsLinearEquiv (R S M : Type*) [CommSemiring R] [Semiring S] [Algebra R S] [AddCommMonoid M]
    [Module S M] : RestrictScalars R S M ≃ₗ[S] M :=
  { RestrictScalars.addEquiv R S M with map_smul' := fun _ _ => rfl }

end ArithCoh.DRR.Divisor
