import RequestProject.Vasiu.ModuleLocalHomScalars
import RequestProject.Vasiu.ModuleLocalHomSheaf
import Mathlib.Topology.Sheaves.Forget

/-! # Actual module sheaves of local O-linear maps

The canonical additive local-map presheaf, its structure-sheaf scalar
action, and its proved sheaf condition give an actual `Scheme.Modules`
object. Its dual specializes the target to the original structure sheaf.
-/

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M N : X.Modules)

/-- Local linear maps with their actual structure-sheaf module structure. -/
def localHomPresheafOfModules : X.PresheafOfModules := by
  letI (U : X.Opensᵒᵖ) :
      Module (X.ringCatSheaf.val.obj U) ((localLinearHomAbPresheaf M N).obj U) :=
    inferInstanceAs (Module Γ(X, U.unop) (LocalLinearHom M N U.unop))
  exact PresheafOfModules.ofPresheaf (R := X.ringCatSheaf.val)
    (localLinearHomAbPresheaf M N)
    (fun _ _ i r f => localLinearHomAbPresheaf_map_smul i r f)

/-- The canonical internal-Hom sheaf, constructed from local O-linear maps
on all subopens. Neither local freeness nor Hom existence is assumed. -/
def localHom : X.Modules where
  val := localHomPresheafOfModules M N
  isSheaf := by
    change TopCat.Presheaf.IsSheaf (localLinearHomAbPresheaf M N)
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp
      (CategoryTheory.forget AddCommGrpCat) (localLinearHomAbPresheaf M N)).2
    simpa only [localLinearHomAbPresheaf_forget] using
      localLinearHomPresheaf_isSheaf M N

/-- The dual is an actual module sheaf on the original scheme. -/
def dual : X.Modules :=
  localHom M (SheafOfModules.unit X.ringCatSheaf)

variable {M N}

/-- Evaluate an actual Hom-sheaf section on a section on its own domain. -/
def localHomEval {U : X.Opens} (f : Γ(localHom M N, U)) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
  LocalLinearHom.eval (show LocalLinearHom M N U from f)

@[simp]
theorem localHomEval_add {U : X.Opens} (f g : Γ(localHom M N, U))
    (s : Γ(M, U)) :
    localHomEval (f + g) s = localHomEval f s + localHomEval g s := rfl

@[simp]
theorem localHomEval_smul {U : X.Opens} (r : Γ(X, U))
    (f : Γ(localHom M N, U)) (s : Γ(M, U)) :
    localHomEval (r • f) s = r • localHomEval f s := by
  change (r • (show LocalLinearHom M N U from f)).app (Over.mk (𝟙 U)) s = _
  rw [LocalLinearHom.smul_app]
  have hid : (homOfLE (Over.mk (𝟙 U)).hom.le : U ⟶ U) = 𝟙 U :=
    Subsingleton.elim _ _
  rw [hid]
  have hr : X.presheaf.map (𝟙 U).op r = r := by
    change X.presheaf.map (𝟙 (op U)) r = r
    exact ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) r
  exact congrArg (fun a : Γ(X, U) => a • localHomEval f s) hr

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.localHom
#print axioms AlgebraicGeometry.Scheme.Modules.dual
