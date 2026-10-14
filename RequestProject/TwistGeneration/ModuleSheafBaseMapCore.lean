module

public import RequestProject.TwistGeneration.KernelSequences
public import RequestProject.BaseLinear.SchemeActionCore

/-! Exact original module-sheaf/base-action maps, independent of the broad Cech connecting-map closure. -/
@[expose] public noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh
namespace ArithCoh.TwistGeneration
variable {X : Scheme.{u}} {R : Type u} [CommRing R]
  (φ : R →+* Γ(X, ⊤))

/-- Canonical base multiplication commutes with every actual module-sheaf map. -/
theorem module_baseAct_naturality {M N : X.Modules} (g : M ⟶ N) (r : R) :
    baseAct φ M r ≫ (moduleSheafToAb X).map g =
      (moduleSheafToAb X).map g ≫ baseAct φ N r := by
  apply Sheaf.hom_ext
  ext U s
  change Γ(M, U.unop) at s
  change g.app U.unop (baseSec φ U.unop r • s) =
    baseSec φ U.unop r • g.app U.unop s
  exact g.app_smul _ _

/-- The map on actual cohomology induced by a module-sheaf map is base-linear,
on every open, for the existing canonical action. -/
def cohomologyLinearMapOn {M N : X.Modules} (g : M ⟶ N) (q : ℕ) (U : X.Opens) :
    RH.{u, u} (baseAction φ M) q U →ₗ[R] RH.{u, u} (baseAction φ N) q U where
  toFun := H'map ((moduleSheafToAb X).map g) q U
  map_add' := map_add _
  map_smul' r x := by
    change H'map ((moduleSheafToAb X).map g) q U (H'map (baseAct φ M r) q U x) =
      H'map (baseAct φ N r) q U (H'map ((moduleSheafToAb X).map g) q U x)
    rw [← H'map_comp, ← H'map_comp, module_baseAct_naturality]

/-- The same induced map on the existing canonical `HR` objects. -/
abbrev cohomologyLinearMap {M N : X.Modules} (g : M ⟶ N) (q : ℕ) :
    HR φ M q →ₗ[R] HR φ N q := cohomologyLinearMapOn φ g q ⊤

@[simp] lemma cohomologyLinearMap_apply {M N : X.Modules} (g : M ⟶ N) (q : ℕ)
    (x : HR φ M q) :
    cohomologyLinearMap φ g q x = H'map ((moduleSheafToAb X).map g) q ⊤ x := rfl

end ArithCoh.TwistGeneration
