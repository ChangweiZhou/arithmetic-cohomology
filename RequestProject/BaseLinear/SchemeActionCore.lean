module

public import RequestProject.SheafCohomology.SheafActionCohomologyCore
public import RequestProject.SheafCohomology.AbelianSheafExt
public import RequestProject.Curves.ModuleAbSheaf
public import RequestProject.Geometry.TwoChartGluing

/-! Exact original base-ring action and cohomology carrier, without a Čech or
projective-space import. Source candidate pending prerequisite validation. -/
@[expose] public section
noncomputable section
universe u
namespace ArithCoh.Curves
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh
variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-! ### The structure map -/

/-- **The ring map `R → Γ(X, 𝒪_X)` of a scheme over `Spec R`.** -/
def baseHom (f : X ⟶ Spec (CommRingCat.of R)) : R →+* Γ(X, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

variable (φ : R →+* Γ(X, ⊤))

/-- The image `φ(r)|_W ∈ Γ(W, 𝒪_X)`. -/
def baseSec (W : X.Opens) (r : R) : Γ(X, W) := resO le_top (φ r)

lemma resO_baseSec {W W' : X.Opens} (h : W' ≤ W) (r : R) :
    resO h (baseSec φ W r) = baseSec φ W' r := by
  simp [baseSec]

/-- `r ↦ φ(r)|_W` is a ring map. -/
def baseSecHom (W : X.Opens) : R →+* Γ(X, W) := (resO le_top).comp φ

lemma baseSecHom_apply (W : X.Opens) (r : R) : baseSecHom φ W r = baseSec φ W r := rfl

variable (L : X.Modules)

/-- Multiplication by `φ(r)|_W` on `Γ(W, L)`. -/
def baseSmulSec (r : R) (W : X.Opens) : Γ(L, W) →+ Γ(L, W) :=
  DistribSMul.toAddMonoidHom _ (baseSec φ W r)

/-- **The base-ring action on `L`**: `r` acts by the sheaf endomorphism "multiplication by
`φ(r)`". -/
def baseAct (r : R) : modAb L ⟶ modAb L :=
  ⟨{ app := fun W => AddCommGrpCat.ofHom (baseSmulSec φ L r W.unop)
     naturality := fun W W' i => by
       ext s
       have h := Scheme.Modules.map_smul L i.unop (baseSec φ W.unop r) s
       rw [resO_map, resO_baseSec] at h
       exact h.symm }⟩

lemma baseAct_app (r : R) (W : X.Opens) (s : Γ(L, W)) :
    (baseAct φ L r).val.app (op W) s = baseSec φ W r • s := rfl

/-- **`baseAction φ L`**: the `R`-action on the abelian sheaf underlying `L` by multiplication with
the images of `r` in `Γ(𝒪_X)`. -/
def baseAction : SheafRAction R (modAb L) where
  act := baseAct φ L
  act_one := by
    apply Sheaf.hom_ext; ext W s
    refine (baseAct_app φ L 1 W.unop s).trans ?_
    rw [← baseSecHom_apply, map_one, one_smul]
    rfl
  act_mul r s := by
    apply Sheaf.hom_ext; ext W x
    refine (baseAct_app φ L (r * s) W.unop x).trans ?_
    rw [← baseSecHom_apply, map_mul, mul_smul]
    rfl
  act_add r s := by
    apply Sheaf.hom_ext; ext W x
    refine (baseAct_app φ L (r + s) W.unop x).trans ?_
    rw [← baseSecHom_apply, map_add, add_smul]
    rfl

/-- **`H^j(X, L)` as an `R`-module**: Mathlib's derived-functor cohomology `(modAb L).H' j ⊤`
with `r` acting through the sheaf endomorphism `baseAct φ L r`. -/
abbrev HR (j : ℕ) : Type u := RH.{u, u} (baseAction φ L) j ⊤

end ArithCoh.Curves
