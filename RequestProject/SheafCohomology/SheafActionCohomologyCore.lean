module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Sheaf
public import RequestProject.SheafCohomology.AbelianSheafExt

/-! Exact original cohomology maps and scalar-action carriers, extracted from
broad coefficient and projective-finiteness facades. -/

@[expose] public section
noncomputable section
universe w v u' u
namespace ArithCoh.SheafCoh
open CategoryTheory Opposite TopologicalSpace GrothendieckTopology Abelian Limits

section General

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- The map on sheaf cohomology induced by a morphism of sheaves. -/
def H'map {F G : Sheaf J AddCommGrpCat.{v}} (ψ : F ⟶ G) (q : ℕ) (W : C) :
    F.H' q W →+ G.H' q W where
  toFun x := x.comp (Ext.mk₀ ψ) (add_zero q)
  map_zero' := Ext.zero_comp _ _ _ _ _
  map_add' _ _ := Ext.add_comp _ _ _ _

lemma H'map_apply {F G : Sheaf J AddCommGrpCat.{v}} (ψ : F ⟶ G) (q : ℕ) (W : C) (x : F.H' q W) :
    H'map ψ q W x = x.comp (Ext.mk₀ ψ) (add_zero q) := rfl

lemma H'map_comp {F G K : Sheaf J AddCommGrpCat.{v}} (ψ : F ⟶ G) (φ : G ⟶ K) (q : ℕ) (W : C)
    (x : F.H' q W) : H'map (ψ ≫ φ) q W x = H'map φ q W (H'map ψ q W x) := by
  simp only [H'map_apply]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

lemma H'map_id (F : Sheaf J AddCommGrpCat.{v}) (q : ℕ) (W : C) (x : F.H' q W) :
    H'map (𝟙 F) q W x = x :=
  Ext.comp_mk₀_id x

lemma H'map_add {F G : Sheaf J AddCommGrpCat.{v}} (ψ φ : F ⟶ G) (q : ℕ) (W : C) (x : F.H' q W) :
    H'map (ψ + φ) q W x = H'map ψ q W x + H'map φ q W x := by
  simp only [H'map_apply, Ext.mk₀_add, Ext.comp_add]

lemma H'map_zero (F G : Sheaf J AddCommGrpCat.{v}) (q : ℕ) (W : C) (x : F.H' q W) :
    H'map (0 : F ⟶ G) q W x = 0 := by
  simp only [H'map_apply, Ext.mk₀_zero, Ext.comp_zero]

end General

variable {X : TopCat.{u}}

/-- An action of a commutative ring `R` on an abelian sheaf `A` by sheaf endomorphisms. -/
structure SheafRAction (R : Type v) [CommRing R]
    (A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) where
  /-- The endomorphism by which `r` acts. -/
  act : R → (A ⟶ A)
  act_one : act 1 = 𝟙 A
  act_mul : ∀ r s, act (r * s) = act s ≫ act r
  act_add : ∀ r s, act (r + s) = act r + act s

namespace SheafRAction
variable {R : Type v} [CommRing R]
  {A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (ρ : SheafRAction R A)

lemma act_zero : ρ.act 0 = 0 := by
  have h := ρ.act_add 0 0
  rw [add_zero] at h
  have : ρ.act 0 + ρ.act 0 - ρ.act 0 = ρ.act 0 - ρ.act 0 := by rw [← h]
  simpa using this

end SheafRAction

section CohomologyAction
variable {R : Type v} [CommRing R]
  {A : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (ρ : SheafRAction R A)
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

variable {ρ} in
/-- **`R`-module structure on `H^q(W, A)` from a `SheafRAction`**: `r` acts through
`H'map (ρ.act r)`. -/
def SheafRAction.h'Module (ρ : SheafRAction R A) (q : ℕ) (W : Opens X) :
    Module R (A.H' q W : AddCommGrpCat.{u}) where
  smul r x := H'map (ρ.act r) q W x
  one_smul x := by
    change H'map (ρ.act 1) q W x = x
    rw [ρ.act_one]
    exact H'map_id _ _ _ x
  mul_smul r s x := by
    change H'map (ρ.act (r * s)) q W x = H'map (ρ.act r) q W (H'map (ρ.act s) q W x)
    rw [ρ.act_mul]
    exact H'map_comp _ _ _ _ _
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  add_smul r s x := by
    change H'map (ρ.act (r + s)) q W x = H'map (ρ.act r) q W x + H'map (ρ.act s) q W x
    rw [ρ.act_add]
    exact H'map_add _ _ _ _ _
  zero_smul x := by
    change H'map (ρ.act 0) q W x = 0
    rw [ρ.act_zero]
    exact H'map_zero _ _ _ _ _

end CohomologyAction

section Carrier
variable {R : Type v} [CommRing R]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (ρ : SheafRAction R F)
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- `H^q(U, F)` (Mathlib's derived-functor cohomology) with the `R`-module structure given by the
action of `ρ` by sheaf endomorphisms. -/
def RH (_ρ : SheafRAction R F) (q : ℕ) (U : Opens X) : Type u := F.H' q U

instance (q : ℕ) (U : Opens X) : AddCommGroup (RH ρ q U) :=
  inferInstanceAs (AddCommGroup (F.H' q U))

instance (q : ℕ) (U : Opens X) : Module R (RH ρ q U) := ρ.h'Module q U

lemma RH.smul_def {q : ℕ} {U : Opens X} (r : R) (x : RH ρ q U) :
    r • x = H'map (ρ.act r) q U x := rfl

end Carrier

section LinearMaps
variable {R : Type u} [CommRing R]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

section Maps

variable {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  (ρF : SheafRAction R F) (ρG : SheafRAction R G)

/-- A morphism of sheaves commuting with the `R`-actions induces an `R`-linear map on sheaf
cohomology. -/
def H'mapR (ψ : F ⟶ G) (hψ : ∀ r, ρF.act r ≫ ψ = ψ ≫ ρG.act r) (q : ℕ) (U : Opens X) :
    RH ρF q U →ₗ[R] RH ρG q U where
  toFun := H'map ψ q U
  map_add' := map_add _
  map_smul' r x := by
    change H'map ψ q U (H'map (ρF.act r) q U x) = H'map (ρG.act r) q U (H'map ψ q U x)
    rw [← H'map_comp, ← H'map_comp, hψ]

lemma H'mapR_apply (ψ : F ⟶ G) (hψ : ∀ r, ρF.act r ≫ ψ = ψ ≫ ρG.act r) (q : ℕ) (U : Opens X)
    (x : RH ρF q U) : H'mapR ρF ρG ψ hψ q U x = H'map ψ q U x := rfl

end Maps

end LinearMaps
end ArithCoh.SheafCoh
