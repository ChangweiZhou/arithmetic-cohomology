module
public import RequestProject.PNCohomology.CechSystemCore
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
/-! Categorical packaging of the already-proved finite Cech differential.
No second Cech resolution or new differential is introduced. -/
@[expose] public section
noncomputable section
open CategoryTheory ArithCoh.CechSys
namespace ArithCoh.PNSerre
universe u v w
variable {ι : Type u} [LinearOrder ι] {R : Type w} [CommRing R]
variable (S : System.{u,v,w} ι R)
/-- The already-defined concentration condition as an actual submodule. -/
def concentratedCochains (n : ℕ) : Submodule R S.Cochain where
  carrier := {c | S.Conc n c}
  zero_mem' := by intro I hI; rfl
  add_mem' := fun ha hb => ha.add hb
  smul_mem' := by
    intro r c hc I hI
    change r • c I = 0
    rw [hc I hI, smul_zero]
/-- Restrict the existing differential, using its existing concentration theorem. -/
def concentratedDifferential (n : ℕ) :
    concentratedCochains S n →ₗ[R] concentratedCochains S (n+1) where
  toFun c := ⟨S.d c.val, c.property.d⟩
  map_add' a b := Subtype.ext (S.d.map_add a.val b.val)
  map_smul' r a := Subtype.ext (S.d.map_smul r a.val)
/-- Degree q consists of the sections on (q+1)-fold intersections. -/
def systemCechComplex : CochainComplex (ModuleCat.{max u v} R) ℕ :=
  CochainComplex.of
    (fun q => ModuleCat.of R (concentratedCochains S (q+1)))
    (fun q => ModuleCat.ofHom (concentratedDifferential S (q+1)))
    (fun q => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact Subtype.ext (S.d_d c.val))
/-- The actual cochain terms vanish beyond the size of the finite cover. -/
theorem concentratedCochains_subsingleton [Fintype ι] (n : ℕ)
    (hn : Fintype.card ι < n) : Subsingleton (concentratedCochains S n) := by
  constructor
  intro a b
  apply Subtype.ext
  funext I
  have hI : I.card ≠ n := by
    have := Finset.card_le_univ I
    omega
  rw [a.property I hI, b.property I hI]
/-- Finite-cover boundedness is an actual categorical zero-object statement. -/
theorem systemCechComplex_isZero [Fintype ι] (q : ℕ) (hq : Fintype.card ι ≤ q) :
    CategoryTheory.Limits.IsZero ((systemCechComplex S).X q) := by
  haveI := concentratedCochains_subsingleton S (q+1) (by omega)
  change CategoryTheory.Limits.IsZero (ModuleCat.of R (concentratedCochains S (q+1)))
  exact ModuleCat.isZero_of_subsingleton _
end ArithCoh.PNSerre
