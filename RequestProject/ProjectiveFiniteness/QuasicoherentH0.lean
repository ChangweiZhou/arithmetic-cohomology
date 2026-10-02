module
public import RequestProject.ProjectiveFiniteness.QuasicoherentCech
public import RequestProject.Curves.FiniteCech

/-! The degree-zero companion to the general standard-cover Čech comparison.
This is the existing sheaf gluing comparison, and needs no quasicoherence. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.Projective ArithCoh.Curves ArithCoh.SheafCoh
namespace ArithCoh.ProjectiveFiniteness
variable {R : Type} [CommRing R] {N : ℕ}

/-- The actual degree-zero derived cohomology is the degree-zero cohomology of
its standard coordinate cover, by the already formalized sheaf gluing theorem. -/
def projective_cechH0_equiv (F : (space R N).Modules) :
    (modAb F).H' 0 ⊤ ≃+ CechH0 (X := (space R N).toTopCat) (modAb F) (standardOpen R N) :=
  cechH0_equiv_sheafH0 (F := modAb F) (fun _ => le_top)
    (by rw [standardOpen_covers])

end ArithCoh.ProjectiveFiniteness
