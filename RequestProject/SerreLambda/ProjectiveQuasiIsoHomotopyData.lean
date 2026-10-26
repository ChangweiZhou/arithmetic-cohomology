module

public import RequestProject.Curves.PerfectModel

@[expose] public section

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/- Exact original projective homotopy inverse, retained separately from reversed-dual determinant comparisons. -/
noncomputable section
namespace ArithCoh.SerreLambda

variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 S0 S1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}

variable [Module.Projective R P1] [Module.Projective R Q0] [Module.Projective R Q1]

/-- A projective two-term quasi-isomorphism has an actual two-sided inverse
up to homotopy. The second inverse equation is deduced from uniqueness of
lifts through the original quasi-isomorphism. -/
def projectiveQuasiIsoHomotopyEquiv (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) :
    TwoTermHomotopyEquiv dP dQ := by
  let u := (exists_lift_of_quasiIso (TwoTermHom.id dQ) f hf).choose
  let H := (exists_lift_of_quasiIso (TwoTermHom.id dQ) f hf).choose_spec.some
  have HH : TwoTermHomotopy (f.comp (u.comp f)) (f.comp (TwoTermHom.id dP)) :=
    H.compRight (e := f)
  exact ⟨f, u, (homotopy_of_comp_homotopy hf (u.comp f) (TwoTermHom.id dP) HH).some, H⟩

end ArithCoh.SerreLambda
