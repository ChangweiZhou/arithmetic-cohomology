module

public import RequestProject.SerreLambda.LinearEquivSandwich

/-! Composition laws for a sandwich of actual linear equivalences. All maps,
especially the middle geometric map, remain abstract in these proofs. -/

@[expose] public section
namespace ArithCoh.SerreLambda
variable {R A A' P Q B B' : Type*} [CommSemiring R]
  [AddCommMonoid A] [Module R A] [AddCommMonoid A'] [Module R A']
  [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
  [AddCommMonoid B] [Module R B] [AddCommMonoid B'] [Module R B']

theorem linearEquivSandwich_source
    (r : A ≃ₗ[R] A') (a' : A' ≃ₗ[R] P) (a : A ≃ₗ[R] P)
    (e : P ≃ₗ[R] Q) (b : Q ≃ₗ[R] B) (h : r.trans a' = a) :
    r.trans ((a'.trans e).trans b) = (a.trans e).trans b := by
  apply LinearEquiv.ext
  intro x
  exact congrArg (fun y => b (e y)) (congrArg (fun z => z x) h)

theorem linearEquivSandwich_target
    (a : A ≃ₗ[R] P) (e : P ≃ₗ[R] Q) (b : Q ≃ₗ[R] B)
    (r : B ≃ₗ[R] B') (b' : Q ≃ₗ[R] B') (h : b.trans r = b') :
    ((a.trans e).trans b).trans r = (a.trans e).trans b' :=
  (LinearEquiv.trans_assoc (a.trans e) b r).trans
    (congrArg (fun z => (a.trans e).trans z) h)

end ArithCoh.SerreLambda
