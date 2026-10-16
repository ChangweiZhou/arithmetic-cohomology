module

public import Mathlib.RingTheory.Noetherian.Basic

/-! Original finite middle-term lemma only; full old LES facade is outside this check. -/
@[expose] public section
noncomputable section
universe u
namespace ArithCoh.SheafCoh
variable {R : Type u} [CommRing R]

theorem module_finite_of_exact [IsNoetherianRing R] {A B C : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [Module.Finite R A]
    [Module.Finite R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : LinearMap.range f = LinearMap.ker g) : Module.Finite R B := by
  haveI : IsNoetherian R A := isNoetherian_of_isNoetherianRing_of_finite R A
  haveI : IsNoetherian R C := isNoetherian_of_isNoetherianRing_of_finite R C
  haveI : IsNoetherian R B := isNoetherian_of_range_eq_ker f g h
  infer_instance

end ArithCoh.SheafCoh
