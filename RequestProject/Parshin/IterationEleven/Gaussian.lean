import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationEleven

/-- Algebraic core of the CM lattice argument: finite integral generation
and an injective, Gaussian-equivariant period embedding imply Gaussian
freeness. This does not assume freeness or an abelian-variety splitting.
The actual Prym lattice and its scalar-i action must still be constructed. -/
theorem gaussian_period_module_free {M : Type*} [AddCommGroup M]
    [Module GaussianInt M]
    [Module.Finite ℤ M] {n : ℕ}
    (f : M →+ (Fin n → ℂ)) (hf : Function.Injective f)
    (hequiv : ∀ (r : GaussianInt) (m : M) (j : Fin n),
      f (r • m) j = (r:ℂ)*f m j) : Module.Free GaussianInt M := by
  haveI : Module.Finite GaussianInt M :=
    Module.Finite.of_restrictScalars_finite ℤ GaussianInt M
  haveI : Module.IsTorsionFree GaussianInt M :=
    Module.IsTorsionFree.of_smul_eq_zero fun r m hm => by
      by_cases hr : r=0
      · exact Or.inl hr
      · right
        apply hf
        ext j
        have hz : (r:ℂ)*f m j=0 := by
          rw [← hequiv, hm, map_zero]
          rfl
        have hrC : (r:ℂ)≠0 := by
          intro hz
          apply hr
          apply GaussianInt.toComplex_injective
          simpa using hz
        have hj := (mul_eq_zero.mp hz).resolve_left hrC
        simpa using hj
  infer_instance

end ArithCoh.Parshin.IterationEleven
