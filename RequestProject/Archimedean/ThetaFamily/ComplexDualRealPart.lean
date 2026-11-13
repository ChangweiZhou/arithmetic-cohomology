module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The real-part map identifies the underlying real space of the complex dual
with the real dual, in finite dimension. This uses algebraic duals throughout. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.ThetaFamily

variable (M : Type*) [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]

/-- The literal real part of a complex-linear functional. -/
def complexDualRealPart : (M →ₗ[ℂ] ℂ) →ₗ[ℝ] (M →ₗ[ℝ] ℝ) where
  toFun f := Complex.reLm.comp (f.restrictScalars ℝ)
  map_add' f g := by ext x; rfl
  map_smul' a f := by ext x; simp [LinearMap.comp_apply]

@[simp] theorem complexDualRealPart_apply (f : M →ₗ[ℂ] ℂ) (x : M) :
    complexDualRealPart M f x = (f x).re := rfl

theorem complexDualRealPart_injective : Function.Injective (complexDualRealPart M) := by
  intro f g h
  ext x
  apply Complex.ext
  · exact congrArg (fun l : M →ₗ[ℝ] ℝ => l x) h
  · have hi := congrArg (fun l : M →ₗ[ℝ] ℝ => l (Complex.I • x)) h
    change (f (Complex.I • x)).re = (g (Complex.I • x)).re at hi
    simpa only [map_smul, smul_eq_mul, Complex.I_mul_re, neg_inj] using hi

theorem complexDualRealPart_surjective [FiniteDimensional ℂ M] :
    Function.Surjective (complexDualRealPart M) := by
  letI : FiniteDimensional ℝ M := Module.Finite.trans ℂ M
  have hd : Module.finrank ℝ (M →ₗ[ℂ] ℂ) = Module.finrank ℝ (M →ₗ[ℝ] ℝ) := by
    rw [finrank_real_of_complex, Subspace.dual_finrank_eq,
      Subspace.dual_finrank_eq]
    rw [← Module.finrank_mul_finrank ℝ ℂ M, Complex.finrank_real_complex]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
    (complexDualRealPart_injective M)

/-- Canonical real-linear equivalence, without a choice of basis. -/
def complexDualRealPartEquiv [FiniteDimensional ℂ M] :
    (M →ₗ[ℂ] ℂ) ≃ₗ[ℝ] (M →ₗ[ℝ] ℝ) :=
  LinearEquiv.ofBijective (complexDualRealPart M)
    ⟨complexDualRealPart_injective M, complexDualRealPart_surjective M⟩

end ArithCoh.Archimedean.ThetaFamily
