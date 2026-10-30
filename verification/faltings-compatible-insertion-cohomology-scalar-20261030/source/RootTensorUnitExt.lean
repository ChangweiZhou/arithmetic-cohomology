import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Analysis.Complex.Basic
open scoped TensorProduct
namespace RootTensorUnitExt
 theorem tensorUnit_ext {V W Z : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z]
    (a : V ≃ₗ[ℂ] ℂ) (b : W ≃ₗ[ℂ] ℂ) (u : V) (v : W)
    (hu : a u = 1) (hv : b v = 1) (F G : V ⊗[ℂ] W →ₗ[ℂ] Z)
    (h : F (u ⊗ₜ[ℂ] v) = G (u ⊗ₜ[ℂ] v)) : F = G := by
  apply TensorProduct.ext'
  intro x y
  have hx : x = a x • u := by
    apply a.injective
    simp only [map_smul,hu,smul_eq_mul,mul_one]
  have hy : y = b y • v := by
    apply b.injective
    simp only [map_smul,hv,smul_eq_mul,mul_one]
  rw [hx,hy,TensorProduct.smul_tmul_smul]
  simp only [map_smul,h]
end RootTensorUnitExt
#print axioms RootTensorUnitExt.tensorUnit_ext
