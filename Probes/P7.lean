import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! P7 (revised): `exteriorPower.map` of a linear equivalence is an equivalence. -/

noncomputable def exteriorPowerEquiv {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N) : ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N :=
  LinearEquiv.ofLinear (exteriorPower.map n e.toLinearMap) (exteriorPower.map n e.symm.toLinearMap)
    (by
      rw [← exteriorPower.map_comp]
      have : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := by ext; simp
      rw [this]; exact exteriorPower.map_id)
    (by
      rw [← exteriorPower.map_comp]
      have : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by ext; simp
      rw [this]; exact exteriorPower.map_id)
