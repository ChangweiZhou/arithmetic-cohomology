import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! P7: `exteriorPower.map` of a linear equivalence is an equivalence. -/

noncomputable def exteriorPowerEquiv {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N) : ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N :=
  LinearEquiv.ofLinear (exteriorPower.map n e.toLinearMap) (exteriorPower.map n e.symm.toLinearMap)
    (by
      rw [← exteriorPower.map_comp]
      convert exteriorPower.map_id (R := R) (M := N) n using 2
      ext x; simp)
    (by
      rw [← exteriorPower.map_comp]
      convert exteriorPower.map_id (R := R) (M := M) n using 2
      ext x; simp)
