import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! P5: the top exterior power of a finite-dimensional vector space is a line. -/

example (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    Module.finrank K (⋀[K]^(Module.finrank K V) V) = 1 := by
  have := exteriorPower.finrank_eq (R := K) (M := V) (n := Module.finrank K V)
  simpa using this
