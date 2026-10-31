module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.FieldTheory.Tower
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-!
# Faltings 1984 Theorem 9, printed p.423: d' = μ d

Let E' be a closed point above a closed point E in a finite morphism
of curves over the base field K. The residue-field tower is

       K → κ(E) → κ(E').

The degrees d, d' of their corresponding horizontal divisors are the
K-vector-space dimensions of κ(E), κ(E'), while μ is the residue field
degree [κ(E'):κ(E)].

The identity d' = μ*d is therefore not a degree axiom: it is the
finite-dimensional tower law. The generic finite morphism's concrete
residue-field embeddings and the source intersection projection remain
to be attached. This source is mathematically distinct from the
zeta-function pole estimate and requires no RR or theta data.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- Closed-point degree multiplication along actual residue-field
extensions. Identify κ(E), κ(E') with the two tower fields when
instantiating the original finite morphism of curves. -/
theorem closed_point_residue_degree_tower
    (K E Ep : Type*)
    [Field K] [Field E] [Field Ep]
    [Algebra K E] [Algebra E Ep] [Algebra K Ep]
    [IsScalarTower K E Ep]
    [FiniteDimensional K E] [FiniteDimensional E Ep] :
    Module.finrank K Ep =
      Module.finrank E Ep * Module.finrank K E := by
  simpa only [Nat.mul_comm] using
    (Module.finrank_mul_finrank K E Ep).symm

end ArithCoh.Faltings.Calculus
