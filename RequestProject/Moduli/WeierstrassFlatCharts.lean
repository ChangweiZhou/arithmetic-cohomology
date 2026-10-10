module

public import RequestProject.Moduli.WeierstrassTestFamily
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Affine chart rings of the universal Weierstrass curve are flat

This file proves the algebraic heart of the flatness of the universal
Weierstrass family: its two affine charts are flat over `RUniv`.

## Mathematical content

The universal Weierstrass curve `C = Proj(RUniv[X,Y,Z] ⧸ (W))` is covered by
two affine charts (the point `[1:0:0]` is not on the curve, so `D₊(X)` is
unnecessary):
- `D₊(Z)`: `RUniv[x,y] ⧸ (W̃)`, `W̃ = y² + a₁xy + a₃y − x³ − a₂x² − a₄x − a₆`,
  **monic** in `y` over `RUniv[x]`;
- `D₊(Y)`: `RUniv[x,z] ⧸ (W_Y)`, `W_Y = z + a₁xz + a₃z² − x³ − a₂x²z − a₄xz² − a₆z³`,
  monic (up to the unit `-1`) in `x` over `RUniv[z]`.

A quotient by a monic polynomial is free (hence flat) over the base, via
`AdjoinRoot.powerBasisAux'`. Concretely:
- `W̃` (chart Z) is monic in the outer variable over `Polynomial RUniv`;
- `-W_Y` (chart Y) is monic in the outer variable over `Polynomial RUniv`
  (negating doesn't change the ideal).

Both `AdjoinRoot` rings are therefore free over `Polynomial RUniv`, hence flat
over `RUniv` by transitivity (`Module.Flat.trans`).

## Scope (honest)

What is PROVED here: the two explicit chart rings (as `AdjoinRoot`s) are flat
`RUniv`-algebras. What is NOT proved here (named hypothesis in
`WeierstrassScheme.lean`): the identification of these rings with the
degree-zero parts `(S_Z)₀`, `(S_Y)₀` of the homogeneous localizations, and the
Zariski-locality assembly to `Flat π`. The algebraic input — the part that
carries the mathematical content — is complete.

## References
- `RequestProject/Moduli/WeierstrassGradedRing.lean` (the graded ring)
-/

@[expose] public section

noncomputable section

open Polynomial

universe u

namespace ArithCoh.Moduli

/-! ## Chart Z: the affine Weierstrass equation -/

/-- The dehomogenized Weierstrass polynomial (chart `D₊(Z)`), as a polynomial
    in `y` over `RUniv[x]`:
    `W̃ = y² + (a₁x + a₃)y − (x³ + a₂x² + a₄x + a₆)`.
    The outer `X` is `y`; the inner `X` is `x`. -/
def WtildeZ : Polynomial (Polynomial RUniv) :=
  X ^ 2 + C (C a₁ * X + C a₃) * X
    + C (-X ^ 3 - C a₂ * X ^ 2 - C a₄ * X - C a₆)

/-- `W̃` is monic in `y`: it's `y² + (terms of y-degree ≤ 1)`. -/
theorem WtildeZ_monic : WtildeZ.Monic := by
  rw [WtildeZ, add_assoc]
  apply Polynomial.monic_X_pow_add
  -- `degree (C _ * X + C _) < 2`
  have h1 : degree (C (C a₁ * X + C a₃) * X : Polynomial (Polynomial RUniv)) ≤ 1 :=
    Polynomial.degree_C_mul_X_le _
  have h2 : degree (C (-X ^ 3 - C a₂ * X ^ 2 - C a₄ * X - C a₆) :
      Polynomial (Polynomial RUniv)) ≤ 0 :=
    Polynomial.degree_C_le
  have h3 := Polynomial.degree_add_le
    (C (C a₁ * X + C a₃) * X : Polynomial (Polynomial RUniv))
    (C (-X ^ 3 - C a₂ * X ^ 2 - C a₄ * X - C a₆))
  -- combine: `degree ≤ max 1 0 = 1 < 2`
  calc degree (C (C a₁ * X + C a₃) * X + C (-X ^ 3 - C a₂ * X ^ 2 - C a₄ * X - C a₆) :
        Polynomial (Polynomial RUniv))
      ≤ max (degree (C (C a₁ * X + C a₃) * X : Polynomial (Polynomial RUniv)))
          (degree (C (-X ^ 3 - C a₂ * X ^ 2 - C a₄ * X - C a₆) :
            Polynomial (Polynomial RUniv))) := h3
    _ ≤ max 1 0 := max_le_max h1 h2
    _ < 2 := by decide

/-! ## Chart Y: neighborhood of the point at infinity -/

/-- The dehomogenized Weierstrass polynomial (chart `D₊(Y)`), **negated** to be
    monic in `x` over `RUniv[z]`:
    `−W_Y = x³ + a₂z·x² − (a₁z − a₄z²)·x − (z + a₃z² − a₆z³)`.
    Negating doesn't change the ideal. The outer `X` is `x`; the inner `X`
    is `z`. -/
def WtildeY : Polynomial (Polynomial RUniv) :=
  X ^ 3 + C (C a₂ * X) * X ^ 2 + C (-(C a₁ * X - C a₄ * X ^ 2)) * X
    + C (-(X + C a₃ * X ^ 2 - C a₆ * X ^ 3))

/-- `−W_Y` is monic in `x`: it's `x³ + (terms of x-degree ≤ 2)`. -/
theorem WtildeY_monic : WtildeY.Monic := by
  rw [WtildeY]
  simp only [add_assoc]
  apply Polynomial.monic_X_pow_add
  -- `degree (...) < 3` for the right-associated remainder
  have h1 : degree (C (C a₂ * X) * X ^ 2 : Polynomial (Polynomial RUniv)) ≤ 2 :=
    Polynomial.degree_C_mul_X_pow_le 2 _
  have h2 : degree (C (-(C a₁ * X - C a₄ * X ^ 2)) * X :
      Polynomial (Polynomial RUniv)) ≤ 1 :=
    Polynomial.degree_C_mul_X_le _
  have h3 : degree (C (-(X + C a₃ * X ^ 2 - C a₆ * X ^ 3)) :
      Polynomial (Polynomial RUniv)) ≤ 0 :=
    Polynomial.degree_C_le
  have h23 := Polynomial.degree_add_le
    (C (-(C a₁ * X - C a₄ * X ^ 2)) * X : Polynomial (Polynomial RUniv))
    (C (-(X + C a₃ * X ^ 2 - C a₆ * X ^ 3)))
  calc degree (C (C a₂ * X) * X ^ 2
        + (C (-(C a₁ * X - C a₄ * X ^ 2)) * X
          + C (-(X + C a₃ * X ^ 2 - C a₆ * X ^ 3))) :
        Polynomial (Polynomial RUniv))
      ≤ max (degree (C (C a₂ * X) * X ^ 2 : Polynomial (Polynomial RUniv)))
          (degree (C (-(C a₁ * X - C a₄ * X ^ 2)) * X +
            C (-(X + C a₃ * X ^ 2 - C a₆ * X ^ 3)) :
            Polynomial (Polynomial RUniv))) :=
        Polynomial.degree_add_le _ _
    _ ≤ max 2 (max 1 0) := by
        apply max_le_max h1
        calc degree _ ≤ max (degree _) (degree _) := h23
          _ ≤ max 1 0 := max_le_max h2 h3
    _ < 3 := by decide

/-! ## Freeness and flatness -/

/-- The chart-Z ring is free over `RUniv[x]`. -/
instance chartZ_free : Module.Free (Polynomial RUniv) (AdjoinRoot WtildeZ) :=
  Module.Free.of_basis (AdjoinRoot.powerBasisAux' WtildeZ_monic)

/-- The chart-Y ring is free over `RUniv[z]`. -/
instance chartY_free : Module.Free (Polynomial RUniv) (AdjoinRoot WtildeY) :=
  Module.Free.of_basis (AdjoinRoot.powerBasisAux' WtildeY_monic)

/-- The chart-Z ring is flat over `RUniv`. -/
theorem chartZ_flat : Module.Flat RUniv (AdjoinRoot WtildeZ) :=
  Module.Flat.trans RUniv (Polynomial RUniv) (AdjoinRoot WtildeZ)

/-- The chart-Y ring is flat over `RUniv`. -/
theorem chartY_flat : Module.Flat RUniv (AdjoinRoot WtildeY) :=
  Module.Flat.trans RUniv (Polynomial RUniv) (AdjoinRoot WtildeY)

end ArithCoh.Moduli
