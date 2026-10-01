module

public import RequestProject.SheafCohomology.P1SheafCohomologyCorollaries

/-!
# Round 3B regression tests

Every statement below concerns Mathlib's derived-functor sheaf cohomology `Sheaf.H'` of the actual
sheaves on `ℙ¹_R = Proj R[X₀,X₁]`, and is checked by Lean as part of the build.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry ArithCoh.SheafCoh

namespace ArithCoh.P1Geom.SheafTests

universe u

variable (R : Type u) [CommRing R]

/-- Affine vanishing on both standard charts, for `O(3)`. -/
example : Subsingleton ((twistAb R 3).H' 1 (U₀ R)) := P1Twist_H1_U₀_eq_zero R 3
example : Subsingleton ((twistAb R 3).H' 1 (U₁ R)) := P1Twist_H1_U₁_eq_zero R 3

/-- `H⁰(ℙ¹, O) ≃+ R`. -/
example : (twistAb R 0).H' 0 ⊤ ≃+ (Fin 1 → R) := P1Twist_sheafH0_free R 0

/-- `H⁰(ℙ¹, O(1)) ≃+ R²` (spanned by `X₀`, `X₁`). -/
example : (twistAb R 1).H' 0 ⊤ ≃+ (Fin 2 → R) := P1Twist_sheafH0_free R 1

/-- `H⁰(ℙ¹, O(2)) ≃+ R³`. -/
example : (twistAb R 2).H' 0 ⊤ ≃+ (Fin 3 → R) := P1Twist_sheafH0_free R 2

/-- `H¹(ℙ¹, O) = 0`, `H¹(ℙ¹, O(1)) = 0`. -/
example : Subsingleton ((twistAb R 0).H' 1 ⊤) := P1Twist_sheafH1_eq_zero R (by norm_num)
example : Subsingleton ((twistAb R 1).H' 1 ⊤) := P1Twist_sheafH1_eq_zero R (by norm_num)

/-- `O(-1)` is acyclic: `H⁰ = H¹ = 0`. -/
example : Subsingleton ((twistAb R (-1)).H' 0 ⊤) := P1Twist_sheafH0_eq_zero R le_rfl
example : Subsingleton ((twistAb R (-1)).H' 1 ⊤) := P1Twist_sheafH1_eq_zero R le_rfl

/-- `H¹(ℙ¹, O(-2)) ≃+ R`, `H¹(ℙ¹, O(-3)) ≃+ R²`. -/
example : (twistAb R (-2)).H' 1 ⊤ ≃+ (Fin 1 → R) := P1Twist_sheafH1_free R (-2)
example : (twistAb R (-3)).H' 1 ⊤ ≃+ (Fin 2 → R) := P1Twist_sheafH1_free R (-3)

/-- The glued Kähler sheaf: `H⁰(ℙ¹, Ω) = 0` and `H¹(ℙ¹, Ω) ≃+ R`. -/
example : Subsingleton ((kaehlerAb R).H' 0 ⊤) := P1Kaehler_sheafH0_eq_zero R
example : (kaehlerAb R).H' 1 ⊤ ≃+ (Fin 1 → R) := P1Kaehler_sheafH1_equiv R

/-- Over `ℤ`: `H⁰(ℙ¹_ℤ, O(1)) ≃+ ℤ²` and `H¹(ℙ¹_ℤ, O(-2)) ≃+ ℤ`. -/
example : (twistAb ℤ 1).H' 0 ⊤ ≃+ (Fin 2 → ℤ) := P1Twist_sheafH0_free ℤ 1
example : (twistAb ℤ (-2)).H' 1 ⊤ ≃+ (Fin 1 → ℤ) := P1Twist_sheafH1_free ℤ (-2)

end ArithCoh.P1Geom.SheafTests
