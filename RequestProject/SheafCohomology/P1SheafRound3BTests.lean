module

public import RequestProject.SheafCohomology.P1SheafArithmetic
public import RequestProject.Geometry.P1Tests

/-!
# Round 3B regression tests: actual sheaf cohomology of `O(n)` on `ℙ¹_R`

Every statement below is about Mathlib's derived-functor sheaf cohomology `H'` of the actual
twisting sheaf `O(n)` on `Proj R[X₀,X₁]` (not about Čech cohomology).

1. `O(0)`, `O(1)`, `O(-1)`, `O(-2)`, `O(-4)`: the (A3) computations.
2. The generator of `H¹(ℙ¹_R, O(-2))` has coefficient vector `(1)`, and its Čech class is `[x⁻¹]`.
3. Residue test: `⟨1, [x⁻¹]⟩ = +1` on actual sheaf cohomology.
4. The `O(2) × O(-4)` Gram matrix is the identity.
5. Multiplication naturality (`·X₀ : O(0) ⟶ O(1)` on `H⁰`).
6. Codifferent test over `ℤ[i]`.
7. (A6) in degrees `0, 1, 2` for `n = 0, 1, -1, -2, -4`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct ArithCoh ArithCoh.P1Cech ArithCoh.P1Geom
  ArithCoh.SheafCoh

namespace ArithCoh.P1Round3BTests

variable (R : Type) [CommRing R]

/-! ### 1. (A3) on examples -/

/-- `O(0)`: `H⁰ ≃ R`, `H¹ = H² = 0`. -/
example : Nonempty ((twistAb R 0).H' 0 ⊤ ≃ₗ[R] (Fin 1 → R)) ∧
    Subsingleton ((twistAb R 0).H' 1 ⊤) ∧ Subsingleton ((twistAb R 0).H' 2 ⊤) :=
  sheafCohomology_nonneg R le_rfl

/-- `O(1)`: `H⁰ ≃ R²`, `H¹ = H² = 0`. -/
example : Nonempty ((twistAb R 1).H' 0 ⊤ ≃ₗ[R] (Fin 2 → R)) ∧
    Subsingleton ((twistAb R 1).H' 1 ⊤) ∧ Subsingleton ((twistAb R 1).H' 2 ⊤) :=
  sheafCohomology_nonneg R (by norm_num)

/-- `O(-1)`: everything vanishes. -/
example : Subsingleton ((twistAb R (-1)).H' 0 ⊤) ∧ Subsingleton ((twistAb R (-1)).H' 1 ⊤) ∧
    Subsingleton ((twistAb R (-1)).H' 2 ⊤) :=
  sheafCohomology_neg_one R

/-- `O(-2)`: `H⁰ = 0`, `H¹ ≃ R`, `H² = 0`. -/
example : Subsingleton ((twistAb R (-2)).H' 0 ⊤) ∧
    Nonempty ((twistAb R (-2)).H' 1 ⊤ ≃ₗ[R] (Fin 1 → R)) ∧
    Subsingleton ((twistAb R (-2)).H' 2 ⊤) :=
  sheafCohomology_le_neg_two R le_rfl

/-- `O(-4)`: `H⁰ = 0`, `H¹ ≃ R³`, `H² = 0`. -/
example : Subsingleton ((twistAb R (-4)).H' 0 ⊤) ∧
    Nonempty ((twistAb R (-4)).H' 1 ⊤ ≃ₗ[R] (Fin 3 → R)) ∧
    Subsingleton ((twistAb R (-4)).H' 2 ⊤) :=
  sheafCohomology_le_neg_two R (by norm_num)

/-! ### 2. The generator of `H¹(ℙ¹_R, O(-2))` -/

/-- The generator of actual `H¹(ℙ¹_R, O(-2))` has coefficient vector `(1)`. -/
theorem sheafH1_Ominus2_generator_coeff :
    sheafH1_coeff R (-2) (sheafH1Basis R (-2) ⟨0, by decide⟩) = Pi.single ⟨0, by decide⟩ 1 := by
  rw [sheafH1_coeff, sheafH1Basis, Module.Basis.map_apply, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rw [h1Basis, Module.Basis.coe_ofEquivFun]
  exact (h1Equiv R R (-2)).apply_symm_apply _

/-- Its Čech class is `[x⁻¹]`. -/
theorem sheafH1_Ominus2_generator_cech :
    P1Twist_sheafH1_linearEquiv R (-2) (sheafH1Basis R (-2) ⟨0, by decide⟩) =
      Submodule.Quotient.mk (Finsupp.single (-1) 1) := by
  rw [sheafH1Basis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, h1Basis_apply]
  rfl

/-! ### 3. Residue test -/

/-- **`⟨1, [x⁻¹]⟩ = +1`** for `1 ∈ H⁰(ℙ¹_R, O)` and `[x⁻¹] ∈ H¹(ℙ¹_R, O(-2))`, actual sheaf
cohomology. -/
theorem sheaf_residue_one_xinv :
    sheafSerrePairing R 0 (sheafH0Basis R 0 ⟨0, by decide⟩)
      (sheafH1Basis R (-0 - 2) ⟨0, by decide⟩) = 1 := by
  rw [sheafSerrePairing_basis]; rfl

/-! ### 4. `O(2) × O(-4)` Gram matrix -/

/-- **The residue Gram matrix of actual `H⁰(ℙ¹_R, O(2)) × H¹(ℙ¹_R, O(-4))`** in the bases
`1, x, x²` and `[x⁻¹], [x⁻²], [x⁻³]` is the `3 × 3` identity. -/
theorem sheaf_gram_O2_Ominus4 :
    (Matrix.of fun i j : Fin 3 =>
        sheafSerrePairing R 2 (sheafH0Basis R 2 (Fin.cast (by decide) i))
          (sheafH1Basis R (-2 - 2) (Fin.cast (by decide) j))) =
      !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by
  ext i j
  rw [Matrix.of_apply, sheafSerrePairing_basis]
  fin_cases i <;> fin_cases j <;> rfl

/-! ### 5. Multiplication naturality -/

/-- The sheaf morphism `·X₀ : O(0) ⟶ O(1)` acts on actual `H⁰` as the Round-2 map `mulH0`. -/
example (x : (twistAb R 0).H' 0 ⊤) :
    P1Twist_sheafH0_linearEquiv R (0 + (1 : ℕ))
        (H'map ((SheafOfModules.toSheaf (P1Proj R).ringCatSheaf).map
          (geomMul R 0 (Nat.zero_le 1))) 0 ⊤ x) =
      P1Cech.mulH0 R R 0 (Nat.zero_le 1) (P1Twist_sheafH0_linearEquiv R 0 x) :=
  sheafH0_geomMul R 0 (Nat.zero_le 1) x

/-- And on actual `H¹`, for `·X₁ : O(-3) ⟶ O(-2)`. -/
example (x : (twistAb R (-3)).H' 1 ⊤) :
    P1Twist_sheafH1_linearEquiv R (-3 + (1 : ℕ))
        (H'map ((SheafOfModules.toSheaf (P1Proj R).ringCatSheaf).map
          (geomMul R (-3) (le_refl 1))) 1 ⊤ x) =
      P1Cech.mulH1 R R (-3) (le_refl 1) (P1Twist_sheafH1_linearEquiv R (-3) x) :=
  sheafH1_geomMul R (-3) (le_refl 1) x

/-! ### 6. Codifferent test over `ℤ[i]` -/

/-- **(A5) on `ℤ[i]`:** the absolute pairing of `a · 1 ∈ H⁰(ℙ¹_{ℤ[i]}, O)` with
`[x⁻¹] ⊗ re ∈ H¹(ℙ¹_{ℤ[i]}, O(-2)) ⊗ Dinv` is `Re(a)`. -/
theorem sheaf_gaussian_absolute_pairing (a : GaussianInt) :
    sheafAbsoluteSerreDuality GaussianInt 0
        (sheafH1Basis GaussianInt (-0 - 2) ⟨0, by decide⟩ ⊗ₜ Dinv.of P1Tests.reZi)
        (a • sheafH0Basis GaussianInt 0 ⟨0, by decide⟩) = a.re := by
  rw [sheafAbsoluteSerreDuality_tmul, map_smul, LinearMap.smul_apply, sheafSerrePairing_basis]
  simp [P1Tests.reZi]

/-! ### 7. (A6) on several `n` -/

section A6

variable (S : Type) [CommRing S] [Module.Free ℤ S] [Module.Finite ℤ S] [TopologicalSpace S]

example : Nonempty (ContChar (H0ar S 0) ≃+ sheafH_Dinv S 2 (-0 - 2)) ∧
    Nonempty (ContChar (H1ar S 0) ≃+ sheafH_Dinv S 1 (-0 - 2)) ∧
    Nonempty (ContChar (H2ar S 0) ≃+ sheafH_Dinv S 0 (-0 - 2)) :=
  p1_arithmetic_serre_duality S 0

example : Nonempty (ContChar (H0ar S 1) ≃+ sheafH_Dinv S 2 (-1 - 2)) ∧
    Nonempty (ContChar (H1ar S 1) ≃+ sheafH_Dinv S 1 (-1 - 2)) ∧
    Nonempty (ContChar (H2ar S 1) ≃+ sheafH_Dinv S 0 (-1 - 2)) :=
  p1_arithmetic_serre_duality S 1

example : Nonempty (ContChar (H0ar S (-1)) ≃+ sheafH_Dinv S 2 (-(-1) - 2)) ∧
    Nonempty (ContChar (H1ar S (-1)) ≃+ sheafH_Dinv S 1 (-(-1) - 2)) ∧
    Nonempty (ContChar (H2ar S (-1)) ≃+ sheafH_Dinv S 0 (-(-1) - 2)) :=
  p1_arithmetic_serre_duality S (-1)

example : Nonempty (ContChar (H0ar S (-2)) ≃+ sheafH_Dinv S 2 (-(-2) - 2)) ∧
    Nonempty (ContChar (H1ar S (-2)) ≃+ sheafH_Dinv S 1 (-(-2) - 2)) ∧
    Nonempty (ContChar (H2ar S (-2)) ≃+ sheafH_Dinv S 0 (-(-2) - 2)) :=
  p1_arithmetic_serre_duality S (-2)

example : Nonempty (ContChar (H0ar S (-4)) ≃+ sheafH_Dinv S 2 (-(-4) - 2)) ∧
    Nonempty (ContChar (H1ar S (-4)) ≃+ sheafH_Dinv S 1 (-(-4) - 2)) ∧
    Nonempty (ContChar (H2ar S (-4)) ≃+ sheafH_Dinv S 0 (-(-4) - 2)) :=
  p1_arithmetic_serre_duality S (-4)

/-- The arithmetic groups are the Round-2 ones. -/
example (n : ℤ) : H1ar S n = p1H1cmp S n := H1ar_eq S n

/-- Degree-1 explicit value, `n = 0`: the character attached to `[x⁻¹] ⊗ d` is given by the
residue pairing on actual sheaf cohomology. -/
example (d : Dinv ℤ S) (z : Z1cmp (p1D S 0)) :
    (p1ArithDuality_h1 S 0).symm (sheafH1Basis S (-0 - 2) ⟨0, by decide⟩ ⊗ₜ d)
        (Submodule.Quotient.mk z) =
      ((realExt (codifferentDualEquiv (S := ℤ)
          ((LinearMap.toSpanSingleton S (Dinv ℤ S) d) ∘ₗ
            (sheafSerrePairing S 0).flip (sheafH1Basis S (-0 - 2) ⟨0, by decide⟩) ∘ₗ
            (sheafH0_coeff S 0).symm.toLinearMap)) z.1.2 : ℝ) : AddCircle (1 : ℝ)) :=
  p1ArithDuality_h1_symm_tmul S 0 _ d z

/-- Over `ℤ` (discrete topology). -/
example : letI : TopologicalSpace ℤ := ⊥
    Nonempty (ContChar (H1ar ℤ 2) ≃+ sheafH_Dinv ℤ 1 (-2 - 2)) :=
  letI : TopologicalSpace ℤ := ⊥
  (p1_arithmetic_serre_duality ℤ 2).2.1

end A6

end ArithCoh.P1Round3BTests
