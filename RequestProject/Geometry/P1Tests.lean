module

public import RequestProject.Geometry.P1Multiplication
public import RequestProject.Geometry.P1Dualizing

/-!
# Regression tests for the `ℙ¹` geometry (Round 2)

All tests are theorems/examples checked by the build.  No test is a rank count only: the
duality tests check explicit pairing values and explicit isomorphisms.

1. `O(0)`: `H⁰ ≃ R` with basis `1`, `H¹ = 0`.
2. `O(1)`: `H⁰` basis `{1, x}` (explicit Čech pairs), `H¹ = 0`.
3. `O(-1)`: both zero.
4. `O(-2)`: `H⁰ = 0`, `H¹ ≃ R` with basis `[x⁻¹]`; `⟨1, [x⁻¹]⟩ = 1`.
5. `O(2)` against `O(-4)`: the `3 × 3` residue Gram matrix is the identity `!![1,0,0;0,1,0;0,0,1]`.
6. The compact cone for `n = 0, 1, -1, -2, -4` over `ℤ`.
7. The `i ↔ 2-i` duality for those `n`, over any ring finite free over `ℤ` (e.g. `ℤ`, `𝓞_K`),
   with the explicit residue formula for the pairing.
8. Codifferent transport on `ℤ[i]`: the absolute pairing of `a · 1 ∈ H⁰(O)` with the class
   `[re · x⁻¹] ∈ H¹(O(-2) ⊗ Dinv)` is `Re(a)`.
9. `Ω¹`: `dy = -x⁻² dx`, `H⁰(Ω¹) = 0`, and the trace of `[x⁻¹ dx]` is `1`.
10. Naturality under multiplication by `x : O(0) → O(1)`.
-/

@[expose] public section

noncomputable section

open ArithCoh ArithCoh.P1 ArithCoh.P1Cech ArithCoh.P1Omega NumberField

namespace ArithCoh.P1Tests

variable (R : Type*) [CommRing R]

/-! ### 1. `O(0)` -/

example : h0rank 0 = 1 := by decide
example : h1rank 0 = 0 := by decide
/-- `H⁰(ℙ¹_R, O) ≃ R` (coefficient of `1`). -/
example : H0 R R 0 ≃ₗ[R] (Fin 1 → R) := h0Equiv R R 0
example : Subsingleton (H1 R R 0) := H1_subsingleton R R (by norm_num)
/-- The basis section of `O` is the constant `1 = e₀ = e∞`. -/
example : (h0Basis R 0 ⟨0, by decide⟩ : C0 R) = (Finsupp.single 0 1, Finsupp.single 0 1) := by
  rw [h0Basis_apply]; rfl

/-! ### 2. `O(1)` -/

example : h0rank 1 = 2 := by decide
/-- Basis vector `1 = e₀ = y e∞` of `H⁰(O(1))`. -/
example : (h0Basis R 1 ⟨0, by decide⟩ : C0 R) = (Finsupp.single 0 1, Finsupp.single 1 1) := by
  rw [h0Basis_apply]; rfl
/-- Basis vector `x e₀ = e∞` of `H⁰(O(1))`. -/
example : (h0Basis R 1 ⟨1, by decide⟩ : C0 R) = (Finsupp.single 1 1, Finsupp.single 0 1) := by
  rw [h0Basis_apply]; rfl
example : Subsingleton (H1 R R 1) := H1_subsingleton R R (by norm_num)

/-! ### 3. `O(-1)` -/

example : H0 R R (-1) = ⊥ ∧ Subsingleton (H1 R R (-1)) := cech_O_neg_one R R

/-! ### 4. `O(-2)` and the residue of `x⁻¹` -/

example : H0 R R (-2) = ⊥ := H0_eq_bot R R (by norm_num)
example : h1rank (-2) = 1 := by decide
/-- `H¹(ℙ¹_R, O(-2)) ≃ R` (coefficient of `x⁻¹`). -/
example : H1 R R (-2) ≃ₗ[R] (Fin 1 → R) := h1Equiv R R (-2)
/-- The basis of `H¹(O(-2))` is the class of `x⁻¹`. -/
example : h1Basis R (-2) ⟨0, by decide⟩ = Submodule.Quotient.mk (Finsupp.single (-1) 1) := by
  rw [h1Basis_apply]; rfl

/-- **Residue test:** `⟨1, [x⁻¹]⟩ = +1` for `1 ∈ H⁰(O)` and `[x⁻¹] ∈ H¹(O(-2))`. -/
theorem residue_one_xinv :
    serrePairing R R 0 (h0Basis R 0 ⟨0, by decide⟩)
      (Submodule.Quotient.mk (Finsupp.single (-1) 1)) = 1 := by
  have := serrePairing_mk_single (M := R) 0 (h0Basis R 0 ⟨0, by decide⟩) 0 (1 : R)
  simp only [Nat.cast_zero, sub_zero] at this
  rw [this, h0Basis_apply]
  simp

/-! ### 5. `O(2)` against `O(-4)`: the `3 × 3` Gram matrix -/

example : h0rank 2 = 3 := by decide
example : h1rank (-2 - 2) = 3 := by decide

/-- **The residue Gram matrix of `H⁰(O(2)) × H¹(O(-4))` in the bases `1, x, x²` and
`[x⁻¹], [x⁻²], [x⁻³]` is the `3 × 3` identity.** -/
theorem gram_O2_Ominus4 :
    (Matrix.of fun i j : Fin 3 =>
        serrePairing R R 2 (h0Basis R 2 (Fin.cast (by decide) i))
          (h1Basis R (-2 - 2) (Fin.cast (by decide) j))) =
      !![1, 0, 0; 0, 1, 0; 0, 0, 1] := by
  ext i j
  rw [Matrix.of_apply, serrePairing_basis]
  fin_cases i <;> fin_cases j <;> rfl

/-! ### 6. Compact cone for `n = 0, 1, -1, -2, -4` (over `ℤ`) -/

example : h0rank 0 = 1 ∧ h0rank 1 = 2 := by decide

example : p1H0cmp ℤ 0 = ⊥ ∧ Nonempty (p1H1cmp ℤ 0 ≃ₗ[ℤ] Torus (Fin (h0rank 0) → ℤ)) ∧
    Subsingleton (p1H2cmp ℤ 0) :=
  ⟨p1H0cmp_eq_bot ℤ 0, ⟨p1H1cmp_equiv_torus ℤ 0⟩, p1H2cmp_subsingleton ℤ (by norm_num)⟩

example : p1H0cmp ℤ 1 = ⊥ ∧ Nonempty (p1H1cmp ℤ 1 ≃ₗ[ℤ] Torus (Fin (h0rank 1) → ℤ)) ∧
    Subsingleton (p1H2cmp ℤ 1) :=
  ⟨p1H0cmp_eq_bot ℤ 1, ⟨p1H1cmp_equiv_torus ℤ 1⟩, p1H2cmp_subsingleton ℤ (by norm_num)⟩

example : p1H0cmp ℤ (-1) = ⊥ ∧ Subsingleton (p1H1cmp ℤ (-1)) ∧
    Subsingleton (p1H2cmp ℤ (-1)) := p1_compact_neg_one ℤ

example : p1H0cmp ℤ (-2) = ⊥ ∧ Subsingleton (p1H1cmp ℤ (-2)) ∧
    Nonempty (p1H2cmp ℤ (-2) ≃ₗ[ℤ] Torus (Fin 1 → ℤ)) := p1_compact_le_neg_two ℤ le_rfl

example : p1H0cmp ℤ (-4) = ⊥ ∧ Subsingleton (p1H1cmp ℤ (-4)) ∧
    Nonempty (p1H2cmp ℤ (-4) ≃ₗ[ℤ] Torus (Fin 3 → ℤ)) := p1_compact_le_neg_two ℤ (by norm_num)

/-! ### 7. The `i ↔ 2-i` duality on these examples -/

section Duality

variable (S : Type*) [CommRing S] [Module.Free ℤ S] [Module.Finite ℤ S] [TopologicalSpace S]

example : Nonempty (ContChar (p1H0cmp S 0) ≃+ H2) ∧
    Nonempty (ContChar (p1H1cmp S 0) ≃+ H1 S (Dinv ℤ S) (-0 - 2)) ∧
    Nonempty (ContChar (p1H2cmp S 0) ≃+ H0 S (Dinv ℤ S) (-0 - 2)) :=
  p1Cech_compact_duality S 0

example : Nonempty (ContChar (p1H1cmp S 1) ≃+ H1 S (Dinv ℤ S) (-1 - 2)) :=
  (p1Cech_compact_duality S 1).2.1

example : Nonempty (ContChar (p1H2cmp S (-1)) ≃+ H0 S (Dinv ℤ S) (-(-1) - 2)) :=
  (p1Cech_compact_duality S (-1)).2.2

example : Nonempty (ContChar (p1H2cmp S (-2)) ≃+ H0 S (Dinv ℤ S) (-(-2) - 2)) :=
  (p1Cech_compact_duality S (-2)).2.2

example : Nonempty (ContChar (p1H2cmp S (-4)) ≃+ H0 S (Dinv ℤ S) (-(-4) - 2)) :=
  (p1Cech_compact_duality S (-4)).2.2

/-- The Round-1 compact groups for `n = 1` over `S`: `H¹_cmp ≃ (S²)_ℝ / S²`. -/
example : Nonempty (p1H1cmp S 1 ≃ₗ[ℤ] Torus (Fin (h0rank 1) → S)) := ⟨p1H1cmp_equiv_torus S 1⟩

end Duality

/-- Over any ring of integers `𝓞_K` (with the discrete topology). -/
example (K : Type*) [Field K] [NumberField K] (n : ℤ) :
    letI : TopologicalSpace (𝓞 K) := ⊥
    Nonempty (ContChar (p1H0cmp (𝓞 K) n) ≃+ H2) ∧
    Nonempty (ContChar (p1H1cmp (𝓞 K) n) ≃+ H1 (𝓞 K) (Dinv ℤ (𝓞 K)) (-n - 2)) ∧
    Nonempty (ContChar (p1H2cmp (𝓞 K) n) ≃+ H0 (𝓞 K) (Dinv ℤ (𝓞 K)) (-n - 2)) :=
  letI : TopologicalSpace (𝓞 K) := ⊥
  p1Cech_compact_duality (𝓞 K) n

/-- **Explicit value (degree 1), over `𝓞_K`:** the character attached to the class `[η]` is
evaluated through the residue pairing (`p1Cech_compact_duality_h1_symm_mk`). -/
example (K : Type*) [Field K] [NumberField K] (n : ℤ) (η : C1 (Dinv ℤ (𝓞 K)))
    (z : Z1cmp (p1D (𝓞 K) n)) :
    letI : TopologicalSpace (𝓞 K) := ⊥
    (p1Cech_compact_duality_h1 (𝓞 K) n).symm (Submodule.Quotient.mk η)
        (Submodule.Quotient.mk z) =
      ((realExt (codifferentDualEquiv (S := ℤ)
          ((resPairC (𝓞 K) (Dinv ℤ (𝓞 K))).flip η ∘ₗ LinearMap.fst (𝓞 K) _ _ ∘ₗ
            h0SectionC (𝓞 K) (𝓞 K) n)) z.1.2 : ℝ) : AddCircle (1 : ℝ)) :=
  letI : TopologicalSpace (𝓞 K) := ⊥
  p1Cech_compact_duality_h1_symm_mk (𝓞 K) n η z

/-! ### 8. Codifferent transport on `ℤ[i]` -/

/-- The real-part functional `ℤ[i] → ℤ`, an element of `Dinv ℤ ℤ[i] = Hom_ℤ(ℤ[i], ℤ)`. -/
def reZi : GaussianInt →ₗ[ℤ] ℤ where
  toFun z := z.re
  map_add' z w := Zsqrtd.re_add z w
  map_smul' n z := by simp

/-- **G7 on `ℤ[i]`:** the absolute pairing of the section `a · 1 ∈ H⁰(ℙ¹_{ℤ[i]}, O)` with the
class `[re · x⁻¹] ∈ H¹(O(-2) ⊗ Dinv)` is `Re(a)`: the `ℤ[i]`-structure enters only through the
codifferent `Dinv = Hom_ℤ(ℤ[i], ℤ)`. -/
theorem gaussian_absolute_pairing (a : GaussianInt) :
    absoluteSerreDuality GaussianInt 0
        (Submodule.Quotient.mk (Finsupp.single (-1) (Dinv.of reZi)))
        (a • h0Basis GaussianInt 0 ⟨0, by decide⟩) = a.re := by
  rw [absoluteSerreDuality_mk]
  have h1 : ((a • h0Basis GaussianInt 0 ⟨0, by decide⟩ : H0 GaussianInt GaussianInt 0) : C0 GaussianInt).1 =
      Finsupp.single 0 a := by
    rw [Submodule.coe_smul, Prod.smul_fst, h0Basis_apply, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  rw [h1, resPairC_single_left]
  simp [reZi]

/-! ### 9. `Ω¹` -/

example : dy R = -(LaurentPolynomial.T (-2) : LaurentPolynomial R) • dx R := dy_eq R
example : LinearMap.ker (cechOmega R) = ⊥ := omegaH0_eq_bot R
/-- The trace of `[x⁻¹ dx] ∈ H¹(Ω¹)` is `1`. -/
example : omegaTrace R (Submodule.Quotient.mk
    ((LaurentPolynomial.T (-1) : LaurentPolynomial R) • dx R)) = 1 := by
  rw [omegaTrace_mk]
  simp [-LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T]

/-! ### 10. Naturality under `·x : O(0) → O(1)` -/

example (s : RevH1 ℤ (PnD ℤ ℤ (0 + ((1 : ℕ) : ℤ)))) (w : p1H1cmp ℤ 0) :
    (compactCone_pontryagin_duality_h1 ℤ (PnD ℤ ℤ (0 + ((1 : ℕ) : ℤ)))).symm s
        (h1cmpMap ℤ (mulP0 ℤ 0 (le_refl 1)) (mulP1 ℤ 0 (le_refl 1))
          (mulP_square ℤ 0 (le_refl 1)) w) =
      (compactCone_pontryagin_duality_h1 ℤ (PnD ℤ ℤ 0)).symm
        (revH1Map ℤ (mulP0 ℤ 0 (le_refl 1)) (mulP1 ℤ 0 (le_refl 1))
          (mulP_square ℤ 0 (le_refl 1)) s) w :=
  (p1_multiplication_natural ℤ 0 (le_refl 1)).1 s w

end ArithCoh.P1Tests
