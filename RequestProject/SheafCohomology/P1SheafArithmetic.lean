module

public import RequestProject.SheafCohomology.P1SheafDuality

/-!
# Round 3B, part VII: geometric arithmetic cohomology of `O(n)` on `ℙ¹_R` and its duality (A6)

Let `R` be a commutative ring which is finite free over `ℤ` (e.g. `𝓞_K`).

**Definition.** `H^i_ar(ℙ¹_R, O(n))` (`H0ar`, `H1ar`, `H2ar`) is the Round-1 compact-cone
cohomology of the geometric global cohomology complex `p1GlobalCohomologyComplex R n`, whose
cohomology *is* the actual sheaf cohomology of `O(n)`
(`p1GlobalCohomologyComplex_computes_sheafCohomology`). These objects agree with the Round-2
`p1Hicmp` (`p1GlobalD_eq`, `H1ar_eq`, …, all by `rfl`).

**(A6), the principal endpoint** `p1_arithmetic_serre_duality`: for `i = 0, 1, 2`,

  `ContChar(H^i_ar(ℙ¹_R, O(n))) ≃+ H^{2-i}(ℙ¹_R, O(-n-2)) ⊗_R Dinv`,

with `H^{2-i}` Mathlib's derived-functor sheaf cohomology of the actual sheaf `O(-n-2)` on
`Proj R[X₀,X₁]`. The inputs are: the actual scheme and twisting sheaf (Round 3A), affine vanishing
of `H¹` and `H²` and the Mayer–Vietoris sequence (Round 3B, `H⁰`, `H¹` identification and
`H²(ℙ¹, O(m)) = 0`), the residue pairing (Round 2), and the Round-1 compact-cone duality. No
comparison between Čech and sheaf cohomology is assumed.

In degree `1` the duality is induced by the residue pairing followed by the codifferent:
`p1ArithDuality_h1_symm_tmul` shows that the character attached to `η ⊗ d` sends the class of a
cone cocycle `(q, x)` to `φ_ℝ(x) mod ℤ`, where `φ(c) = d(⟨ι(c), η⟩)` and `⟨·,·⟩` is
`sheafSerrePairing` on actual sheaf cohomology.

As in `P1SheafDuality.lean`, `H^j(ℙ¹_R, O(m) ⊗ Dinv)` is realised as `H^j(ℙ¹_R, O(m)) ⊗_R Dinv`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace TensorProduct
  ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.P1Cech

namespace ArithCoh.P1Geom

variable (R : Type u) [CommRing R]

/-! ### Base change of Čech `H⁰` -/

section Tensor

variable {R} (M : Type*) [AddCommGroup M] [Module R M]

/-- **Base change for Čech `H⁰`**: `H⁰(O(m)) ⊗_R M ≃ₗ[R] H⁰(O(m) ⊗ M)`, through the coefficient
coordinates. -/
def h0TensorEquiv (m : ℤ) : H0 R R m ⊗[R] M ≃ₗ[R] H0 R M m :=
  (TensorProduct.congr (h0Equiv R R m) (LinearEquiv.refl R M)).trans
    ((TensorProduct.comm R _ M).trans
      ((TensorProduct.piScalarRight R R M (Fin (h0rank m))).trans (h0Equiv R M m).symm))

end Tensor


section Compat

variable {R} (M : Type*) [AddCommGroup M] [Module R M]

/-- The residue pairing commutes with base change: `⟨s, ι(x ⊗ m)⟩_M = ⟨s, x⟩_R • m`. -/
lemma serrePairing_h1TensorEquiv (n : ℤ) (s : H0 R R n) (x : H1 R R (-n - 2)) (m : M) :
    serrePairing R M n s (h1TensorEquiv M (-n - 2) (x ⊗ₜ m)) = serrePairing R R n s x • m := by
  have h : (serrePairing R M n s ∘ₗ (h1TensorEquiv M (-n - 2)).toLinearMap ∘ₗ
      (TensorProduct.mk R _ M).flip m) = (LinearMap.toSpanSingleton R M m) ∘ₗ serrePairing R R n s := by
    refine (h1Basis R (-n - 2)).ext fun i => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, LinearEquiv.coe_coe, LinearMap.toSpanSingleton_apply]
    rw [h1TensorEquiv_basis, serrePairing_mk_single, h1Basis_apply, serrePairing_mk_single,
      smul_eq_mul, mul_one]
  exact congrArg (fun f => f x) h

end Compat

/-! ### The arithmetic cohomology groups -/

/-- The geometric global cohomology complex, as a map of abelian groups (the input of the
Round-1 compact cone). -/
abbrev p1GlobalD (n : ℤ) : Pn0 R n →ₗ[ℤ] Pn1 R n :=
  (p1GlobalCohomologyComplex R n).restrictScalars ℤ

/-- `H⁰_ar(ℙ¹_R, O(n))`: compact-cone `H⁰` of the geometric global cohomology complex. -/
abbrev H0ar (n : ℤ) := H0cmp (p1GlobalD R n)

/-- `H¹_ar(ℙ¹_R, O(n))`: compact-cone `H¹` of the geometric global cohomology complex. -/
abbrev H1ar (n : ℤ) := H1cmp (p1GlobalD R n)

/-- `H²_ar(ℙ¹_R, O(n))`: compact-cone `H²` of the geometric global cohomology complex. -/
abbrev H2ar (n : ℤ) := H2cmp (p1GlobalD R n)

/-- The geometric complex is the Round-2 input of `p1Hicmp`. -/
theorem p1GlobalD_eq (n : ℤ) : p1GlobalD R n = p1D R n := rfl

/-- **Agreement with Round 2**, degree 0. -/
theorem H0ar_eq (n : ℤ) : H0ar R n = p1H0cmp R n := rfl

/-- **Agreement with Round 2**, degree 1. -/
theorem H1ar_eq (n : ℤ) : H1ar R n = p1H1cmp R n := rfl

/-- **Agreement with Round 2**, degree 2. -/
theorem H2ar_eq (n : ℤ) : H2ar R n = p1H2cmp R n := rfl

/-! ### (A6) -/

lemma sheafH_Dinv_two_subsingleton (m : ℤ) : Subsingleton (sheafH_Dinv R 2 m) := by
  have := P1Twist_sheafH2_eq_zero R m
  refine subsingleton_of_forall_eq 0 fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul x d => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul]
  | add a b ha hb => rw [ha, hb, add_zero]

instance sheafH_Dinv_two_unique (m : ℤ) : Unique (sheafH_Dinv R 2 m) :=
  have := sheafH_Dinv_two_subsingleton R m
  uniqueOfSubsingleton 0

variable [Module.Free ℤ R] [Module.Finite ℤ R] [TopologicalSpace R]

/-- **(A6), degree 0.** `ContChar(H⁰_ar(ℙ¹_R, O(n))) ≃+ H²(ℙ¹_R, O(-n-2)) ⊗_R Dinv` (both are
trivial: `H⁰_ar = 0` and `H²(ℙ¹_R, O(-n-2)) = 0`). -/
def p1ArithDuality_h0 (n : ℤ) : ContChar (H0ar R n) ≃+ sheafH_Dinv R 2 (-n - 2) :=
  (p1Cech_compact_duality_h0 R n).trans AddEquiv.ofUnique

/-- **(A6), degree 1.** `ContChar(H¹_ar(ℙ¹_R, O(n))) ≃+ H¹(ℙ¹_R, O(-n-2)) ⊗_R Dinv`. -/
def p1ArithDuality_h1 (n : ℤ) : ContChar (H1ar R n) ≃+ sheafH_Dinv R 1 (-n - 2) :=
  (p1Cech_compact_duality_h1 R n).trans
    ((h1TensorEquiv (Dinv ℤ R) (-n - 2)).symm.trans
      (TensorProduct.congr (P1Twist_sheafH1_linearEquiv R (-n - 2)).symm
        (LinearEquiv.refl R (Dinv ℤ R)))).toAddEquiv

/-- **(A6), degree 2.** `ContChar(H²_ar(ℙ¹_R, O(n))) ≃+ H⁰(ℙ¹_R, O(-n-2)) ⊗_R Dinv`. -/
def p1ArithDuality_h2 (n : ℤ) : ContChar (H2ar R n) ≃+ sheafH_Dinv R 0 (-n - 2) :=
  (p1Cech_compact_duality_h2 R n).trans
    ((h0TensorEquiv (Dinv ℤ R) (-n - 2)).symm.trans
      (TensorProduct.congr (P1Twist_sheafH0_linearEquiv R (-n - 2)).symm
        (LinearEquiv.refl R (Dinv ℤ R)))).toAddEquiv

/-- **(A6) — the principal endpoint of Round 3B.** For a commutative ring `R` finite free over
`ℤ` and every `n ∈ ℤ`:

  `ContChar(H^i_ar(ℙ¹_R, O(n))) ≃+ H^{2-i}_sheaf(ℙ¹_R, O(-n-2)) ⊗_R Dinv`   (`i = 0, 1, 2`),

where `H^i_ar` is the Round-1 compact cone of the geometric global cohomology complex and
`H^j_sheaf` is Mathlib's derived-functor sheaf cohomology of the actual twisting sheaf on
`Proj R[X₀,X₁]`. -/
theorem p1_arithmetic_serre_duality (n : ℤ) :
    Nonempty (ContChar (H0ar R n) ≃+ sheafH_Dinv R 2 (-n - 2)) ∧
      Nonempty (ContChar (H1ar R n) ≃+ sheafH_Dinv R 1 (-n - 2)) ∧
      Nonempty (ContChar (H2ar R n) ≃+ sheafH_Dinv R 0 (-n - 2)) :=
  ⟨⟨p1ArithDuality_h0 R n⟩, ⟨p1ArithDuality_h1 R n⟩, ⟨p1ArithDuality_h2 R n⟩⟩

/-- **(A6) in degree 1 is induced by the residue pairing on actual sheaf cohomology.**
The character of `H¹_ar(ℙ¹_R, O(n))` attached to `η ⊗ d` (`η ∈ H¹_sheaf(ℙ¹_R, O(-n-2))`,
`d ∈ Dinv`) sends the class of a cone cocycle `(q, x)` to `φ_ℝ(x) mod ℤ`, where
`φ(c) = d(⟨s_c, η⟩)`, `s_c ∈ H⁰_sheaf(ℙ¹_R, O(n))` is the global section with coefficient vector
`c`, and `⟨·,·⟩` is `sheafSerrePairing`. -/
theorem p1ArithDuality_h1_symm_tmul (n : ℤ) (η : (twistAb R (-n - 2)).H' 1 ⊤)
    (d : Dinv ℤ R) (z : Z1cmp (p1D R n)) :
    (p1ArithDuality_h1 R n).symm (η ⊗ₜ d) (Submodule.Quotient.mk z) =
      ((realExt (codifferentDualEquiv (S := ℤ)
          ((LinearMap.toSpanSingleton R (Dinv ℤ R) d) ∘ₗ (sheafSerrePairing R n).flip η ∘ₗ
            (sheafH0_coeff R n).symm.toLinearMap)) z.1.2 : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨e, he⟩ := Submodule.Quotient.mk_surjective _
    (h1TensorEquiv (Dinv ℤ R) (-n - 2) (P1Twist_sheafH1_linearEquiv R (-n - 2) η ⊗ₜ d))
  have h1 : (p1ArithDuality_h1 R n).symm (η ⊗ₜ d) =
      (p1Cech_compact_duality_h1 R n).symm (Submodule.Quotient.mk e) := by
    rw [he]
    simp [p1ArithDuality_h1, AddEquiv.symm_trans_apply]
  have hφ : (resPairC R (Dinv ℤ R)).flip e ∘ₗ LinearMap.fst R _ _ ∘ₗ h0SectionC R R n =
      (LinearMap.toSpanSingleton R (Dinv ℤ R) d) ∘ₗ (sheafSerrePairing R n).flip η ∘ₗ
        (sheafH0_coeff R n).symm.toLinearMap := by
    refine LinearMap.ext fun c => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
      LinearMap.fst_apply, LinearEquiv.coe_coe, LinearMap.toSpanSingleton_apply]
    rw [sheafSerrePairing_apply, sheafH0_coeff, LinearEquiv.symm_trans_apply,
      LinearEquiv.apply_symm_apply, ← serrePairing_h1TensorEquiv, ← he, serrePairing_mk,
      h0Equiv_symm_apply]
    rfl
  rw [h1, p1Cech_compact_duality_h1_symm_mk, hφ]

end ArithCoh.P1Geom
