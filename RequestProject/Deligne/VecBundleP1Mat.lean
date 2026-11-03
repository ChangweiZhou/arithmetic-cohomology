import RequestProject.Deligne.P1Cover

/-!
# `π_*` of a rank-`n` bundle on a `P1Cover` is a vector bundle on `ℙ¹_R` (§9 inputs, B6a)

A rank-`n` bundle `E_G` on a `P1Cover` `C` is given by a transition matrix
`G ∈ GL_n(A₀₁)`: chart modules `A₀ⁿ`, `A₁ⁿ`, overlap `A₀₁ⁿ`, restrictions `ρ₀` and `G · ρ₁`.

* `vco0`, `vco1`, `vco01`: coordinates `A₀ⁿ ≅ R[x]^{n d}`, `A₁ⁿ ≅ R[y]^{n d}`,
  `A₀₁ⁿ ≅ R[x^±]^{n d}` (block `(i, a) ↦ n·… `, via `finProdFinEquiv`).
* **`vbm G`**: the transition matrix of `π_* E_G` on `ℙ¹_R`, the block matrix
  `(mulMat (G i j) · g)_{i j}`; `vbm'`, `vbm_mul`, `vbm'_mul`: it is invertible
  (`G G' = 1`). **`vco_r0`, `vco_r1`**: in the coordinates, the restrictions of `E_G` are
  `iA` and `rB (vbm G)`, i.e. `π_* E_G` is the vector bundle on `ℙ¹_R` with transition
  matrix `vbm G` (D4d-1). The `n = 1` case is D3c-1's `bm`.

General: any commutative ring, any rank, any `P1Cover`.
-/

noncomputable section

open Polynomial LaurentPolynomial Module Matrix TensorProduct

universe u

namespace ArithCoh.Deligne.P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R)

lemma mulMat_add (u v : C.A01) : C.mulMat (u + v) = C.mulMat u + C.mulMat v :=
  mulVec_injective fun x => by
    rw [add_mulVec, mulMat_mulVec, mulMat_mulVec, mulMat_mulVec, add_mul, map_add]

lemma mulMat_zero : C.mulMat 0 = 0 :=
  mulVec_injective fun x => by rw [zero_mulVec, mulMat_mulVec, zero_mul, map_zero]

/-- `mulMat` as an additive map. -/
def mulMatHom : C.A01 →+ Matrix (Fin C.d) (Fin C.d) R[T;T⁻¹] where
  toFun := C.mulMat
  map_zero' := C.mulMat_zero
  map_add' := C.mulMat_add

lemma e01_mul_ρ1 (u : C.A01) (c : C.A1) :
    C.e01 (u * C.ρ1 c) = rB (C.mulMat u * C.g) (C.e1 c) := by
  rw [rB_apply, ← mulVec_mulVec, ← rB_apply, ← C.hr1, mulMat_mulVec, LinearEquiv.symm_apply_apply]

variable {n : ℕ}

/-- **The transition matrix of `π_* E_G`**: the block matrix `(mulMat (G i j) · g)`. -/
def vbm (G : Matrix (Fin n) (Fin n) C.A01) : Matrix (Fin (n * C.d)) (Fin (n * C.d)) R[T;T⁻¹] :=
  (Matrix.comp (Fin n) (Fin n) (Fin C.d) (Fin C.d) _ (Matrix.of fun i j => C.mulMat (G i j) * C.g)).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

/-- Its inverse, from `G' = G⁻¹`. -/
def vbm' (G' : Matrix (Fin n) (Fin n) C.A01) : Matrix (Fin (n * C.d)) (Fin (n * C.d)) R[T;T⁻¹] :=
  (Matrix.comp (Fin n) (Fin n) (Fin C.d) (Fin C.d) _ (Matrix.of fun i j => C.g' * C.mulMat (G' i j))).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

lemma vbm_mul {G G' : Matrix (Fin n) (Fin n) C.A01} (h : G * G' = 1) : C.vbm G * C.vbm' G' = 1 := by
  rw [vbm, vbm', submatrix_mul_equiv, ← compRingEquiv_apply, ← compRingEquiv_apply, ← map_mul]
  have : (Matrix.of (fun i j => C.mulMat (G i j) * C.g) *
      Matrix.of fun i j => C.g' * C.mulMat (G' i j)) = 1 := by
    refine Matrix.ext fun i k => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have e : ∀ j, C.mulMat (G i j) * C.g * (C.g' * C.mulMat (G' j k)) =
        C.mulMatHom (G i j * G' j k) := fun j => by
      rw [mulMatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mulMat_mul, mul_assoc,
        ← mul_assoc C.g, C.hgg, one_mul]
    simp only [e, ← map_sum, ← Matrix.mul_apply, h]
    by_cases hik : i = k
    · subst hik; simp [mulMatHom, mulMat_one]
    · simp [hik, mulMatHom, mulMat_zero]
  rw [this, map_one, submatrix_one_equiv]

lemma vbm'_mul {G G' : Matrix (Fin n) (Fin n) C.A01} (h : G' * G = 1) :
    C.vbm' G' * C.vbm G = 1 := by
  rw [vbm, vbm', submatrix_mul_equiv, ← compRingEquiv_apply, ← compRingEquiv_apply, ← map_mul]
  have : (Matrix.of (fun i j => C.g' * C.mulMat (G' i j)) *
      Matrix.of fun i j => C.mulMat (G i j) * C.g) = 1 := by
    refine Matrix.ext fun i k => ?_
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have e : ∀ j, C.g' * C.mulMat (G' i j) * (C.mulMat (G j k) * C.g) =
        C.g' * C.mulMatHom (G' i j * G j k) * C.g := fun j => by
      rw [mulMatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mulMat_mul]; simp only [mul_assoc]
    simp only [e, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, ← Matrix.mul_apply, h]
    by_cases hik : i = k
    · subst hik; simp [mulMatHom, mulMat_one, C.hg'g]
    · simp [hik, mulMatHom, mulMat_zero]
  rw [this, map_one, submatrix_one_equiv]

/-! ### Coordinates and the restrictions of `E_G` -/

variable (n) in
/-- Block coordinates `Nⁿ ≅ M^{n d}` from `N ≅ M^d`. -/
def blockEquiv {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : N ≃ₗ[R] (Fin C.d → M)) : (Fin n → N) ≃ₗ[R] (Fin (n * C.d) → M) :=
  (LinearEquiv.piCongrRight fun _ => e).trans ((LinearEquiv.curry R M (Fin n) (Fin C.d)).symm.trans
    (LinearEquiv.funCongrLeft R M finProdFinEquiv.symm))

lemma blockEquiv_apply {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : N ≃ₗ[R] (Fin C.d → M)) (x : Fin n → N) (k : Fin (n * C.d)) :
    C.blockEquiv n e x k = e (x (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2 := rfl

/-- The restriction `A₀ⁿ → A₀₁ⁿ` of `E_G`. -/
def vr0 : (Fin n → C.A0) →ₗ[R] (Fin n → C.A01) :=
  LinearMap.pi fun i => C.ρ0.toLinearMap ∘ₗ LinearMap.proj i

/-- The restriction `A₁ⁿ → A₀₁ⁿ` of `E_G`: `c ↦ G · ρ₁(c)`. -/
def vr1 (G : Matrix (Fin n) (Fin n) C.A01) : (Fin n → C.A1) →ₗ[R] (Fin n → C.A01) :=
  LinearMap.pi fun i => ∑ j, LinearMap.mulLeft R (G i j) ∘ₗ C.ρ1.toLinearMap ∘ₗ LinearMap.proj j

lemma vr1_apply (G : Matrix (Fin n) (Fin n) C.A01) (c : Fin n → C.A1) (i : Fin n) :
    C.vr1 G c i = ∑ j, G i j * C.ρ1 (c j) := by
  simp [vr1, LinearMap.sum_apply]

/-- In coordinates, `ρ₀` on `A₀ⁿ` is `iA`. -/
theorem vco_r0 (a : Fin n → C.A0) :
    C.blockEquiv n C.e01 (C.vr0 a) = iA R (n * C.d) (C.blockEquiv n C.e0 a) := by
  funext k
  rw [blockEquiv_apply, iA_apply, blockEquiv_apply]
  simp [vr0, C.hr0, iA_apply]

/-- **In coordinates, `G · ρ₁` on `A₁ⁿ` is `rB (vbm G)`**: `π_* E_G` has transition `vbm G`. -/
theorem vco_r1 (G : Matrix (Fin n) (Fin n) C.A01) (c : Fin n → C.A1) :
    C.blockEquiv n C.e01 (C.vr1 G c) = rB (C.vbm G) (C.blockEquiv n C.e1 c) := by
  funext k
  rw [blockEquiv_apply, vr1_apply, map_sum, Finset.sum_apply, rB_apply, vbm,
    submatrix_mulVec_equiv, Function.comp_apply]
  simp only [e01_mul_ρ1, rB_apply, mulVec, dotProduct, Equiv.symm_symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  simp [iI_apply, blockEquiv_apply]

end ArithCoh.Deligne.P1Cover
