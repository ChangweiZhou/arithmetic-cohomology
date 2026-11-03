import RequestProject.Deligne.P1Cover
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Base change of a curve finite over `ℙ¹_R` (worker C, MT6b)

**General** (any `R → S`): `P1Cover.baseChange C S`, the curve `C_S` with charts `S ⊗ Aᵢ`,
restrictions `id ⊗ ρᵢ`, coordinates `eBC0`, `eBC1`, `eBC01` (built from `eP`:
`S ⊗ R[x]^d ≃ S[x]^d`, Mathlib's `polyEquivTensor'`, and `eL`: `S ⊗ R[x^±]^d ≃ S[x^±]^d`,
Mathlib's `AddMonoidAlgebra.scalarTensorEquiv`), and transition matrix `g` mapped coefficientwise
(`lmap`). The axioms: `heBC0`, `heBC1`, `heBC01`, `hrBC0` (`iA_map`), `hrBC1` (`rB_map`, from
`lmap_toLaurent`, `lmap_invert`, `RingHom.map_mulVec`). `unitBC`: `u ↦ 1 ⊗ u` on transition units.
-/

noncomputable section
open TensorProduct Module Polynomial LaurentPolynomial
universe u

namespace ArithCoh.Deligne.BC

variable (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

/-- Coefficientwise `R[x^±] → S[x^±]`. -/
abbrev lmap : R[T;T⁻¹] →ₐ[R] S[T;T⁻¹] := AddMonoidAlgebra.mapRangeAlgHom ℤ (Algebra.ofId R S)

variable {R S}

lemma lmap_single (n : ℤ) (a : R) :
    lmap R S (AddMonoidAlgebra.single n a) = AddMonoidAlgebra.single n (algebraMap R S a) :=
  AddMonoidAlgebra.mapRangeAlgHom_single _ _ _

lemma lmap_C_mul_T (n : ℤ) (a : R) :
    lmap R S (LaurentPolynomial.C a * T n) = LaurentPolynomial.C (algebraMap R S a) * T n := by
  rw [← single_eq_C_mul_T, ← single_eq_C_mul_T, lmap_single]

lemma lmap_toLaurent (p : R[X]) :
    lmap R S (toLaurent p) = toLaurent (p.map (algebraMap R S)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, toLaurent_C, map_pow, toLaurent_X, T_pow, mul_one,
      ← single_eq_C_mul_T, lmap_single, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, map_mul, toLaurent_C, map_pow, toLaurent_X, T_pow, mul_one,
      ← single_eq_C_mul_T]

lemma lmap_invert (f : R[T;T⁻¹]) : lmap R S (invert f) = invert (lmap R S f) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | C_mul_T n a =>
    rw [map_mul, invert_C, invert_T, lmap_C_mul_T, lmap_C_mul_T, map_mul, invert_C, invert_T]

variable (S) in
/-- `S ⊗ R[x]^d ≃ S[x]^d`. -/
def eP (d : ℕ) : S ⊗[R] (Fin d → R[X]) ≃ₗ[S] (Fin d → S[X]) :=
  (TensorProduct.piRight R S S (fun _ : Fin d => R[X])).trans
    (LinearEquiv.piCongrRight fun _ => (polyEquivTensor' R S).symm.toLinearEquiv)

lemma eP_tmul (d : ℕ) (s : S) (v : Fin d → R[X]) :
    eP S d (s ⊗ₜ v) = fun i => s • (v i).map (algebraMap R S) := by
  funext i
  simp [eP, polyEquivTensor_symm_apply_tmul_eq_smul]

variable (S) in
/-- `S ⊗ R[x^±]^d ≃ S[x^±]^d`. -/
def eL (d : ℕ) : S ⊗[R] Lam R d ≃ₗ[S] Lam S d :=
  (TensorProduct.piRight R S S (fun _ : Fin d => R[T;T⁻¹])).trans
    (LinearEquiv.piCongrRight fun _ => (AddMonoidAlgebra.scalarTensorEquiv R S).toLinearEquiv)

lemma eL_tmul (d : ℕ) (s : S) (v : Lam R d) : eL S d (s ⊗ₜ v) = fun i => s • lmap R S (v i) := by
  funext i
  simp [eL]

lemma toLaurent_smul' (s : S) (p : S[X]) : toLaurent (s • p) = s • toLaurent p := by
  rw [← Polynomial.toLaurentAlg_apply, ← Polynomial.toLaurentAlg_apply, map_smul]

lemma iA_map {d : ℕ} (s : S) (v : Fin d → R[X]) :
    iA S d (fun i => s • (v i).map (algebraMap R S)) = fun i => s • lmap R S (iA R d v i) := by
  funext i
  rw [iA_apply, iA_apply, toLaurent_smul', lmap_toLaurent]

lemma rB_map {d : ℕ} (h : Matrix (Fin d) (Fin d) R[T;T⁻¹]) (s : S) (v : Fin d → R[X]) :
    rB (h.map (lmap R S)) (fun i => s • (v i).map (algebraMap R S)) =
      fun i => s • lmap R S (rB h v i) := by
  have hv : (fun i => s • (v i).map (algebraMap R S)) = s • fun i => (v i).map (algebraMap R S) :=
    rfl
  have hI : iI S d (fun i => (v i).map (algebraMap R S)) = fun i => lmap R S (iI R d v i) := by
    funext i
    rw [iI_apply, iI_apply, lmap_invert, lmap_toLaurent]
  rw [hv, map_smul, rB_apply, hI, rB_apply]
  funext i
  rw [Pi.smul_apply, ← (lmap R S).coe_toRingHom, RingHom.map_mulVec]
  rfl

end ArithCoh.Deligne.BC

namespace ArithCoh.Deligne.P1Cover

open ArithCoh.Deligne.BC

variable {R : Type u} [CommRing R] (C : P1Cover R) (S : Type u) [CommRing S] [Algebra R S]

/-- Coordinates of `S ⊗ A₀`, `S ⊗ A₁`. -/
abbrev eBC0 : S ⊗[R] C.A0 ≃ₗ[S] (Fin C.d → S[X]) :=
  (AlgebraTensorModule.congr (LinearEquiv.refl S S) C.e0).trans (eP S C.d)
abbrev eBC1 : S ⊗[R] C.A1 ≃ₗ[S] (Fin C.d → S[X]) :=
  (AlgebraTensorModule.congr (LinearEquiv.refl S S) C.e1).trans (eP S C.d)
abbrev eBC01 : S ⊗[R] C.A01 ≃ₗ[S] Lam S C.d :=
  (AlgebraTensorModule.congr (LinearEquiv.refl S S) C.e01).trans (eL S C.d)
abbrev ρBC0 : S ⊗[R] C.A0 →ₐ[S] S ⊗[R] C.A01 := Algebra.TensorProduct.map (AlgHom.id S S) C.ρ0
abbrev ρBC1 : S ⊗[R] C.A1 →ₐ[S] S ⊗[R] C.A01 := Algebra.TensorProduct.map (AlgHom.id S S) C.ρ1

lemma hrBC0 (a : S ⊗[R] C.A0) : C.eBC01 S (C.ρBC0 S a) = iA S C.d (C.eBC0 S a) := by
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul s a =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearEquiv.trans_apply,
      AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, C.hr0, eL_tmul, eP_tmul]
    exact (iA_map s (C.e0 a)).symm
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]

lemma hrBC1 (a : S ⊗[R] C.A1) :
    C.eBC01 S (C.ρBC1 S a) = rB (C.g.map (lmap R S)) (C.eBC1 S a) := by
  induction a using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul s a =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearEquiv.trans_apply,
      AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, C.hr1, eL_tmul, eP_tmul]
    exact (rB_map C.g s (C.e1 a)).symm
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]

lemma heBC0 (a : S ⊗[R] C.A0) :
    C.eBC0 S ((1 ⊗ₜ C.x0) * a) = (X : S[X]) • C.eBC0 S a := by
  induction a using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, smul_zero]
  | tmul s a =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearEquiv.trans_apply,
      AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, C.he0, eP_tmul]
    funext i
    simp [Polynomial.map_mul]
  | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, smul_add]

lemma heBC1 (a : S ⊗[R] C.A1) :
    C.eBC1 S ((1 ⊗ₜ C.y1) * a) = (X : S[X]) • C.eBC1 S a := by
  induction a using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, smul_zero]
  | tmul s a =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearEquiv.trans_apply,
      AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, C.he1, eP_tmul]
    funext i
    simp [Polynomial.map_mul]
  | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, smul_add]

lemma heBC01 (c : S ⊗[R] C.A01) :
    C.eBC01 S (C.ρBC0 S (1 ⊗ₜ C.x0) * c) = (T 1 : S[T;T⁻¹]) • C.eBC01 S c := by
  induction c using TensorProduct.induction_on with
  | zero => rw [mul_zero, map_zero, smul_zero]
  | tmul s c =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearEquiv.trans_apply,
      AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, C.he01, eL_tmul]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    rw [show lmap R S (T 1) = T 1 by
      rw [← mul_one (T 1 : R[T;T⁻¹]), ← map_one LaurentPolynomial.C, mul_comm, lmap_C_mul_T,
        map_one, map_one, one_mul]]
    simp only [Algebra.smul_def, mul_left_comm]
  | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, smul_add]

/-- **The base change `C_S` of a curve finite over `ℙ¹_R` along `R → S`**: charts `S ⊗ Aᵢ`,
restrictions `id ⊗ ρᵢ`, coordinates base changed (`eP`, `eL`), transition matrix mapped
coefficientwise. -/
def baseChange : P1Cover S where
  A0 := S ⊗[R] C.A0
  A1 := S ⊗[R] C.A1
  A01 := S ⊗[R] C.A01
  ρ0 := C.ρBC0 S
  ρ1 := C.ρBC1 S
  x0 := 1 ⊗ₜ C.x0
  y1 := 1 ⊗ₜ C.y1
  hxy := by
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
      C.hxy, Algebra.TensorProduct.one_def, mul_one]
  d := C.d
  e0 := C.eBC0 S
  e1 := C.eBC1 S
  e01 := C.eBC01 S
  he0 := C.heBC0 S
  he1 := C.heBC1 S
  he01 := C.heBC01 S
  g := C.g.map (lmap R S)
  g' := C.g'.map (lmap R S)
  hgg := by rw [← Matrix.map_mul, C.hgg, Matrix.map_one _ (map_zero _) (map_one _)]
  hg'g := by rw [← Matrix.map_mul, C.hg'g, Matrix.map_one _ (map_zero _) (map_one _)]
  hr0 := C.hrBC0 S
  hr1 := C.hrBC1 S

/-- A transition unit of `C`, base changed: `u ↦ 1 ⊗ u`. -/
def unitBC (u : C.A01ˣ) : (C.baseChange S).A01ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : C.A01 →ₐ[R] S ⊗[R] C.A01).toMonoidHom u

lemma unitBC_val (u : C.A01ˣ) : (C.unitBC S u).val = ((1 : S) ⊗ₜ[R] (u : C.A01) : S ⊗[R] C.A01) :=
  rfl

end ArithCoh.Deligne.P1Cover
