import FaltingsImageInsertionDensity
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiltration
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! PRIVATE SOURCE ONLY / UNCOMPILED.
The finite cancellation needed for the two ORIGINAL adjunction rows.  This
file introduces no geometric pairing or determinant-line map.  In particular
its row squares are ordinary adjoint arrow equations, not an isometry or a
hypothesis equating the desired determinant.  The actual geometric caller
must supply them from the original S6/cone readback.
-/
noncomputable section
set_option autoImplicit false
open Module ArithCoh.FiniteHermitian ArithCoh.DRR.InsertionMaps
open ArithCoh.SerreLambda ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct BigOperators Matrix
namespace ArithCoh.Faltings.RiemannRochConstruction

section PairingCoordinates
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rows are the first argument of the actual bilinear pairing. -/
def originalPairingMatrix (P : X →ₗ[ℂ] Module.Dual ℂ Y)
    (x : Basis ι ℂ X) (y : Basis ι ℂ Y) : Matrix ι ι ℂ :=
  fun i j => P (x i) (y j)

/-- Literal bilinear change of both retained frames. -/
theorem originalPairingMatrix_change
    (P : X →ₗ[ℂ] Module.Dual ℂ Y)
    (x x' : Basis ι ℂ X) (y y' : Basis ι ℂ Y) :
    originalPairingMatrix P x' y' =
      (x.toMatrix x')ᵀ * originalPairingMatrix P x y * y.toMatrix y' := by
  ext i j
  conv_lhs => rw [originalPairingMatrix, ← x.sum_repr (x' i), ← y.sum_repr (y' j)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply,
    originalPairingMatrix]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

/-- Determinant form, with BOTH original basis-change scalars retained. -/
theorem originalPairingMatrix_change_norm
    (P : X →ₗ[ℂ] Module.Dual ℂ Y)
    (x x' : Basis ι ℂ X) (y y' : Basis ι ℂ Y) :
    ‖(originalPairingMatrix P x' y').det‖ =
      ‖x.det x'‖ * ‖(originalPairingMatrix P x y).det‖ * ‖y.det y'‖ := by
  rw [originalPairingMatrix_change, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, norm_mul, norm_mul, Basis.det_apply, Basis.det_apply]

end PairingCoordinates

/-- Independent row/column permutations can change only a sign, including
when their purpose is the reversal of the two dual image blocks. -/
theorem originalComplexMatrix_norm_det_reindex
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e f : ι ≃ κ) (M : Matrix ι ι ℂ) :
    ‖(M.reindex e f).det‖ = ‖M.det‖ := by
  rw [Matrix.det_reindex, norm_mul]
  have hs : ‖(((Equiv.Perm.sign (f.trans e.symm) : ℤˣ) : ℤ) : ℂ)‖ = 1 := by
    obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign (f.trans e.symm))
    · rw [h]; simp
    · rw [h]; simp
  rw [hs, one_mul]

section DualRow
variable {A B C A' B' C' : Type*}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup A'] [Module ℂ A']
  [AddCommGroup B'] [Module ℂ B'] [AddCommGroup C'] [Module ℂ C']
  (E : ExactRow ℂ A B C) (F : ExactRow ℂ C' B' A')
  (PA : A' →ₗ[ℂ] Module.Dual ℂ A)
  (PB : B' →ₗ[ℂ] Module.Dual ℂ B)
  (PC : C' →ₗ[ℂ] Module.Dual ℂ C)
  (εA εC : ℕ)
  (hi : ∀ y a, PB y (E.i a) = (-1 : ℂ)^εA * PA (F.q y) a)
  (hq : ∀ c b, PB (F.i c) b = (-1 : ℂ)^εC * PC c (E.q b))
  {m n : ℕ} (a : Basis (Fin m) ℂ A) (c : Basis (Fin n) ℂ C)
  (a' : Basis (Fin m) ℂ A') (c' : Basis (Fin n) ℂ C')
  (s : E.Section) (t : F.Section)

/-- Both original splitting maps, with only the dual block order reversed.
The unrestricted upper-right block is retained, rather than assumed zero. -/
def originalDualRowAdaptedMatrix :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  fun i j => PB
    ((F.split t) (match i with | .inl k => (0, a' k) | .inr k => (c' k, 0)))
    ((E.split s) (match j with | .inl k => (a k, 0) | .inr k => (0, c k)))

include hi hq in
/-- The actual adjoint squares give this block matrix entry by entry.
This also records any sign forced by the original connecting convention. -/
theorem originalDualRowAdaptedMatrix_blocks :
    originalDualRowAdaptedMatrix E F PB a c a' c' s t =
      Matrix.fromBlocks
        ((-1 : ℂ)^εA • originalPairingMatrix PA a' a)
        (fun i j => PB (t.1 (a' i)) (s.1 (c j)))
        0 ((-1 : ℂ)^εC • originalPairingMatrix PC c' c) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [originalDualRowAdaptedMatrix, ExactRow.split_apply,
      map_zero, zero_add, add_zero, Matrix.fromBlocks_apply₁₁,
      Matrix.smul_apply, smul_eq_mul, originalPairingMatrix]
    rw [hi]
    have ht : F.q (t.1 (a' i)) = a' i := LinearMap.congr_fun t.2 (a' i)
    rw [ht]
  · simp only [originalDualRowAdaptedMatrix, ExactRow.split_apply,
      map_zero, zero_add, add_zero, Matrix.fromBlocks_apply₁₂]
  · simp only [originalDualRowAdaptedMatrix, ExactRow.split_apply,
      map_zero, zero_add, add_zero, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    rw [hq]
    have hz : E.q (E.i (a j)) = 0 := (E.exact _).2 ⟨a j, rfl⟩
    rw [hz, map_zero, mul_zero]
  · simp only [originalDualRowAdaptedMatrix, ExactRow.split_apply,
      map_zero, zero_add, add_zero, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, smul_eq_mul, originalPairingMatrix]
    rw [hq]
    have hs : E.q (s.1 (c j)) = c j := LinearMap.congr_fun s.2 (c j)
    rw [hs]

include hi hq in
/-- Finite dual-row determinant cancellation.  It uses no positivity or
metric assumption.  All cone signs have norm one; no rank parity is assumed. -/
theorem originalDualRowAdaptedMatrix_det_norm :
    ‖(originalDualRowAdaptedMatrix E F PB a c a' c' s t).det‖ =
      ‖(originalPairingMatrix PA a' a).det‖ *
      ‖(originalPairingMatrix PC c' c).det‖ := by
  rw [originalDualRowAdaptedMatrix_blocks E F PA PB PC εA εC hi hq,
    Matrix.det_fromBlocks_zero₂₁, norm_mul,
    Matrix.det_smul, Matrix.det_smul, norm_mul, norm_mul]
  simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul]


/-- The same original adapted bases, expressed with a common sum index.
Only the dual order is reversed; arbitrary retained target bases are allowed. -/
def originalDualRowPrimalAdaptedBasis : Basis (Fin m ⊕ Fin n) ℂ B :=
  (a.prod c).map (E.split s)

def originalDualRowReversedAdaptedBasis : Basis (Fin m ⊕ Fin n) ℂ B' :=
  (a'.prod c').map ((LinearEquiv.prodComm ℂ A' C').trans (F.split t))

include hi hq in
/-- The finite row formula in arbitrary retained frames. These two determinant
factors are the original row-splitting scalars. A later Fin reindex changes
neither their norm nor the pairing determinant norm. -/
theorem originalDualRowPairing_determinants
    (b : Basis (Fin m ⊕ Fin n) ℂ B) (b' : Basis (Fin m ⊕ Fin n) ℂ B') :
    ‖(originalPairingMatrix PB b' b).det‖ *
      ‖b.det (originalDualRowPrimalAdaptedBasis E a c s)‖ *
      ‖b'.det (originalDualRowReversedAdaptedBasis F a' c' t)‖ =
      ‖(originalPairingMatrix PA a' a).det‖ *
      ‖(originalPairingMatrix PC c' c).det‖ := by
  have he : originalPairingMatrix PB
      (originalDualRowReversedAdaptedBasis F a' c' t)
      (originalDualRowPrimalAdaptedBasis E a c s) =
      originalDualRowAdaptedMatrix E F PB a c a' c' s t := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [originalPairingMatrix, originalDualRowPrimalAdaptedBasis,
        originalDualRowReversedAdaptedBasis, Basis.map_apply, Basis.prod_apply,
        LinearEquiv.trans_apply, LinearEquiv.prodComm_apply,
        originalDualRowAdaptedMatrix, LinearMap.inl_apply, LinearMap.inr_apply,
        Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Prod.swap_prod_mk]
  have hc := originalPairingMatrix_change_norm PB b'
    (originalDualRowReversedAdaptedBasis F a' c' t) b
    (originalDualRowPrimalAdaptedBasis E a c s)
  rw [he, originalDualRowAdaptedMatrix_det_norm E F PA PB PC εA εC hi hq] at hc
  calc
    _ = ‖b'.det (originalDualRowReversedAdaptedBasis F a' c' t)‖ *
        ‖(originalPairingMatrix PB b' b).det‖ *
        ‖b.det (originalDualRowPrimalAdaptedBasis E a c s)‖ := by ring
    _ = _ := hc.symm

end DualRow

section OriginalImageRowScalar
variable {A B C : Type*}
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
  (E : ExactRow ℂ A B C)
  (a : Basis (Fin (Module.finrank ℂ A)) ℂ A)
  (b : Basis (Fin (Module.finrank ℂ B)) ℂ B)
  (c : Basis (Fin (Module.finrank ℂ C)) ℂ C)
  (s : E.Section)

private def originalImageRowAdaptedBasis : Basis (Fin (Module.finrank ℂ B)) ℂ B :=
  let ab := (orderedSumBasis a c).map (E.split s)
  ab.reindex (finCongr (basisLength_eq_finrank ab))

/-- The scalar to which the paired block formula is applied is precisely the
EXISTING imageRowDeterminantScalar, not a new determinant convention. -/
theorem originalImageRowScalar_eq_adapted :
    imageRowDeterminantScalar E a b c =
      b.det (originalImageRowAdaptedBasis E a c s) := by
  let ab := (orderedSumBasis a c).map (E.split s)
  have ht : rowExterior E (detVector a ⊗ₜ[ℂ] detVector c) =
      topDetVector (originalImageRowAdaptedBasis E a c s) := by
    have hr := rowExterior_topDetVector E a c s
    rw [topDetVector_finrank, topDetVector_finrank] at hr
    rw [hr]
    exact (topDetVector_reindex_finCongr ab (basisLength_eq_finrank ab)).symm
  have hc : topDetVector (originalImageRowAdaptedBasis E a c s) =
      b.det (originalImageRowAdaptedBasis E a c s) • detVector b := by
    rw [topDetVector_finrank]
    exact detVector_change b (originalImageRowAdaptedBasis E a c s)
  rw [imageRowDeterminantScalar, ht, hc, map_smul,
    detCoordinate_detVector, smul_eq_mul, mul_one]

end OriginalImageRowScalar

/-- The three ORIGINAL image rows paired with the reverse three rows.
The h0/hQ/h1 inputs are precisely the three preceding finite block determinant
calculations, not a global determinant compatibility premise.  This small
field calculation is the cancellation used after imageFiveTermInsertion_basis.
Its numerator/denominator orientation retains both Serre H0/H1 blocks. -/
theorem originalAdjunctionThreeImageRows_cancel
    (a b c a' b' c' A0 B0 Q A1 B1 U V : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ha' : a' ≠ 0) (hb' : b' ≠ 0) (hc' : c' ≠ 0)
    (hA0 : A0 ≠ 0) (hB0 : B0 ≠ 0)
    (hA1 : A1 ≠ 0) (hB1 : B1 ≠ 0)
    (h0 : B0 * a * c' = A0 * U)
    (hQ : Q * b * b' = U * V)
    (h1 : A1 * c * a' = V * B1) :
    (a * c / b) * (B0 / B1) * (a' * c' / b') / (A0 / A1) = Q := by
  have hprod :
      (B0 * a * c') * (A1 * c * a') =
        A0 * (Q * b * b') * B1 := by
    rw [h0, h1, hQ]
    ring
  field_simp [hb, hb', hA0, hB1, hA1]
  convert hprod using 1 <;> ring

end ArithCoh.Faltings.RiemannRochConstruction
