import FaltingsRROriginalSerrePairedBlock
import FaltingsOriginalInsertionContraction
import Mathlib.LinearAlgebra.Dual.Basis

/-! SOURCE ONLY / UNCOMPILED. Apply the paired block calculation to the
original harmonic-first adapted bases. The only input equation is the
actual negative-transpose chain adjoint equation. The two zero blocks,
image-block equation, and required determinant nonvanishing are proved here.
The auxiliary cochain inner products select the existing decompositions;
none is used as a geometric line metric. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open Module ArithCoh.FiniteHermitian
open scoped Classical BigOperators
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem originalPairingMatrix_det_ne_zero
    {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {n : ℕ}
    (e : X ≃ₗ[ℂ] Module.Dual ℂ Y)
    (x : Basis (Fin n) ℂ X) (y : Basis (Fin n) ℂ Y) :
    (originalPairingMatrix e.toLinearMap x y).det ≠ 0 := by
  have hm : originalPairingMatrix e.toLinearMap x y =
      (LinearMap.toMatrix x y.dualBasis e.toLinearMap).transpose := by
    ext i j
    simp only [originalPairingMatrix, Matrix.transpose_apply,
      LinearMap.toMatrix_apply, Basis.dualBasis_repr, LinearEquiv.coe_coe]
  rw [hm, Matrix.det_transpose]
  exact (LinearEquiv.isUnit_det e x y.dualBasis).ne_zero

variable {V0 V1 D0 D1 : Type*}
  [NormedAddCommGroup V0] [InnerProductSpace ℂ V0] [FiniteDimensional ℂ V0]
  [NormedAddCommGroup V1] [InnerProductSpace ℂ V1] [FiniteDimensional ℂ V1]
  [NormedAddCommGroup D0] [InnerProductSpace ℂ D0] [FiniteDimensional ℂ D0]
  [NormedAddCommGroup D1] [InnerProductSpace ℂ D1] [FiniteDimensional ℂ D1]
  (dP : V0 →ₗ[ℂ] V1) (dD : D0 →ₗ[ℂ] D1)
  (e0 : D0 ≃ₗ[ℂ] Module.Dual ℂ V1)
  (e1 : D1 ≃ₗ[ℂ] Module.Dual ℂ V0)
  (hadj : ∀ φ x, e1 (dD φ) x = -e0 φ (dP x))
  {p q r : ℕ}
  (pH0 : Basis (Fin p) ℂ (H0 dP)) (pH1 : Basis (Fin q) ℂ (H1 dP))
  (pA : Basis (Fin r) ℂ (A dP)) (pB : Basis (Fin r) ℂ (B dP))
  (dH0 : Basis (Fin q) ℂ (H0 dD)) (dH1 : Basis (Fin p) ℂ (H1 dD))
  (dA0 : Basis (Fin r) ℂ (A dD)) (dB : Basis (Fin r) ℂ (B dD))

local notation "p0" => originalInsertionAdaptedBasis0 dP pH0 pA
local notation "p1" => originalInsertionAdaptedBasis1 dP pH1 pB
local notation "d0" => originalInsertionAdaptedBasis0 dD dH0 dA0
local notation "d1" => originalInsertionAdaptedBasis1 dD dH1 dB

def originalSerreHarmonicPair0 : Matrix (Fin p) (Fin p) ℂ :=
  fun i j => e1 (dH1 i) (pH0 j)
def originalSerreHarmonicPair1 : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => e0 (dH0 i) (pH1 j)
def originalSerreImagePair0 : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => e1 (dB i) (pA j)
def originalSerreImagePair1 : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => e0 (dA0 i) (pB j)

include hadj in
private theorem originalSerreKernel_boundary (φ : H0 dD) (b : B dP) :
    e0 φ b = 0 := by
  obtain ⟨x, hx⟩ := b.property
  have hh := hadj (φ : D0) x
  rw [φ.property, map_zero, LinearMap.zero_apply] at hh
  have hz : e0 φ (dP x) = 0 := neg_eq_zero.mp hh.symm
  simpa only [hx] using hz

include hadj in
private theorem originalSerreBoundary_kernel (b : B dD) (x : H0 dP) :
    e1 b x = 0 := by
  obtain ⟨φ, hφ⟩ := b.property
  rw [← hφ, hadj, x.property, map_zero, neg_zero]

private theorem originalAdapted0_left
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (d : V →ₗ[ℂ] W) {a b : ℕ}
    (h : Basis (Fin a) ℂ (H0 d)) (k : Basis (Fin b) ℂ (A d)) (i : Fin a) :
    originalInsertionAdaptedBasis0 d h k (Fin.castAdd b i) = (h i : V) := by
  simp only [originalInsertionAdaptedBasis0, Basis.map_apply, orderedSumBasis_castAdd]
  change (h i : V) + 0 = (h i : V)
  exact add_zero _
private theorem originalAdapted0_right
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (d : V →ₗ[ℂ] W) {a b : ℕ}
    (h : Basis (Fin a) ℂ (H0 d)) (k : Basis (Fin b) ℂ (A d)) (i : Fin b) :
    originalInsertionAdaptedBasis0 d h k (Fin.natAdd a i) = (k i : V) := by
  simp only [originalInsertionAdaptedBasis0, Basis.map_apply, orderedSumBasis_natAdd]
  change 0 + (k i : V) = (k i : V)
  exact zero_add _
private theorem originalAdapted1_left
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (d : V →ₗ[ℂ] W) {a b : ℕ}
    (h : Basis (Fin a) ℂ (H1 d)) (k : Basis (Fin b) ℂ (B d)) (i : Fin a) :
    originalInsertionAdaptedBasis1 d h k (Fin.castAdd b i) = (h i : W) := by
  simp only [originalInsertionAdaptedBasis1, Basis.map_apply, orderedSumBasis_castAdd]
  change 0 + (h i : W) = (h i : W)
  exact zero_add _
private theorem originalAdapted1_right
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (d : V →ₗ[ℂ] W) {a b : ℕ}
    (h : Basis (Fin a) ℂ (H1 d)) (k : Basis (Fin b) ℂ (B d)) (i : Fin b) :
    originalInsertionAdaptedBasis1 d h k (Fin.natAdd a i) = (k i : W) := by
  simp only [originalInsertionAdaptedBasis1, Basis.map_apply, orderedSumBasis_natAdd]
  change (k i : W) + 0 = (k i : W)
  exact add_zero _

include hadj in
/-- Exact degree-one cochain pairing, harmonic and boundary order retained. -/
theorem originalSerreAdaptedPair1_blocks :
    (originalPairingMatrix e1.toLinearMap d1 p0).reindex
      finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks (originalSerreHarmonicPair0 dP dD e1 pH0 dH1)
        (fun i j => e1 (dH1 i) (pA j)) 0
        (originalSerreImagePair0 dP dD e1 pA dB) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      originalPairingMatrix, originalAdapted0_left, originalAdapted0_right,
      originalAdapted1_left, originalAdapted1_right,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      originalSerreHarmonicPair0, originalSerreImagePair0, LinearEquiv.coe_coe]
  exact originalSerreBoundary_kernel dP dD e0 e1 hadj (dB i) (pH0 j)

include hadj in
/-- Exact degree-zero pairing. The kernel/boundary block vanishes by the
negative-transpose identity, not an orthogonality assumption. -/
theorem originalSerreAdaptedPair0_blocks :
    (originalPairingMatrix e0.toLinearMap d0 p1).reindex
      finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks (originalSerreHarmonicPair1 dP dD e0 pH1 dH0)
        0 (fun i j => e0 (dA0 i) (pH1 j))
        (originalSerreImagePair1 dP dD e0 pB dA0) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      originalPairingMatrix, originalAdapted0_left, originalAdapted0_right,
      originalAdapted1_left, originalAdapted1_right,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      originalSerreHarmonicPair1, originalSerreImagePair1, LinearEquiv.coe_coe]
  exact originalSerreKernel_boundary dP dD e0 e1 hadj (dH0 i) (pB j)

include hadj in
/-- Literal coefficientwise expansion of the negative-transpose equation. -/
theorem originalSerreImagePair_chain :
    (LinearMap.toMatrix dA0 dB (dA dD).toLinearMap).transpose *
        originalSerreImagePair0 dP dD e1 pA dB =
      -(originalSerreImagePair1 dP dD e0 pB dA0 *
        LinearMap.toMatrix pA pB (dA dP).toLinearMap) := by
  ext i j
  have hD := congrArg (fun b : B dD => e1 (b : D1) (pA j : V0))
    (dB.sum_repr (dA dD (dA0 i)))
  have hP := congrArg (fun b : B dP => e0 (dA0 i : D0) (b : V1))
    (pB.sum_repr (dA dP (pA j)))
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at hD hP
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply, originalSerreImagePair0,
    originalSerreImagePair1, LinearEquiv.coe_coe]
  rw [hD]
  have hP' : (∑ k, e0 (dA0 i) (pB k) * pB.repr (dA dP (pA j)) k) =
      e0 (dA0 i) (dP (pA j)) := by
    convert hP using 1
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hP']
  exact hadj _ _

include hadj in
/-- The original adapted cochain ratio reduces to the actual H0/H1 pairing
ratio. The required two block determinants are proved nonzero from e0. -/
theorem originalSerreAdaptedPairing_cancel :
    ‖(originalPairingMatrix e1.toLinearMap d1 p0).det‖ /
        ‖(originalPairingMatrix e0.toLinearMap d0 p1).det‖ *
      ‖(LinearMap.toMatrix dA0 dB (dA dD).toLinearMap).det‖ /
        ‖(LinearMap.toMatrix pA pB (dA dP).toLinearMap).det‖ =
      ‖(originalSerreHarmonicPair0 dP dD e1 pH0 dH1).det‖ /
        ‖(originalSerreHarmonicPair1 dP dD e0 pH1 dH0).det‖ := by
  have hb0 := originalSerreAdaptedPair0_blocks dP dD e0 e1 hadj
    pH1 pB dH0 dA0
  have hb1 := originalSerreAdaptedPair1_blocks dP dD e0 e1 hadj
    pH0 pA dH1 dB
  have hn := originalPairingMatrix_det_ne_zero e0 d0 p1
  have hn' :
      (originalSerreHarmonicPair1 dP dD e0 pH1 dH0).det *
        (originalSerreImagePair1 dP dD e0 pB dA0).det ≠ 0 := by
    rw [← Matrix.det_fromBlocks_zero₁₂
      (originalSerreHarmonicPair1 dP dD e0 pH1 dH0)
      (fun i j => e0 (dA0 i) (pH1 j))
      (originalSerreImagePair1 dP dD e0 pB dA0), ← hb0, Matrix.det_reindex_self]
    exact hn
  have hP1 := (mul_ne_zero_iff.mp hn').1
  have hZ1 := (mul_ne_zero_iff.mp hn').2
  have hd := (LinearEquiv.isUnit_det (dA dP) pA pB).ne_zero
  have hh := originalSerrePairedBlock_cancel
    (originalSerreHarmonicPair0 dP dD e1 pH0 dH1)
    (originalSerreHarmonicPair1 dP dD e0 pH1 dH0)
    (originalSerreImagePair0 dP dD e1 pA dB)
    (originalSerreImagePair1 dP dD e0 pB dA0)
    (LinearMap.toMatrix dA0 dB (dA dD).toLinearMap)
    (LinearMap.toMatrix pA pB (dA dP).toLinearMap)
    (fun i j => e1 (dH1 i) (pA j)) (fun i j => e0 (dA0 i) (pH1 j))
    hP1 hZ1 hd (originalSerreImagePair_chain dP dD e0 e1 hadj pA pB dA0 dB)
  rw [← hb1, ← hb0, Matrix.det_reindex_self, Matrix.det_reindex_self] at hh
  exact hh

end ArithCoh.Faltings.RiemannRochConstruction
