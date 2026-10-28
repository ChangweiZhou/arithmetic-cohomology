import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Finite residue duality, part 1: the diagonal element Δ and the easy inclusion

Pure commutative algebra, independent of the arithmetic surface.

* `traceContract_eq`: for a finite free algebra `L/K` and `w ∈ L ⊗[K] L` annihilated by the
  diagonal ideal (`w * (y ⊗ 1) = w * (1 ⊗ y)`), contracting the left factor with the trace
  `x ↦ Tr(c * x)` gives `c * μ(w)`.
* `exists_diffMatrix`: for polynomials `f i ∈ A[X]`, a matrix `Δ` over `A[X] ⊗ A[X]` with
  `1 ⊗ f_i - f_i ⊗ 1 = Σ_j Δ_ij (1 ⊗ X_j - X_j ⊗ 1)` and `μ(Δ_ij) = ∂f_i/∂X_j`.
* `diagonalElement_*`: for any algebra `C` receiving `A[X]/(f)`, the image `δ` of `det Δ` in
  `C ⊗ C` is killed by the diagonal ideal and `μ(δ) = J` (the Jacobian determinant).
* `mul_jacobian_mem_span`: the easy half of Tate's duality, `J · B^∨ ⊆ B`, in a form that
  also works for localized (non-finite) chart presentations.
-/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Module

namespace ArithCoh.Faltings.ResidueDuality

section TraceContraction

variable (K L : Type*) [CommRing K] [CommRing L] [Algebra K L]

/-- `a ⊗ d ↦ Tr(c * a) • d`. -/
def traceContract (c : L) : L ⊗[K] L →ₗ[K] L :=
  TensorProduct.lift ((LinearMap.lsmul K L).compl₁₂
    ((Algebra.trace K L).comp (LinearMap.mulLeft K c)) LinearMap.id)

variable {K L}

@[simp] theorem traceContract_tmul (c a d : L) :
    traceContract K L c (a ⊗ₜ d) = Algebra.trace K L (c * a) • d := rfl

/-- Coordinate contraction `a ⊗ d ↦ coord_i(a) • d`. -/
private def coordContract {ι : Type*} (b : Basis ι K L) (i : ι) : L ⊗[K] L →ₗ[K] L :=
  TensorProduct.lift ((LinearMap.lsmul K L).compl₁₂ (b.coord i) LinearMap.id)

private theorem coordContract_tmul {ι : Type*} (b : Basis ι K L) (i : ι) (a d : L) :
    coordContract b i (a ⊗ₜ d) = b.coord i a • d := rfl

private theorem coordContract_mul_right {ι : Type*} (b : Basis ι K L) (i : ι)
    (w : L ⊗[K] L) (y : L) :
    coordContract b i (w * ((1 : L) ⊗ₜ y)) = coordContract b i w * y := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a d =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, coordContract_tmul, coordContract_tmul,
      smul_mul_assoc]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]

private theorem sum_coordContract_mul {ι : Type*} [Fintype ι] (b : Basis ι K L)
    (w : L ⊗[K] L) :
    ∑ i, coordContract b i w * b i = Algebra.TensorProduct.lmul' K w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a d =>
    simp only [coordContract_tmul, Algebra.TensorProduct.lmul'_apply_tmul, smul_mul_assoc]
    conv_rhs => rw [← b.sum_repr a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.coord_apply, mul_smul_comm]
  | add x y hx hy => simp only [map_add, add_mul, Finset.sum_add_distrib, hx, hy]

private theorem traceContract_one_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι K L) (w : L ⊗[K] L) :
    traceContract K L 1 w = ∑ i, coordContract b i (w * (b i ⊗ₜ (1 : L))) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a d =>
    simp only [traceContract_tmul, one_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      coordContract_tmul, Basis.coord_apply]
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  | add x y hx hy => simp only [map_add, add_mul, Finset.sum_add_distrib, hx, hy]

variable [Module.Free K L] [Module.Finite K L]

/-- **Trace contraction of a diagonal-annihilated tensor.** If `w` commutes the two factors
(`w * (y ⊗ 1) = w * (1 ⊗ y)` for all `y`), then `Σ Tr(c a_k) d_k = c · Σ a_k d_k`. -/
theorem traceContract_eq (w : L ⊗[K] L)
    (hw : ∀ y : L, w * (y ⊗ₜ (1 : L)) = w * ((1 : L) ⊗ₜ y)) (c : L) :
    traceContract K L c w = c * Algebra.TensorProduct.lmul' K w := by
  classical
  let b := Module.Free.chooseBasis K L
  have h1 : ∀ w' : L ⊗[K] L, (∀ y : L, w' * (y ⊗ₜ (1 : L)) = w' * ((1 : L) ⊗ₜ y)) →
      traceContract K L 1 w' = Algebra.TensorProduct.lmul' K w' := by
    intro w' hw'
    rw [traceContract_one_eq_sum b, ← sum_coordContract_mul b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw', coordContract_mul_right]
  have hc : traceContract K L c w = traceContract K L 1 (w * (c ⊗ₜ (1 : L))) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, traceContract_tmul, traceContract_tmul,
        one_mul, mul_comm]
    | add x y hx hy => rw [map_add, hx, hy, add_mul, map_add]
  rw [hc, h1]
  · rw [map_mul, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, mul_comm]
  · intro y
    rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, ← mul_one c,
      ← Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc, hw y, mul_assoc, mul_one,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

end TraceContraction

section DiagonalCommuting

variable {R C : Type*} [CommRing R] [CommRing C] [Algebra R C]

/-- Elements `y` with `z * (1 ⊗ y) = z * (y ⊗ 1)` form a subalgebra. -/
def commutingSubalgebra (z : C ⊗[R] C) : Subalgebra R C where
  carrier := {y | z * ((1 : C) ⊗ₜ y) = z * (y ⊗ₜ (1 : C))}
  mul_mem' {y y'} hy hy' := by
    change z * ((1 : C) ⊗ₜ (y * y')) = z * ((y * y') ⊗ₜ (1 : C))
    have e1 : ((1 : C) ⊗ₜ[R] (y * y')) = ((1 : C) ⊗ₜ y) * ((1 : C) ⊗ₜ y') := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have e2 : ((y * y') ⊗ₜ[R] (1 : C)) = (y ⊗ₜ (1 : C)) * (y' ⊗ₜ (1 : C)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [e1, e2, ← mul_assoc, hy, mul_assoc, mul_comm (y ⊗ₜ[R] (1 : C)), ← mul_assoc, hy',
      mul_assoc, mul_comm (y' ⊗ₜ[R] (1 : C))]
  add_mem' {y y'} hy hy' := by
    change z * ((1 : C) ⊗ₜ (y + y')) = z * ((y + y') ⊗ₜ (1 : C))
    have hy0 : z * ((1 : C) ⊗ₜ y) = z * (y ⊗ₜ (1 : C)) := hy
    have hy1 : z * ((1 : C) ⊗ₜ y') = z * (y' ⊗ₜ (1 : C)) := hy'
    rw [TensorProduct.tmul_add, TensorProduct.add_tmul, mul_add, mul_add, hy0, hy1]
  algebraMap_mem' r := by
    change z * ((1 : C) ⊗ₜ algebraMap R C r) = z * (algebraMap R C r ⊗ₜ (1 : C))
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

theorem mem_commutingSubalgebra {z : C ⊗[R] C} {y : C} :
    y ∈ commutingSubalgebra z ↔ z * ((1 : C) ⊗ₜ y) = z * (y ⊗ₜ (1 : C)) := Iff.rfl

/-- Over a field, the commuting subalgebra is closed under inverses. -/
theorem inv_mem_commutingSubalgebra {L : Type*} [Field L] [Algebra R L] {z : L ⊗[R] L}
    {y : L} (hy : y ∈ commutingSubalgebra z) : y⁻¹ ∈ commutingSubalgebra z := by
  by_cases h0 : y = 0
  · rw [h0, inv_zero]; exact zero_mem _
  rw [mem_commutingSubalgebra] at hy ⊢
  have hu : ((1 : L) ⊗ₜ[R] y) * ((1 : L) ⊗ₜ y⁻¹) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ h0,
      Algebra.TensorProduct.one_def]
  have hv : (y ⊗ₜ[R] (1 : L)) * (y⁻¹ ⊗ₜ (1 : L)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv_cancel₀ h0,
      Algebra.TensorProduct.one_def]
  calc z * ((1 : L) ⊗ₜ y⁻¹)
      = z * ((y ⊗ₜ (1 : L)) * (y⁻¹ ⊗ₜ (1 : L))) * ((1 : L) ⊗ₜ y⁻¹) := by rw [hv, mul_one]
    _ = (z * ((1 : L) ⊗ₜ y)) * ((y⁻¹ ⊗ₜ (1 : L)) * ((1 : L) ⊗ₜ y⁻¹)) := by
        rw [← hy]; ring
    _ = z * (y⁻¹ ⊗ₜ (1 : L)) := by
        rw [mul_assoc, ← mul_assoc ((1 : L) ⊗ₜ[R] y), mul_comm ((1 : L) ⊗ₜ[R] y),
          mul_assoc, hu, mul_one]

/-- The commuting elements of a field form an intermediate field. -/
def commutingField {L : Type*} [Field L] [Algebra R L] (z : L ⊗[R] L) :
    IntermediateField R L :=
  (commutingSubalgebra z).toIntermediateField fun _ hy => inv_mem_commutingSubalgebra hy

end DiagonalCommuting

section Delta

variable {A : Type*} [CommRing A] {σ : Type*}

local notation "P" => MvPolynomial σ A

/-- The diagonal ideal of `A[X] ⊗ A[X]` is generated by the `1 ⊗ X_j - X_j ⊗ 1`. -/
theorem exists_diff_coeffs [Fintype σ] [DecidableEq σ] (p : P) :
    ∃ Δ : σ → P ⊗[A] P, (1 : P) ⊗ₜ p - p ⊗ₜ (1 : P) =
      ∑ j, Δ j * ((1 : P) ⊗ₜ MvPolynomial.X j - MvPolynomial.X j ⊗ₜ (1 : P)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', sub_self]
  | add p q hp hq =>
    obtain ⟨Δp, hp⟩ := hp
    obtain ⟨Δq, hq⟩ := hq
    refine ⟨Δp + Δq, ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← hp, ← hq,
      TensorProduct.tmul_add, TensorProduct.add_tmul]
    abel
  | mul_X p i hp =>
    obtain ⟨Δ, hΔ⟩ := hp
    refine ⟨fun j => Δ j * (MvPolynomial.X i ⊗ₜ (1 : P)) +
      if j = i then (1 : P) ⊗ₜ p else 0, ?_⟩
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    have e : ∑ j, Δ j * (MvPolynomial.X i ⊗ₜ[A] (1 : P)) *
        ((1 : P) ⊗ₜ MvPolynomial.X j - MvPolynomial.X j ⊗ₜ (1 : P)) =
        ((1 : P) ⊗ₜ p - p ⊗ₜ (1 : P)) * (MvPolynomial.X i ⊗ₜ (1 : P)) := by
      rw [hΔ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    simp only [sub_mul, mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [mul_comm (MvPolynomial.X i) p]
    abel

/-- The diagonal value of a difference coefficient is the partial derivative. -/
theorem lmul'_diff_coeff [Fintype σ] [DecidableEq σ] (p : P) (Δ : σ → P ⊗[A] P)
    (h : (1 : P) ⊗ₜ p - p ⊗ₜ (1 : P) =
      ∑ j, Δ j * ((1 : P) ⊗ₜ MvPolynomial.X j - MvPolynomial.X j ⊗ₜ (1 : P))) (k : σ) :
    Algebra.TensorProduct.lmul' A (Δ k) = MvPolynomial.pderiv k p := by
  have h' := congrArg (MvPolynomial.pderiv k : Derivation A P P).tensorProductTo h
  rw [map_sub, Derivation.tensorProductTo_tmul, Derivation.tensorProductTo_tmul,
    Derivation.map_one_eq_zero, smul_zero, sub_zero, one_smul, map_sum] at h'
  rw [h']
  have hw (j : σ) : Algebra.TensorProduct.lmul' A
      ((1 : P) ⊗ₜ[A] MvPolynomial.X j - MvPolynomial.X j ⊗ₜ[A] (1 : P)) = 0 := by
    rw [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
      one_mul, mul_one, sub_self]
  simp only [Derivation.tensorProductTo_mul, hw, zero_smul, add_zero, map_sub,
    Derivation.tensorProductTo_tmul, Derivation.map_one_eq_zero, smul_zero, sub_zero, one_smul,
    MvPolynomial.pderiv_X]
  simp only [Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Jacobian matrix `∂f_i/∂X_j`. -/
def jacobianMatrix (f : ι → P) (e : ι ≃ σ) : Matrix ι ι P :=
  Matrix.of fun i j => MvPolynomial.pderiv (e j) (f i)

/-- A difference-quotient matrix for a square system of polynomials. -/
theorem exists_diffMatrix [Fintype σ] [DecidableEq σ] (f : ι → P) (e : ι ≃ σ) :
    ∃ Δ : Matrix ι ι (P ⊗[A] P),
      (∀ i, (1 : P) ⊗ₜ f i - f i ⊗ₜ (1 : P) = ∑ j, Δ i j *
        ((1 : P) ⊗ₜ MvPolynomial.X (e j) - MvPolynomial.X (e j) ⊗ₜ (1 : P))) ∧
      Δ.map (Algebra.TensorProduct.lmul' A) = jacobianMatrix f e := by
  choose Δ hΔ using fun i => exists_diff_coeffs (A := A) (σ := σ) (f i)
  refine ⟨Matrix.of fun i j => Δ i (e j), fun i => ?_, ?_⟩
  · rw [hΔ i]
    exact (Fintype.sum_equiv e _ _ fun j => rfl).symm
  · ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, jacobianMatrix]
    exact lmul'_diff_coeff (f i) (Δ i) (hΔ i) (e j)

variable {C : Type*} [CommRing C] [Algebra A C]

/-- The diagonal element in `C ⊗ C` of a presentation `φ : A[X] → C` killing `f`. -/
def diagonalElement (Δ : Matrix ι ι (P ⊗[A] P)) (φ : P →ₐ[A] C) : C ⊗[A] C :=
  Algebra.TensorProduct.map φ φ Δ.det

theorem lmul'_diagonalElement (f : ι → P) (e : ι ≃ σ) (Δ : Matrix ι ι (P ⊗[A] P))
    (hΔ : Δ.map (Algebra.TensorProduct.lmul' A) = jacobianMatrix f e) (φ : P →ₐ[A] C) :
    Algebra.TensorProduct.lmul' A (diagonalElement Δ φ) = φ (jacobianMatrix f e).det := by
  have hcomp : ((Algebra.TensorProduct.lmul' A).comp (Algebra.TensorProduct.map φ φ) :
      P ⊗[A] P →ₐ[A] C) = φ.comp (Algebra.TensorProduct.lmul' A) := by
    ext x <;> simp
  unfold diagonalElement
  rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply, ← hΔ]
  rw [RingHom.map_det (Algebra.TensorProduct.lmul' A).toRingHom Δ]
  rfl

/-- The diagonal element is killed by `1 ⊗ x_j - x_j ⊗ 1`. -/
theorem diagonalElement_mul_generator [Fintype σ] [DecidableEq σ] (f : ι → P) (e : ι ≃ σ)
    (Δ : Matrix ι ι (P ⊗[A] P))
    (hΔ : ∀ i, (1 : P) ⊗ₜ f i - f i ⊗ₜ (1 : P) = ∑ j, Δ i j *
        ((1 : P) ⊗ₜ MvPolynomial.X (e j) - MvPolynomial.X (e j) ⊗ₜ (1 : P)))
    (φ : P →ₐ[A] C) (hφ : ∀ i, φ (f i) = 0) (j : ι) :
    diagonalElement Δ φ * ((1 : C) ⊗ₜ φ (MvPolynomial.X (e j)) -
      φ (MvPolynomial.X (e j)) ⊗ₜ (1 : C)) = 0 := by
  let m := Algebra.TensorProduct.map φ φ
  let D : Matrix ι ι (C ⊗[A] C) := Δ.map m
  let w : ι → C ⊗[A] C := fun j =>
    (1 : C) ⊗ₜ φ (MvPolynomial.X (e j)) - φ (MvPolynomial.X (e j)) ⊗ₜ (1 : C)
  have hmw : ∀ j, m ((1 : P) ⊗ₜ MvPolynomial.X (e j) - MvPolynomial.X (e j) ⊗ₜ (1 : P)) =
      w j := by
    intro j
    simp [m, w]
  have hDw : D.mulVec w = 0 := by
    funext i
    have h := congrArg m (hΔ i)
    rw [map_sub, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one,
      hφ i, TensorProduct.tmul_zero, TensorProduct.zero_tmul, sub_zero, map_sum] at h
    simp only [map_mul, hmw] at h
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, D, Matrix.map_apply]
    exact h.symm
  have hdet : diagonalElement Δ φ = D.det := by
    unfold diagonalElement
    exact RingHom.map_det m.toRingHom Δ
  have hadj : (D.adjugate * D).mulVec w = 0 := by
    rw [← Matrix.mulVec_mulVec, hDw, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  have := congrFun hadj j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  rw [hdet]
  exact this

/-- Hence the diagonal element is killed by the whole diagonal ideal on the image of `A[X]`. -/
theorem diagonalElement_commutes [Fintype σ] [DecidableEq σ] (f : ι → P) (e : ι ≃ σ)
    (Δ : Matrix ι ι (P ⊗[A] P))
    (hΔ : ∀ i, (1 : P) ⊗ₜ f i - f i ⊗ₜ (1 : P) = ∑ j, Δ i j *
        ((1 : P) ⊗ₜ MvPolynomial.X (e j) - MvPolynomial.X (e j) ⊗ₜ (1 : P)))
    (φ : P →ₐ[A] C) (hφ : ∀ i, φ (f i) = 0) (p : P) :
    φ p ∈ commutingSubalgebra (diagonalElement Δ φ) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    rw [mem_commutingSubalgebra]
    have h := diagonalElement_mul_generator f e Δ hΔ φ hφ (e.symm i)
    rw [Equiv.apply_symm_apply, mul_sub, sub_eq_zero] at h
    exact h

end Delta

section EasyInclusion

variable {A K L C : Type*} [CommRing A] [Field K] [Field L] [CommRing C]
  [Algebra A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra A C]
  [FiniteDimensional K L]

/-- The canonical map `C ⊗[A] C → L ⊗[K] L` induced by `ψ : C → L`. -/
def tensorToField (ψ : C →ₐ[A] L) : C ⊗[A] C →ₐ[A] L ⊗[K] L :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft : L →ₐ[K] L ⊗[K] L).restrictScalars A).comp ψ)
    (((Algebra.TensorProduct.includeRight : L →ₐ[K] L ⊗[K] L).restrictScalars A).comp ψ)
    (fun _ _ => Commute.all _ _)

@[simp] theorem tensorToField_tmul (ψ : C →ₐ[A] L) (a d : C) :
    tensorToField (K := K) ψ (a ⊗ₜ d) = ψ a ⊗ₜ ψ d := by
  simp [tensorToField, Algebra.TensorProduct.tmul_mul_tmul]

theorem lmul'_tensorToField (ψ : C →ₐ[A] L) (z : C ⊗[A] C) :
    Algebra.TensorProduct.lmul' K (tensorToField (K := K) ψ z) =
      ψ (Algebra.TensorProduct.lmul' A z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a d => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Easy half of finite residue duality (`J · B^∨ ⊆ B`), chart form.**
Let `z = Σ a_k ⊗ d_k ∈ C ⊗[A] C` map to a diagonal-annihilated tensor of `L ⊗[K] L`. If
`c * s` pairs integrally with every `ψ a_k`, then `c * s * ψ(μ z)` is an integral combination
of the `ψ d_k`. With `z` the diagonal element of a presentation, `ψ (μ z) = J`; for a finite
presentation take `s = 1`, for a localized chart take `s` a common denominator. -/
theorem mul_jacobian_mem_span (ψ : C →ₐ[A] L) {κ : Type*} (F : Finset κ) (a d : κ → C)
    (z : C ⊗[A] C) (hz : z = ∑ k ∈ F, a k ⊗ₜ d k)
    (hcomm : ∀ y : L, tensorToField (K := K) ψ z * (y ⊗ₜ (1 : L)) =
      tensorToField (K := K) ψ z * ((1 : L) ⊗ₜ y))
    (c s : L) (hint : ∀ k ∈ F, Algebra.trace K L (c * s * ψ (a k)) ∈ (algebraMap A K).range) :
    c * s * ψ (Algebra.TensorProduct.lmul' A z) ∈
      Submodule.span A (ψ '' (d '' (F : Set κ))) := by
  rw [← lmul'_tensorToField (K := K), ← traceContract_eq _ hcomm, hz, map_sum, map_sum]
  refine Submodule.sum_mem _ fun k hk => ?_
  rw [tensorToField_tmul, traceContract_tmul]
  obtain ⟨r, hr⟩ := hint k hk
  rw [← hr, algebraMap_smul]
  exact Submodule.smul_mem _ r (Submodule.subset_span ⟨d k, ⟨k, hk, rfl⟩, rfl⟩)

/-- The commuting hypothesis on all of `L` follows from commuting on field generators. -/
theorem commutes_of_adjoin_eq_top {w : L ⊗[K] L} {S : Set L}
    (hS : ∀ y ∈ S, w * ((1 : L) ⊗ₜ y) = w * (y ⊗ₜ (1 : L)))
    (htop : IntermediateField.adjoin K S = ⊤) (y : L) :
    w * (y ⊗ₜ (1 : L)) = w * ((1 : L) ⊗ₜ y) := by
  have hle : IntermediateField.adjoin K S ≤ commutingField w :=
    IntermediateField.adjoin_le_iff.mpr fun y hy => hS y hy
  rw [htop] at hle
  exact (hle (IntermediateField.mem_top (x := y))).symm

end EasyInclusion

end ArithCoh.Faltings.ResidueDuality
