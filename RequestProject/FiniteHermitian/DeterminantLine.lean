module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Finite Hermitian determinant lines

Top-exterior coordinates are constructed from the universal property of exterior
powers. Their tensor/dual coordinates define a norm whose independence of
orthonormal cochain bases follows from the unit norm of change-of-basis determinants.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.FiniteHermitian

/-- The actual two-term determinant line, with an algebraic dual in the second factor. -/
abbrev DetLine (n m : ℕ) (V W : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :=
  (⋀[ℂ]^n V) ⊗[ℂ] Module.Dual ℂ (⋀[ℂ]^m W)

section Algebra

variable {n m : ℕ} {V W N : Type*}
variable [AddCommGroup V] [Module ℂ V]
variable [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup N] [Module ℂ N]

/-- Vector-valued top-degree alternating maps are determined by their value on a basis. -/
theorem alternatingMap_eq_det_smulRight (b : Module.Basis (Fin n) ℂ V)
    (f : V [⋀^Fin n]→ₗ[ℂ] N) :
    f = b.det.smulRight (f b) := by
  refine Module.Basis.ext_alternating b fun i hi => ?_
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
  change f (b ∘ σ) = b.det (b ∘ σ) • f b
  simp only [AlternatingMap.map_perm, Module.Basis.det_self,
    smul_assoc, one_smul]

/-- The top exterior product of a cochain basis. -/
def detVector (b : Module.Basis (Fin n) ℂ V) : ⋀[ℂ]^n V :=
  exteriorPower.ιMulti ℂ n b

theorem wedge_eq_det_smul (b : Module.Basis (Fin n) ℂ V) (v : Fin n → V) :
    exteriorPower.ιMulti ℂ n v = b.det v • detVector b := by
  exact congrArg (fun f : V [⋀^Fin n]→ₗ[ℂ] (⋀[ℂ]^n V) => f v)
    (alternatingMap_eq_det_smulRight b (exteriorPower.ιMulti ℂ n))

/-- Actual top-exterior coordinates, with inverse the scalar multiple of the top wedge. -/
def detCoordinate (b : Module.Basis (Fin n) ℂ V) : (⋀[ℂ]^n V) ≃ₗ[ℂ] ℂ := by
  refine LinearEquiv.ofLinear
    (exteriorPower.alternatingMapLinearEquiv b.det)
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (detVector b)) ?_ ?_
  · apply LinearMap.ext
    intro z
    change exteriorPower.alternatingMapLinearEquiv b.det (z • detVector b) = z
    simp [detVector, Module.Basis.det_self]
  · apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change exteriorPower.alternatingMapLinearEquiv b.det
      (exteriorPower.ιMulti ℂ n v) • detVector b = exteriorPower.ιMulti ℂ n v
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact (wedge_eq_det_smul b v).symm

@[simp]
theorem detCoordinate_apply_wedge (b : Module.Basis (Fin n) ℂ V) (v : Fin n → V) :
    detCoordinate b (exteriorPower.ιMulti ℂ n v) = b.det v := by
  change exteriorPower.alternatingMapLinearEquiv b.det
    (exteriorPower.ιMulti ℂ n v) = b.det v
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b.det v

@[simp]
theorem detCoordinate_apply_detVector (b b' : Module.Basis (Fin n) ℂ V) :
    detCoordinate b (detVector b') = b.det b' :=
  detCoordinate_apply_wedge b b'

@[simp]
theorem detCoordinate_detVector (b : Module.Basis (Fin n) ℂ V) :
    detCoordinate b (detVector b) = 1 := by
  rw [detCoordinate_apply_detVector, Module.Basis.det_self]

@[simp]
theorem detCoordinate_symm_apply (b : Module.Basis (Fin n) ℂ V) (z : ℂ) :
    (detCoordinate b).symm z = z • detVector b := rfl

theorem detVector_reconstruct (b : Module.Basis (Fin n) ℂ V) (x : ⋀[ℂ]^n V) :
    detCoordinate b x • detVector b = x := by
  exact (detCoordinate b).symm_apply_apply x

theorem detVector_change (b b' : Module.Basis (Fin n) ℂ V) :
    detVector b' = b.det b' • detVector b :=
  wedge_eq_det_smul b b'

/-- The transition scalar for top-exterior coordinates. -/
theorem detCoordinate_change (b b' : Module.Basis (Fin n) ℂ V) (x : ⋀[ℂ]^n V) :
    detCoordinate b' x = b'.det b * detCoordinate b x := by
  calc
    detCoordinate b' x =
        detCoordinate b' (detCoordinate b x • detVector b) :=
      congrArg (detCoordinate b') (detVector_reconstruct b x).symm
    _ = b'.det b * detCoordinate b x := by
      simp only [map_smul, detCoordinate_apply_detVector, smul_eq_mul, mul_comm]

/-- Evaluation on the top wedge gives the coordinate of an algebraic dual vector. -/
theorem detDual_reconstruct (b : Module.Basis (Fin n) ℂ V)
    (φ : Module.Dual ℂ (⋀[ℂ]^n V)) :
    φ (detVector b) • (detCoordinate b).toLinearMap = φ := by
  apply LinearMap.ext
  intro x
  change φ (detVector b) * detCoordinate b x = φ x
  calc
    φ (detVector b) * detCoordinate b x =
        φ (detCoordinate b x • detVector b) := by
      simp only [map_smul, smul_eq_mul, mul_comm]
    _ = φ x := congrArg φ (detVector_reconstruct b x)

/-- Tensor/dual coordinate map before bundling its explicit inverse. -/
def detLineCoordinateLinearMap (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) : DetLine n m V W →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((detCoordinate b).toLinearMap.smulRight
    (Module.Dual.eval ℂ (⋀[ℂ]^m W) (detVector c)))

@[simp]
theorem detLineCoordinateLinearMap_apply_tmul (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) (x : ⋀[ℂ]^n V)
    (φ : Module.Dual ℂ (⋀[ℂ]^m W)) :
    detLineCoordinateLinearMap b c (x ⊗ₜ[ℂ] φ) =
      detCoordinate b x * φ (detVector c) := rfl

/-- The generator formed from a top wedge and the dual top-coordinate functional. -/
def detLineVector (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) : DetLine n m V W :=
  detVector b ⊗ₜ[ℂ] (detCoordinate c).toLinearMap

@[simp]
theorem detLineCoordinateLinearMap_detLineVector (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) :
    detLineCoordinateLinearMap b c (detLineVector b c) = 1 := by
  simp [detLineVector, Module.Basis.det_self]

/-- Coordinates on the actual tensor/dual determinant line. -/
def detLineCoordinate (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) : DetLine n m V W ≃ₗ[ℂ] ℂ := by
  refine LinearEquiv.ofLinear (detLineCoordinateLinearMap b c)
    ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (detLineVector b c)) ?_ ?_
  · apply LinearMap.ext
    intro z
    change detLineCoordinateLinearMap b c (z • detLineVector b c) = z
    simp
  · apply TensorProduct.ext'
    intro x φ
    change (detCoordinate b x * φ (detVector c)) • detLineVector b c = x ⊗ₜ[ℂ] φ
    calc
      (detCoordinate b x * φ (detVector c)) • detLineVector b c =
          (detCoordinate b x • detVector b) ⊗ₜ[ℂ]
            (φ (detVector c) • (detCoordinate c).toLinearMap) :=
        (TensorProduct.smul_tmul_smul _ _ _ _).symm
      _ = x ⊗ₜ[ℂ] φ := by
        rw [detVector_reconstruct, detDual_reconstruct]

@[simp]
theorem detLineCoordinate_apply_tmul (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) (x : ⋀[ℂ]^n V)
    (φ : Module.Dual ℂ (⋀[ℂ]^m W)) :
    detLineCoordinate b c (x ⊗ₜ[ℂ] φ) =
      detCoordinate b x * φ (detVector c) := rfl

@[simp]
theorem detLineCoordinate_detLineVector (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) :
    detLineCoordinate b c (detLineVector b c) = 1 :=
  detLineCoordinateLinearMap_detLineVector b c

@[simp]
theorem detLineCoordinate_symm_apply (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) (z : ℂ) :
    (detLineCoordinate b c).symm z = z • detLineVector b c := rfl

theorem detLineVector_reconstruct (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) (t : DetLine n m V W) :
    detLineCoordinate b c t • detLineVector b c = t :=
  (detLineCoordinate b c).symm_apply_apply t

/-- The tensor and dual transition factors have opposite basis directions. -/
theorem detLineCoordinate_change (b b' : Module.Basis (Fin n) ℂ V)
    (c c' : Module.Basis (Fin m) ℂ W) (t : DetLine n m V W) :
    detLineCoordinate b' c' t =
      (b'.det b * c.det c') * detLineCoordinate b c t := by
  calc
    detLineCoordinate b' c' t =
        detLineCoordinate b' c' (detLineCoordinate b c t • detLineVector b c) :=
      congrArg (detLineCoordinate b' c') (detLineVector_reconstruct b c t).symm
    _ = detLineCoordinate b c t * (b'.det b * c.det c') := by
      simp only [map_smul, smul_eq_mul, detLineVector, detLineCoordinate_apply_tmul,
        LinearEquiv.coe_coe, detCoordinate_apply_detVector]
    _ = (b'.det b * c.det c') * detLineCoordinate b c t := mul_comm _ _

end Algebra

section Hermitian

variable {n m : ℕ} {V W : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The determinant-line norm induced by orthonormal cochain bases. -/
def detLineNorm (e : OrthonormalBasis (Fin n) ℂ V)
    (f : OrthonormalBasis (Fin m) ℂ W) (t : DetLine n m V W) : ℝ :=
  ‖detLineCoordinate e.toBasis f.toBasis t‖

theorem detLineNorm_nonneg (e : OrthonormalBasis (Fin n) ℂ V)
    (f : OrthonormalBasis (Fin m) ℂ W) (t : DetLine n m V W) :
    0 ≤ detLineNorm e f t := norm_nonneg _

@[simp] theorem detLineNorm_eq_zero (e : OrthonormalBasis (Fin n) ℂ V)
    (f : OrthonormalBasis (Fin m) ℂ W) (t : DetLine n m V W) :
    detLineNorm e f t = 0 ↔ t = 0 := by
  change ‖detLineCoordinate e.toBasis f.toBasis t‖ = 0 ↔ t = 0
  rw [norm_eq_zero]
  constructor
  · intro h
    apply (detLineCoordinate e.toBasis f.toBasis).injective
    exact h.trans (detLineCoordinate e.toBasis f.toBasis).toLinearMap.map_zero.symm
  · intro h
    rw [h]
    exact (detLineCoordinate e.toBasis f.toBasis).toLinearMap.map_zero

theorem detLineNorm_add_le (e : OrthonormalBasis (Fin n) ℂ V)
    (f : OrthonormalBasis (Fin m) ℂ W) (t u : DetLine n m V W) :
    detLineNorm e f (t + u) ≤ detLineNorm e f t + detLineNorm e f u := by
  simpa only [detLineNorm, map_add] using
    norm_add_le (detLineCoordinate e.toBasis f.toBasis t)
      (detLineCoordinate e.toBasis f.toBasis u)

/-- On pure tensors this is the product of the top-wedge norm and its
dual norm in the orthonormal cochain coordinates. -/
theorem detLineNorm_tmul (e : OrthonormalBasis (Fin n) ℂ V)
    (f : OrthonormalBasis (Fin m) ℂ W) (x : ⋀[ℂ]^n V)
    (φ : Module.Dual ℂ (⋀[ℂ]^m W)) :
    detLineNorm e f (x ⊗ₜ[ℂ] φ) =
      ‖detCoordinate e.toBasis x‖ * ‖φ (detVector f.toBasis)‖ := by
  rw [detLineNorm, detLineCoordinate_apply_tmul, norm_mul]

@[simp]
theorem detLineNorm_smul (e : OrthonormalBasis (Fin n) ℂ V)
    (f : OrthonormalBasis (Fin m) ℂ W) (z : ℂ) (t : DetLine n m V W) :
    detLineNorm e f (z • t) = ‖z‖ * detLineNorm e f t := by
  simp only [detLineNorm, map_smul, norm_smul]

@[simp]
theorem detLineNorm_detLineVector (e : OrthonormalBasis (Fin n) ℂ V)
    (f : OrthonormalBasis (Fin m) ℂ W) :
    detLineNorm e f (detLineVector e.toBasis f.toBasis) = 1 := by
  simp only [detLineNorm, detLineCoordinate_detLineVector, norm_one]

/-- Orthonormal changes of either cochain basis leave the norm unchanged. -/
theorem detLineNorm_basis_independent (e e' : OrthonormalBasis (Fin n) ℂ V)
    (f f' : OrthonormalBasis (Fin m) ℂ W) (t : DetLine n m V W) :
    detLineNorm e' f' t = detLineNorm e f t := by
  unfold detLineNorm
  rw [detLineCoordinate_change e.toBasis e'.toBasis f.toBasis f'.toBasis,
    norm_mul, norm_mul]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [e'.det_to_matrix_orthonormalBasis e, f.det_to_matrix_orthonormalBasis f']
  simp only [one_mul]

end Hermitian

end ArithCoh.FiniteHermitian
