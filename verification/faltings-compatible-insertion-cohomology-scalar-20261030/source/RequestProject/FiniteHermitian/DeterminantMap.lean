module

public import RequestProject.FiniteHermitian.DeterminantLine
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Transport of finite Hermitian determinant lines

An actual pair of cochain-space linear equivalences acts on the two-term
determinant line by the exterior map in degree zero and the dual of the inverse
exterior map in degree one. Coordinates agree in the mapped bases. For
degreewise linear isometries, this proves preservation of the determinant norm.
No metric-invariance assertion is made for arbitrary quasi-isomorphisms.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.FiniteHermitian

section Exterior

variable {V W U : Type*}
variable [AddCommGroup V] [Module ℂ V]
variable [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup U] [Module ℂ U]

/-- The equivalence on exterior powers induced by the actual exterior-power
map, with inverse induced by the inverse linear equivalence. -/
def exteriorMapEquiv (n : ℕ) (e : V ≃ₗ[ℂ] W) :
    (⋀[ℂ]^n V) ≃ₗ[ℂ] (⋀[ℂ]^n W) := by
  refine LinearEquiv.ofLinear
    (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap) ?_ ?_
  · rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id]
  · rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id]

@[simp]
theorem exteriorMapEquiv_toLinearMap (n : ℕ) (e : V ≃ₗ[ℂ] W) :
    (exteriorMapEquiv n e).toLinearMap = exteriorPower.map n e.toLinearMap := rfl

theorem exteriorMapEquiv_apply (n : ℕ) (e : V ≃ₗ[ℂ] W) (x : ⋀[ℂ]^n V) :
    exteriorMapEquiv n e x = exteriorPower.map n e.toLinearMap x := rfl

@[simp]
theorem exteriorMapEquiv_apply_wedge (n : ℕ) (e : V ≃ₗ[ℂ] W) (v : Fin n → V) :
    exteriorMapEquiv n e (exteriorPower.ιMulti ℂ n v) =
      exteriorPower.ιMulti ℂ n (fun i => e (v i)) := by
  exact exteriorPower.map_apply_ιMulti e.toLinearMap v

@[simp]
theorem exteriorMapEquiv_refl (n : ℕ) :
    exteriorMapEquiv n (LinearEquiv.refl ℂ V) =
      LinearEquiv.refl ℂ (⋀[ℂ]^n V) := by
  apply LinearEquiv.toLinearMap_injective
  exact exteriorPower.map_id

@[simp]
theorem exteriorMapEquiv_symm (n : ℕ) (e : V ≃ₗ[ℂ] W) :
    (exteriorMapEquiv n e).symm = exteriorMapEquiv n e.symm := by
  apply LinearEquiv.toLinearMap_injective
  rfl

@[simp]
theorem exteriorMapEquiv_trans (n : ℕ) (e : V ≃ₗ[ℂ] W) (f : W ≃ₗ[ℂ] U) :
    exteriorMapEquiv n (e.trans f) =
      (exteriorMapEquiv n e).trans (exteriorMapEquiv n f) := by
  apply LinearEquiv.toLinearMap_injective
  change exteriorPower.map n (f.toLinearMap.comp e.toLinearMap) =
    (exteriorPower.map n f.toLinearMap).comp (exteriorPower.map n e.toLinearMap)
  exact exteriorPower.map_comp e.toLinearMap f.toLinearMap

@[simp]
theorem exteriorMapEquiv_detVector {n : ℕ} (b : Module.Basis (Fin n) ℂ V)
    (e : V ≃ₗ[ℂ] W) :
    exteriorMapEquiv n e (detVector b) = detVector (b.map e) := by
  change exteriorPower.map n e.toLinearMap (exteriorPower.ιMulti ℂ n b) =
    exteriorPower.ιMulti ℂ n (b.map e)
  exact exteriorPower.map_apply_ιMulti e.toLinearMap b

/-- Top-exterior coordinates are unchanged when the vector and basis are both
transported by the same linear equivalence. -/
@[simp]
theorem detCoordinate_exteriorMapEquiv {n : ℕ} (b : Module.Basis (Fin n) ℂ V)
    (e : V ≃ₗ[ℂ] W) (x : ⋀[ℂ]^n V) :
    detCoordinate (b.map e) (exteriorMapEquiv n e x) = detCoordinate b x := by
  calc
    detCoordinate (b.map e) (exteriorMapEquiv n e x) =
        detCoordinate (b.map e)
          (exteriorMapEquiv n e (detCoordinate b x • detVector b)) :=
      congrArg (fun y => detCoordinate (b.map e) (exteriorMapEquiv n e y))
        (detVector_reconstruct b x).symm
    _ = detCoordinate b x := by
      simp only [map_smul, exteriorMapEquiv_detVector, detCoordinate_detVector,
        smul_eq_mul, mul_one]

/-- The dual top-coordinate functional is transported by the inverse exterior
map. This records explicitly the contravariance of the dual factor. -/
@[simp]
theorem detDualMap_detCoordinate {n : ℕ} (b : Module.Basis (Fin n) ℂ V)
    (e : V ≃ₗ[ℂ] W) :
    (exteriorMapEquiv n e).symm.dualMap (detCoordinate b).toLinearMap =
      (detCoordinate (b.map e)).toLinearMap := by
  apply LinearMap.ext
  intro y
  change detCoordinate b ((exteriorMapEquiv n e).symm y) =
    detCoordinate (b.map e) y
  simpa only [LinearEquiv.apply_symm_apply] using
    (detCoordinate_exteriorMapEquiv b e ((exteriorMapEquiv n e).symm y)).symm

end Exterior

section Determinant

variable {n m : ℕ} {V0 V1 W0 W1 U0 U1 : Type*}
variable [AddCommGroup V0] [Module ℂ V0]
variable [AddCommGroup V1] [Module ℂ V1]
variable [AddCommGroup W0] [Module ℂ W0]
variable [AddCommGroup W1] [Module ℂ W1]
variable [AddCommGroup U0] [Module ℂ U0]
variable [AddCommGroup U1] [Module ℂ U1]

/-- Transport on the actual tensor/dual two-term determinant line. The
degree-one dual is pushed forward by precomposition with the inverse map. -/
def detLineMap (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1) :
    DetLine n m V0 V1 ≃ₗ[ℂ] DetLine n m W0 W1 :=
  TensorProduct.congr (exteriorMapEquiv n e0) (exteriorMapEquiv m e1).symm.dualMap

@[simp]
theorem detLineMap_apply_tmul (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1)
    (x : ⋀[ℂ]^n V0) (φ : Module.Dual ℂ (⋀[ℂ]^m V1)) :
    detLineMap e0 e1 (x ⊗ₜ[ℂ] φ) =
      exteriorMapEquiv n e0 x ⊗ₜ[ℂ]
        (φ.comp (exteriorMapEquiv m e1).symm.toLinearMap) := rfl

@[simp]
theorem detLineMap_refl :
    detLineMap (n := n) (m := m) (LinearEquiv.refl ℂ V0) (LinearEquiv.refl ℂ V1) =
      LinearEquiv.refl ℂ (DetLine n m V0 V1) := by
  simp only [detLineMap, exteriorMapEquiv_refl, LinearEquiv.refl_symm,
    LinearEquiv.dualMap_refl, TensorProduct.congr_refl_refl]

@[simp]
theorem detLineMap_symm (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1) :
    (detLineMap (n := n) (m := m) e0 e1).symm = detLineMap e0.symm e1.symm := by
  simp only [detLineMap, TensorProduct.congr_symm, LinearEquiv.dualMap_symm,
    exteriorMapEquiv_symm, LinearEquiv.symm_symm]

@[simp]
theorem detLineMap_trans (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1)
    (f0 : W0 ≃ₗ[ℂ] U0) (f1 : W1 ≃ₗ[ℂ] U1) :
    detLineMap (n := n) (m := m) (e0.trans f0) (e1.trans f1) =
      (detLineMap e0 e1).trans (detLineMap f0 f1) := by
  simp only [detLineMap, exteriorMapEquiv_trans, LinearEquiv.trans_symm,
    ← LinearEquiv.dualMap_trans, TensorProduct.congr_trans]

@[simp]
theorem detLineMap_detLineVector (b : Module.Basis (Fin n) ℂ V0)
    (c : Module.Basis (Fin m) ℂ V1) (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1) :
    detLineMap e0 e1 (detLineVector b c) = detLineVector (b.map e0) (c.map e1) := by
  simp only [detLineVector, detLineMap, TensorProduct.congr_tmul,
    exteriorMapEquiv_detVector, detDualMap_detCoordinate]

/-- The determinant-line map intertwines the actual source and mapped-basis
coordinate equivalences. -/
@[simp]
theorem detLineCoordinate_detLineMap (b : Module.Basis (Fin n) ℂ V0)
    (c : Module.Basis (Fin m) ℂ V1) (e0 : V0 ≃ₗ[ℂ] W0) (e1 : V1 ≃ₗ[ℂ] W1)
    (t : DetLine n m V0 V1) :
    detLineCoordinate (b.map e0) (c.map e1) (detLineMap e0 e1 t) =
      detLineCoordinate b c t := by
  calc
    detLineCoordinate (b.map e0) (c.map e1) (detLineMap e0 e1 t) =
        detLineCoordinate (b.map e0) (c.map e1)
          (detLineMap e0 e1 (detLineCoordinate b c t • detLineVector b c)) :=
      congrArg (fun u => detLineCoordinate (b.map e0) (c.map e1) (detLineMap e0 e1 u))
        (detLineVector_reconstruct b c t).symm
    _ = detLineCoordinate b c t := by
      simp only [map_smul, detLineMap_detLineVector, detLineCoordinate_detLineVector,
        smul_eq_mul, mul_one]

end Determinant

section Hermitian

variable {n m : ℕ} {V0 V1 W0 W1 : Type*}
variable [NormedAddCommGroup V0] [InnerProductSpace ℂ V0]
variable [NormedAddCommGroup V1] [InnerProductSpace ℂ V1]
variable [NormedAddCommGroup W0] [InnerProductSpace ℂ W0]
variable [NormedAddCommGroup W1] [InnerProductSpace ℂ W1]

/-- Degreewise linear isometries preserve the determinant norm in the mapped
orthonormal bases. The isometry hypotheses are essential to this metric claim. -/
theorem detLineNorm_detLineMap (b : OrthonormalBasis (Fin n) ℂ V0)
    (c : OrthonormalBasis (Fin m) ℂ V1)
    (e0 : V0 ≃ₗᵢ[ℂ] W0) (e1 : V1 ≃ₗᵢ[ℂ] W1) (t : DetLine n m V0 V1) :
    detLineNorm (b.map e0) (c.map e1)
        (detLineMap e0.toLinearEquiv e1.toLinearEquiv t) = detLineNorm b c t := by
  simpa only [detLineNorm, OrthonormalBasis.toBasis_map] using
    congrArg (fun z : ℂ => ‖z‖)
      (detLineCoordinate_detLineMap b.toBasis c.toBasis e0.toLinearEquiv e1.toLinearEquiv t)

/-- By orthonormal-basis independence, degreewise isometric transport preserves
the determinant norm for any chosen source and target orthonormal bases. -/
theorem detLineNorm_detLineMap_basis_independent
    (b : OrthonormalBasis (Fin n) ℂ V0) (c : OrthonormalBasis (Fin m) ℂ V1)
    (b' : OrthonormalBasis (Fin n) ℂ W0) (c' : OrthonormalBasis (Fin m) ℂ W1)
    (e0 : V0 ≃ₗᵢ[ℂ] W0) (e1 : V1 ≃ₗᵢ[ℂ] W1) (t : DetLine n m V0 V1) :
    detLineNorm b' c' (detLineMap e0.toLinearEquiv e1.toLinearEquiv t) =
      detLineNorm b c t := by
  exact (detLineNorm_basis_independent (b.map e0) b' (c.map e1) c' _).trans
    (detLineNorm_detLineMap b c e0 e1 t)

end Hermitian

end ArithCoh.FiniteHermitian
