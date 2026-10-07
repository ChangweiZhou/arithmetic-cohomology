module

public import RequestProject.FiniteHermitian.DeterminantLine

/-!
# Actual acyclic determinant transport for a finite Hermitian complex

The differential induces the exterior-power map, followed by dual evaluation.
The transported norm is the original cochain determinant norm evaluated on
the inverse image. No torsion scalar or desired norm formula is supplied.
Everything in this file is finite dimensional; no geometric analytic torsion
or infinite spectral regularization is asserted.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.FiniteHermitian

section Algebraic

variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {n : ℕ}

/-- The actual acyclic determinant contraction induced by the differential. -/
def acyclicContraction (d : V ≃ₗ[ℂ] W) : DetLine n n V W →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((Module.Dual.eval ℂ (⋀[ℂ]^n W)).comp
    (exteriorPower.map n d.toLinearMap))

@[simp] theorem acyclicContraction_tmul (d : V ≃ₗ[ℂ] W)
    (x : ⋀[ℂ]^n V) (φ : Module.Dual ℂ (⋀[ℂ]^n W)) :
    acyclicContraction d (x ⊗ₜ[ℂ] φ) = φ (exteriorPower.map n d.toLinearMap x) := rfl

/-- The scalar is computed from the actual differential and cochain bases. -/
def differentialDeterminant (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin n) ℂ W) (d : V ≃ₗ[ℂ] W) : ℂ :=
  c.det (fun i => d (b i))

theorem differentialDeterminant_ne_zero (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin n) ℂ W) (d : V ≃ₗ[ℂ] W) :
    differentialDeterminant b c d ≠ 0 := by
  simpa only [differentialDeterminant, Module.Basis.map_apply]
    using (c.isUnit_det (b.map d)).ne_zero

/-- The determinant generator is sent to the differential's determinant. -/
@[simp] theorem acyclicContraction_detLineVector
    (b : Module.Basis (Fin n) ℂ V) (c : Module.Basis (Fin n) ℂ W)
    (d : V ≃ₗ[ℂ] W) :
    acyclicContraction d (detLineVector b c) = differentialDeterminant b c d := by
  simp [detLineVector, acyclicContraction, detVector, differentialDeterminant,
    exteriorPower.map_apply_ιMulti, detCoordinate_apply_wedge, Function.comp_def]

theorem acyclicContraction_coordinates
    (b : Module.Basis (Fin n) ℂ V) (c : Module.Basis (Fin n) ℂ W)
    (d : V ≃ₗ[ℂ] W) (t : DetLine n n V W) :
    acyclicContraction d t =
      differentialDeterminant b c d * detLineCoordinate b c t := by
  calc
    acyclicContraction d t =
        acyclicContraction d (detLineCoordinate b c t • detLineVector b c) :=
      congrArg (acyclicContraction d) (detLineVector_reconstruct b c t).symm
    _ = differentialDeterminant b c d * detLineCoordinate b c t := by
      rw [map_smul, acyclicContraction_detLineVector, smul_eq_mul, mul_comm]

/-- Canonical acyclic trivialization. Its underlying map is independent of
the bases used only to prove that the contraction is invertible. -/
def acyclicTrivialization (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin n) ℂ W) (d : V ≃ₗ[ℂ] W) :
    DetLine n n V W ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (acyclicContraction d) (by
    constructor
    · intro t u h
      apply (detLineCoordinate b c).injective
      rw [acyclicContraction_coordinates b c d t,
        acyclicContraction_coordinates b c d u] at h
      exact mul_left_cancel₀ (differentialDeterminant_ne_zero b c d) h
    · intro z
      refine ⟨((differentialDeterminant b c d)⁻¹ * z) • detLineVector b c, ?_⟩
      rw [map_smul, acyclicContraction_detLineVector, smul_eq_mul]
      rw [mul_right_comm, inv_mul_cancel₀ (differentialDeterminant_ne_zero b c d), one_mul])

@[simp] theorem acyclicTrivialization_apply
    (b : Module.Basis (Fin n) ℂ V) (c : Module.Basis (Fin n) ℂ W)
    (d : V ≃ₗ[ℂ] W) (t : DetLine n n V W) :
    acyclicTrivialization b c d t = acyclicContraction d t := rfl

theorem acyclicTrivialization_basis_independent
    (b b' : Module.Basis (Fin n) ℂ V) (c c' : Module.Basis (Fin n) ℂ W)
    (d : V ≃ₗ[ℂ] W) :
    acyclicTrivialization b c d = acyclicTrivialization b' c' d := by
  ext t
  rfl

theorem acyclicTrivialization_symm_one
    (b : Module.Basis (Fin n) ℂ V) (c : Module.Basis (Fin n) ℂ W)
    (d : V ≃ₗ[ℂ] W) :
    (acyclicTrivialization b c d).symm 1 =
      (differentialDeterminant b c d)⁻¹ • detLineVector b c := by
  apply (acyclicTrivialization b c d).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, acyclicTrivialization_apply,
    acyclicContraction_detLineVector, smul_eq_mul,
    inv_mul_cancel₀ (differentialDeterminant_ne_zero b c d)]

end Algebraic

section Hermitian

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {n : ℕ}

/-- Pull back the existing cochain determinant norm through the actual
inverse determinant map. This definition contains no prescribed scalar. -/
def transportedAcyclicNorm (e : OrthonormalBasis (Fin n) ℂ V)
    (f : OrthonormalBasis (Fin n) ℂ W) (d : V ≃ₗ[ℂ] W) (z : ℂ) : ℝ :=
  detLineNorm e f ((acyclicTrivialization e.toBasis f.toBasis d).symm z)

theorem transportedAcyclicNorm_one (e : OrthonormalBasis (Fin n) ℂ V)
    (f : OrthonormalBasis (Fin n) ℂ W) (d : V ≃ₗ[ℂ] W) :
    transportedAcyclicNorm e f d 1 =
      ‖differentialDeterminant e.toBasis f.toBasis d‖⁻¹ := by
  rw [transportedAcyclicNorm, acyclicTrivialization_symm_one,
    detLineNorm_smul, detLineNorm_detLineVector, mul_one, norm_inv]

/-- Rank-one determinant calculation for the actual differential. -/
theorem differentialDeterminant_rankOne
    (e : OrthonormalBasis (Fin 1) ℂ V) (f : OrthonormalBasis (Fin 1) ℂ W)
    (d : V ≃ₗ[ℂ] W) (s : ℂ) (hd : d (e 0) = s • f 0) :
    differentialDeterminant e.toBasis f.toBasis d = s := by
  rw [differentialDeterminant, Module.Basis.det_apply, Matrix.det_fin_one]
  change f.toBasis.repr (d (e 0)) 0 = s
  rw [hd, map_smul]
  simp

/-- In the convention e tensor f-inverse maps to s, the transported norm
of 1 is derived to be |s| inverse from the actual determinant map. -/
theorem transportedAcyclicNorm_rankOne
    (e : OrthonormalBasis (Fin 1) ℂ V) (f : OrthonormalBasis (Fin 1) ℂ W)
    (d : V ≃ₗ[ℂ] W) (s : ℂ) (hd : d (e 0) = s • f 0) :
    acyclicTrivialization e.toBasis f.toBasis d
        (detLineVector e.toBasis f.toBasis) = s ∧
      transportedAcyclicNorm e f d 1 = ‖s‖⁻¹ := by
  constructor
  · rw [acyclicTrivialization_apply, acyclicContraction_detLineVector,
      differentialDeterminant_rankOne e f d s hd]
  · rw [transportedAcyclicNorm_one, differentialDeterminant_rankOne e f d s hd]

end Hermitian
end ArithCoh.FiniteHermitian
