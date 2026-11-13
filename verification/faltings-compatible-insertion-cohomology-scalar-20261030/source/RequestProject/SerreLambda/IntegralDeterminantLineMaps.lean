module

public import RequestProject.DRR.Steinitz

/-!
# Normalized maps of integral determinant lattices

For explicit finite bases with a common index type, a fraction-field linear
equivalence acts on determinant coordinates by its explicit coordinate
determinant. If it carries one integral lattice onto another, multiplication
by this scalar is an actual `R`-linear equivalence of their determinant
lattices. Its formula on every determinant generator, identity, composition,
and change-of-basis normalization are retained before passing to Picard classes.

The lattices need not be free over `R`. All determinants below are taken in
the ambient `K`-vector spaces. This file does not construct transport for
quasi-isomorphisms, tensor cancellation, or graded determinant coherence.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda

open DRR

section Scalar

variable {K V W U : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate determinant of the given equivalence, with no scalar choice. -/
def determinantScalar (b : Module.Basis ι K V) (b' : Module.Basis ι K W)
    (φ : V ≃ₗ[K] W) : K :=
  b'.det (fun i => φ (b i))

/-- The exact scalar formula on an arbitrary tuple, including dependent tuples. -/
theorem determinantScalar_mul_det (b : Module.Basis ι K V)
    (b' : Module.Basis ι K W) (φ : V ≃ₗ[K] W) (v : ι → V) :
    b'.det (fun i => φ (v i)) = determinantScalar b b' φ * b.det v := by
  have h := congrArg (fun f : V [⋀^ι]→ₗ[K] K => f v)
    (AlternatingMap.eq_smul_basis_det b (b'.det.compLinearMap φ.toLinearMap))
  simpa [determinantScalar] using h

theorem determinantScalar_ne_zero (b : Module.Basis ι K V)
    (b' : Module.Basis ι K W) (φ : V ≃ₗ[K] W) :
    determinantScalar b b' φ ≠ 0 := by
  have h : (fun i => φ (b i)) = (b.map φ : ι → W) := by
    funext i
    exact (Module.Basis.map_apply b φ i).symm
  unfold determinantScalar
  rw [h]
  exact (b'.isUnit_det (b.map φ)).ne_zero

@[simp] theorem determinantScalar_refl (b : Module.Basis ι K V) :
    determinantScalar b b (LinearEquiv.refl K V) = 1 := by
  exact b.det_self

@[simp] theorem determinantScalar_refl_basis (b b' : Module.Basis ι K V) :
    determinantScalar b b' (LinearEquiv.refl K V) = b'.det b := by
  rfl

/-- Transporting the reference basis along the same map gives scalar one. -/
@[simp] theorem determinantScalar_map_basis (b : Module.Basis ι K V)
    (φ : V ≃ₗ[K] W) : determinantScalar b (b.map φ) φ = 1 := by
  unfold determinantScalar
  rw [Module.Basis.det_map]
  have h : (φ.symm ∘ fun i => φ (b i)) = (b : ι → V) := by
    funext i
    exact φ.symm_apply_apply (b i)
  rw [h, Module.Basis.det_self]

/-- Coordinate determinants compose in the order used by `LinearEquiv.trans`. -/
theorem determinantScalar_trans (b : Module.Basis ι K V)
    (b' : Module.Basis ι K W) (b'' : Module.Basis ι K U)
    (φ : V ≃ₗ[K] W) (ψ : W ≃ₗ[K] U) :
    determinantScalar b b'' (φ.trans ψ) =
      determinantScalar b' b'' ψ * determinantScalar b b' φ := by
  exact determinantScalar_mul_det b' b'' ψ (fun i => φ (b i))

theorem determinantScalar_symm_mul (b : Module.Basis ι K V)
    (b' : Module.Basis ι K W) (φ : V ≃ₗ[K] W) :
    determinantScalar b' b φ.symm * determinantScalar b b' φ = 1 := by
  have h := determinantScalar_mul_det b' b φ.symm (fun i => φ (b i))
  have hv : (fun i => φ.symm (φ (b i))) = (b : ι → V) := by
    funext i
    exact φ.symm_apply_apply (b i)
  rw [hv, Module.Basis.det_self] at h
  exact h.symm

theorem determinantScalar_mul_symm (b : Module.Basis ι K V)
    (b' : Module.Basis ι K W) (φ : V ≃ₗ[K] W) :
    determinantScalar b b' φ * determinantScalar b' b φ.symm = 1 := by
  rw [mul_comm]
  exact determinantScalar_symm_mul b b' φ

end Scalar

section Lattices

variable {R K V W U : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]
  [AddCommGroup U] [Module K U] [Module R U] [IsScalarTower R K U]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Simultaneously transporting the lattice and its reference basis preserves
the determinant submodule literally. -/
theorem detIdeal_map_basis (b : Module.Basis ι K V) (φ : V ≃ₗ[K] W)
    (Λ : Submodule R V) :
    detIdeal (b.map φ) (Λ.map (φ.toLinearMap.restrictScalars R)) = detIdeal b Λ := by
  apply le_antisymm
  · apply detIdeal_le_of_forall
    intro v hv
    refine ⟨fun i => φ.symm (v i), fun i => ?_, ?_⟩
    · obtain ⟨x, hx, hxx⟩ := hv i
      have h : φ.symm (v i) = x := by rw [← hxx]; simp
      change φ.symm (v i) ∈ Λ
      rw [h]
      exact hx
    · exact (b.det_map φ v).symm
  · apply detIdeal_le_of_forall
    intro v hv
    refine ⟨fun i => φ (v i), fun i => ⟨v i, hv i, rfl⟩, ?_⟩
    simp [Module.Basis.det_map, Function.comp_def]

/-- The existing basis-change theorem with the actual coordinate scalar exposed.
No witness is extracted from `detIdeal_map_equiv`. -/
theorem detIdeal_map_normalized (b : Module.Basis ι K V)
    (b' : Module.Basis ι K W) (φ : V ≃ₗ[K] W) (Λ : Submodule R V) :
    detIdeal b' (Λ.map (φ.toLinearMap.restrictScalars R)) =
      Submodule.span R {determinantScalar b b' φ} * detIdeal b Λ := by
  rw [detIdeal_basis_change (b.map φ) b', detIdeal_map_basis]
  have h : (b.map φ : ι → W) = (fun i => φ (b i)) := by
    funext i
    exact Module.Basis.map_apply b φ i
  rw [h]
  rfl

/-- Multiplication by the coordinate determinant carries the full integral
determinant span into the target span. -/
theorem determinantScalar_mul_mem (b : Module.Basis ι K V)
    (b' : Module.Basis ι K W) (φ : V ≃ₗ[K] W)
    {Λ : Submodule R V} {Λ' : Submodule R W}
    (hφ : ∀ v ∈ Λ, φ v ∈ Λ') {x : K} (hx : x ∈ detIdeal b Λ) :
    determinantScalar b b' φ * x ∈ detIdeal b' Λ' := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [← determinantScalar_mul_det]
    exact det_mem_detIdeal b' _ (fun i => hφ (v i) (v i).2)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [mul_add]
    exact (detIdeal b' Λ').add_mem hx hy
  | smul r x _ hx =>
    simpa only [Algebra.smul_def, mul_left_comm] using (detIdeal b' Λ').smul_mem r hx

theorem lattice_forward_mem (φ : V ≃ₗ[K] W)
    {Λ : Submodule R V} {Λ' : Submodule R W}
    (hΛ : Λ.map (φ.toLinearMap.restrictScalars R) = Λ')
    (v : V) (hv : v ∈ Λ) : φ v ∈ Λ' := by
  rw [← hΛ]
  exact ⟨v, hv, rfl⟩

theorem lattice_inverse_mem (φ : V ≃ₗ[K] W)
    {Λ : Submodule R V} {Λ' : Submodule R W}
    (hΛ : Λ.map (φ.toLinearMap.restrictScalars R) = Λ')
    (w : W) (hw : w ∈ Λ') : φ.symm w ∈ Λ := by
  rw [← hΛ] at hw
  obtain ⟨v, hv, hvw⟩ := hw
  have h : φ.symm w = v := by rw [← hvw]; simp
  rw [h]
  exact hv

/-- The integral determinant-lattice equivalence, normalized by the coordinate
determinant of the supplied ambient equivalence. The inverse uses the supplied
inverse equivalence, so no arbitrary scalar or Picard-class isomorphism enters. -/
def integralDeterminantEquiv (b : Module.Basis ι K V)
    (b' : Module.Basis ι K W) (φ : V ≃ₗ[K] W)
    (Λ : Submodule R V) (Λ' : Submodule R W)
    (hΛ : Λ.map (φ.toLinearMap.restrictScalars R) = Λ') :
    detIdeal b Λ ≃ₗ[R] detIdeal b' Λ' where
  toFun x := ⟨determinantScalar b b' φ * x,
    determinantScalar_mul_mem b b' φ (lattice_forward_mem φ hΛ) x.2⟩
  invFun y := ⟨determinantScalar b' b φ.symm * y,
    determinantScalar_mul_mem b' b φ.symm (lattice_inverse_mem φ hΛ) y.2⟩
  left_inv x := by
    apply Subtype.ext
    change determinantScalar b' b φ.symm * (determinantScalar b b' φ * (x : K)) = x
    rw [← mul_assoc, determinantScalar_symm_mul, one_mul]
  right_inv y := by
    apply Subtype.ext
    change determinantScalar b b' φ * (determinantScalar b' b φ.symm * (y : K)) = y
    rw [← mul_assoc, determinantScalar_mul_symm, one_mul]
  map_add' x y := by
    apply Subtype.ext
    exact mul_add _ _ _
  map_smul' r x := by
    apply Subtype.ext
    change determinantScalar b b' φ * (r • (x : K)) = r • (determinantScalar b b' φ * x)
    simp only [Algebra.smul_def, mul_left_comm]

@[simp] theorem integralDeterminantEquiv_apply (b : Module.Basis ι K V)
    (b' : Module.Basis ι K W) (φ : V ≃ₗ[K] W)
    (Λ : Submodule R V) (Λ' : Submodule R W)
    (hΛ : Λ.map (φ.toLinearMap.restrictScalars R) = Λ') (x : detIdeal b Λ) :
    (integralDeterminantEquiv b b' φ Λ Λ' hΛ x : K) = determinantScalar b b' φ * x := rfl

@[simp] theorem integralDeterminantEquiv_symm_apply (b : Module.Basis ι K V)
    (b' : Module.Basis ι K W) (φ : V ≃ₗ[K] W)
    (Λ : Submodule R V) (Λ' : Submodule R W)
    (hΛ : Λ.map (φ.toLinearMap.restrictScalars R) = Λ') (y : detIdeal b' Λ') :
    ((integralDeterminantEquiv b b' φ Λ Λ' hΛ).symm y : K) =
      determinantScalar b' b φ.symm * y := rfl

/-- Exact behavior on each integral determinant generator. -/
theorem integralDeterminantEquiv_generator (b : Module.Basis ι K V)
    (b' : Module.Basis ι K W) (φ : V ≃ₗ[K] W)
    (Λ : Submodule R V) (Λ' : Submodule R W)
    (hΛ : Λ.map (φ.toLinearMap.restrictScalars R) = Λ')
    (v : ι → V) (hv : ∀ i, v i ∈ Λ) :
    (integralDeterminantEquiv b b' φ Λ Λ' hΛ
      ⟨b.det v, det_mem_detIdeal b v hv⟩ : K) = b'.det (fun i => φ (v i)) :=
  (determinantScalar_mul_det b b' φ v).symm

@[simp] theorem integralDeterminantEquiv_refl (b : Module.Basis ι K V)
    (Λ : Submodule R V) :
    integralDeterminantEquiv b b (LinearEquiv.refl K V) Λ Λ (by simp) =
      LinearEquiv.refl R (detIdeal b Λ) := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change determinantScalar b b (LinearEquiv.refl K V) * (x : K) = x
  rw [determinantScalar_refl, one_mul]

theorem lattice_map_trans (φ : V ≃ₗ[K] W) (ψ : W ≃ₗ[K] U)
    {Λ : Submodule R V} {Λ' : Submodule R W} {Λ'' : Submodule R U}
    (hφ : Λ.map (φ.toLinearMap.restrictScalars R) = Λ')
    (hψ : Λ'.map (ψ.toLinearMap.restrictScalars R) = Λ'') :
    Λ.map ((φ.trans ψ).toLinearMap.restrictScalars R) = Λ'' := by
  change Λ.map ((ψ.toLinearMap.restrictScalars R).comp
    (φ.toLinearMap.restrictScalars R)) = Λ''
  rw [Submodule.map_comp, hφ, hψ]

/-- Composition is equality of the actual integral linear equivalences. -/
theorem integralDeterminantEquiv_trans (b : Module.Basis ι K V)
    (b' : Module.Basis ι K W) (b'' : Module.Basis ι K U)
    (φ : V ≃ₗ[K] W) (ψ : W ≃ₗ[K] U)
    (Λ : Submodule R V) (Λ' : Submodule R W) (Λ'' : Submodule R U)
    (hφ : Λ.map (φ.toLinearMap.restrictScalars R) = Λ')
    (hψ : Λ'.map (ψ.toLinearMap.restrictScalars R) = Λ'') :
    integralDeterminantEquiv b b'' (φ.trans ψ) Λ Λ'' (lattice_map_trans φ ψ hφ hψ) =
      (integralDeterminantEquiv b b' φ Λ Λ' hφ).trans
        (integralDeterminantEquiv b' b'' ψ Λ' Λ'' hψ) := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change determinantScalar b b'' (φ.trans ψ) * (x : K) =
    determinantScalar b' b'' ψ * (determinantScalar b b' φ * x)
  rw [determinantScalar_trans, mul_assoc]

/-- Changing coordinates of a fixed integral lattice retains the exact basis
determinant, rather than merely its principal ideal or Picard class. -/
def integralDeterminantBasisChange (b b' : Module.Basis ι K V) (Λ : Submodule R V) :
    detIdeal b Λ ≃ₗ[R] detIdeal b' Λ :=
  integralDeterminantEquiv b b' (LinearEquiv.refl K V) Λ Λ (by simp)

@[simp] theorem integralDeterminantBasisChange_apply (b b' : Module.Basis ι K V)
    (Λ : Submodule R V) (x : detIdeal b Λ) :
    (integralDeterminantBasisChange b b' Λ x : K) = b'.det b * x := rfl

@[simp] theorem integralDeterminantBasisChange_refl (b : Module.Basis ι K V)
    (Λ : Submodule R V) :
    integralDeterminantBasisChange b b Λ = LinearEquiv.refl R (detIdeal b Λ) :=
  integralDeterminantEquiv_refl b Λ

theorem integralDeterminantBasisChange_trans (b b' b'' : Module.Basis ι K V)
    (Λ : Submodule R V) :
    integralDeterminantBasisChange b b'' Λ =
      (integralDeterminantBasisChange b b' Λ).trans
        (integralDeterminantBasisChange b' b'' Λ) := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change b''.det b * (x : K) = b''.det b' * (b'.det b * x)
  rw [← Module.Basis.det_mul_det b'' b' b, mul_assoc]

end Lattices

end ArithCoh.SerreLambda
