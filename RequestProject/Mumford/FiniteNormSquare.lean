module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.PicardGroup

/-!
# The actual finite norm square

For a finite free commutative algebra `B` over a commutative base `K`, `B`-linear
frames of `P` and `Q` construct an actual equivalence

`det_K (P ⊗[B] Q) ⊗[K] det_K B ≃ det_K P ⊗[K] det_K Q`.

Changing a frame multiplies its determinant coordinate by the determinant of
multiplication in `B`, namely the algebra norm. Multiplicativity of that norm
proves equality of the constructed maps. The auxiliary finite `K`-basis of
`B` also cancels. No determinant-line equivalence is supplied as a premise.

Over a field, finite dimensionality makes `B` Artinian and hence semilocal.
Actual invertible modules therefore admit frames. The canonical endpoint
chooses these frames internally and proves equality with the construction for
every possible frame and basis. Naturality uses the actual induced exterior
maps. A second endpoint works over any commutative base when the invertible
`B`-modules are free. Relative geometric restriction maps and base change of
the finite square are further steps in using this result for a geometric
determinant cube.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

section ExteriorCoordinates

variable {K V W : Type*} [CommRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {n : ℕ}

/-- The actual top wedge of a specified finite basis. -/
def detVector (b : Module.Basis (Fin n) K V) : ⋀[K]^n V :=
  exteriorPower.ιMulti K n b

theorem wedge_eq_det_smul (b : Module.Basis (Fin n) K V) (v : Fin n → V) :
    exteriorPower.ιMulti K n v = b.det v • detVector b := by
  have h : exteriorPower.ιMulti K n =
      b.det.smulRight (exteriorPower.ιMulti K n b) := by
    refine Module.Basis.ext_alternating b fun i hi => ?_
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change exteriorPower.ιMulti K n (b ∘ σ) =
      b.det (b ∘ σ) • exteriorPower.ιMulti K n b
    simp only [AlternatingMap.map_perm, Module.Basis.det_self, smul_assoc, one_smul]
  exact congrArg (fun f : V [⋀^Fin n]→ₗ[K] (⋀[K]^n V) => f v) h

/-- Top exterior coordinates, constructed using the universal property. -/
def detCoordinate (b : Module.Basis (Fin n) K V) : (⋀[K]^n V) ≃ₗ[K] K := by
  refine LinearEquiv.ofLinear
    (exteriorPower.alternatingMapLinearEquiv b.det)
    ((LinearMap.id : K →ₗ[K] K).smulRight (detVector b)) ?_ ?_
  · apply LinearMap.ext
    intro z
    change exteriorPower.alternatingMapLinearEquiv b.det (z • detVector b) = z
    simp [detVector, Module.Basis.det_self]
  · apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change exteriorPower.alternatingMapLinearEquiv b.det
      (exteriorPower.ιMulti K n v) • detVector b = exteriorPower.ιMulti K n v
    rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact (wedge_eq_det_smul b v).symm

@[simp] theorem detCoordinate_wedge (b : Module.Basis (Fin n) K V) (v : Fin n → V) :
    detCoordinate b (exteriorPower.ιMulti K n v) = b.det v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b.det v

@[simp] theorem detCoordinate_detVector (b : Module.Basis (Fin n) K V) :
    detCoordinate b (detVector b) = 1 := by
  rw [detVector, detCoordinate_wedge, Module.Basis.det_self]

@[simp] theorem detCoordinate_symm_apply (b : Module.Basis (Fin n) K V) (z : K) :
    (detCoordinate b).symm z = z • detVector b := rfl

theorem detCoordinate_change (b b' : Module.Basis (Fin n) K V) (x : ⋀[K]^n V) :
    detCoordinate b' x = b'.det b * detCoordinate b x := by
  calc
    detCoordinate b' x =
        detCoordinate b' (detCoordinate b x • detVector b) := by
      rw [← detCoordinate_symm_apply, LinearEquiv.symm_apply_apply]
    _ = b'.det b * detCoordinate b x := by
      simp [detVector, mul_comm]

/-- Coordinates on the tensor product of two actual top exterior powers. -/
def tensorDetCoordinate (b : Module.Basis (Fin n) K V)
    (c : Module.Basis (Fin n) K W) :
    ((⋀[K]^n V) ⊗[K] (⋀[K]^n W)) ≃ₗ[K] K :=
  (TensorProduct.congr (detCoordinate b) (detCoordinate c)).trans
    (TensorProduct.lid K K)

@[simp] theorem tensorDetCoordinate_tmul (b : Module.Basis (Fin n) K V)
    (c : Module.Basis (Fin n) K W) (x : ⋀[K]^n V) (y : ⋀[K]^n W) :
    tensorDetCoordinate b c (x ⊗ₜ[K] y) = detCoordinate b x * detCoordinate c y := rfl

theorem tensorDetCoordinate_change (b b' : Module.Basis (Fin n) K V)
    (c c' : Module.Basis (Fin n) K W)
    (z : (⋀[K]^n V) ⊗[K] (⋀[K]^n W)) :
    tensorDetCoordinate b' c' z =
      (b'.det b * c'.det c) * tensorDetCoordinate b c z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearEquiv.map_zero, mul_zero]
  | tmul x y =>
    simp only [tensorDetCoordinate_tmul, detCoordinate_change b b',
      detCoordinate_change c c']
    ring
  | add x y hx hy => simp only [LinearEquiv.map_add, hx, hy, mul_add]

end ExteriorCoordinates

section ExteriorTransport

variable {K V W : Type*} [CommRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The actual exterior map induced by a linear equivalence, with inverse
induced by its inverse. -/
def exteriorMapEquiv (n : ℕ) (u : V ≃ₗ[K] W) :
    (⋀[K]^n V) ≃ₗ[K] (⋀[K]^n W) := by
  refine LinearEquiv.ofLinear
    (exteriorPower.map n u.toLinearMap)
    (exteriorPower.map n u.symm.toLinearMap) ?_ ?_
  · rw [← exteriorPower.map_comp, LinearEquiv.comp_symm, exteriorPower.map_id]
  · rw [← exteriorPower.map_comp, LinearEquiv.symm_comp, exteriorPower.map_id]

@[simp] theorem exteriorMapEquiv_wedge (n : ℕ) (u : V ≃ₗ[K] W) (v : Fin n → V) :
    exteriorMapEquiv n u (exteriorPower.ιMulti K n v) =
      exteriorPower.ιMulti K n (fun i => u (v i)) :=
  exteriorPower.map_apply_ιMulti u.toLinearMap v

@[simp] theorem exteriorMapEquiv_detVector {n : ℕ} (b : Module.Basis (Fin n) K V)
    (u : V ≃ₗ[K] W) :
    exteriorMapEquiv n u (detVector b) = detVector (b.map u) :=
  exteriorPower.map_apply_ιMulti u.toLinearMap b

@[simp] theorem detCoordinate_exteriorMapEquiv {n : ℕ} (b : Module.Basis (Fin n) K V)
    (u : V ≃ₗ[K] W) (x : ⋀[K]^n V) :
    detCoordinate (b.map u) (exteriorMapEquiv n u x) = detCoordinate b x := by
  have hx : detCoordinate b x • detVector b = x :=
    (detCoordinate b).symm_apply_apply x
  calc
    detCoordinate (b.map u) (exteriorMapEquiv n u x) =
        detCoordinate (b.map u)
          (exteriorMapEquiv n u (detCoordinate b x • detVector b)) := by rw [hx]
    _ = detCoordinate b x := by simp

end ExteriorTransport

section RankOneFrames

variable {K B P Q : Type*} [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup P] [Module B P] [Module K P] [IsScalarTower K B P]
  [AddCommGroup Q] [Module B Q] [Module K Q] [IsScalarTower K B Q]
  {n : ℕ}

/-- The tensor frame is the tensor product of the supplied frames followed by
the multiplication equivalence `B ⊗[B] B ≃ B`. -/
def tensorFrame (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) : (P ⊗[B] Q) ≃ₗ[B] B :=
  (TensorProduct.congr e f).trans (TensorProduct.lid B B)

@[simp] theorem tensorFrame_tmul (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) (p : P) (q : Q) :
    tensorFrame e f (p ⊗ₜ[B] q) = e p * f q := rfl

/-- The actual unit by which the coordinate function changes. -/
def frameTransition (e e' : P ≃ₗ[B] B) : B := e' (e.symm 1)

theorem frame_apply_change (e e' : P ≃ₗ[B] B) (p : P) :
    e' p = frameTransition e e' * e p := by
  have hp : p = e p • e.symm 1 := by
    apply e.injective
    simp
  calc
    e' p = e' (e p • e.symm 1) := congrArg e' hp
    _ = frameTransition e e' * e p := by
      simp [frameTransition, mul_comm]

theorem frameTransition_mul_reverse (e e' : P ≃ₗ[B] B) :
    frameTransition e e' * frameTransition e' e = 1 := by
  simpa [frameTransition] using (frame_apply_change e e' (e'.symm 1)).symm

omit [Module K P] [IsScalarTower K B P] in
/-- Frame transitions are units over an arbitrary commutative base. -/
theorem frameTransition_isUnit (e e' : P ≃ₗ[B] B) : IsUnit (frameTransition e e') :=
  IsUnit.of_mul_eq_one (frameTransition e' e) (frameTransition_mul_reverse e e')

omit [Module K P] [IsScalarTower K B P] in
theorem norm_frameTransition_isUnit (e e' : P ≃ₗ[B] B) :
    IsUnit (Algebra.norm K (frameTransition e e')) :=
  (frameTransition_isUnit e e').map (Algebra.norm K)

/-- In rank one the restricted determinant of any actual `B`-linear
automorphism is the norm of its value at one. -/
theorem determinant_rankOneAutomorphism (g : B ≃ₗ[B] B) :
    LinearMap.det (g.restrictScalars K).toLinearMap = Algebra.norm K (g 1) := by
  rw [Algebra.norm_apply]
  congr 1
  apply LinearMap.ext
  intro a
  change g a = (g 1) * a
  have h := g.map_smul a (1 : B)
  simpa [smul_eq_mul, mul_comm] using h

omit [Module K P] [IsScalarTower K B P] in
/-- Thus a frame transition has precisely the multiplication determinant,
rather than an unspecified nonzero scalar. -/
theorem determinant_frameTransition (e e' : P ≃ₗ[B] B) :
    LinearMap.det ((e.symm.trans e').restrictScalars K).toLinearMap =
      Algebra.norm K (frameTransition e e') :=
  determinant_rankOneAutomorphism (e.symm.trans e')

omit [Module K P] [IsScalarTower K B P] in
theorem norm_frameTransition_ne_zero [Nontrivial K] (e e' : P ≃ₗ[B] B) :
    Algebra.norm K (frameTransition e e') ≠ 0 := by
  have h := congrArg (Algebra.norm K) (frameTransition_mul_reverse e e')
  rw [map_mul, map_one] at h
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h

theorem tensorFrame_transition (e e' : P ≃ₗ[B] B) (f f' : Q ≃ₗ[B] B) :
    frameTransition (tensorFrame e f) (tensorFrame e' f') =
      frameTransition e e' * frameTransition f f' := by
  have h : (tensorFrame e f).symm 1 = e.symm 1 ⊗ₜ[B] f.symm 1 := by
    apply (tensorFrame e f).injective
    simp
  simp [frameTransition, h]

omit [Module K P] [IsScalarTower K B P] [Module K Q] [IsScalarTower K B Q] in
/-- The norm identity that cancels the two changes of rank-one frame in the
finite determinant square. -/
theorem norm_tensorFrame_transition (e e' : P ≃ₗ[B] B) (f f' : Q ≃ₗ[B] B) :
    Algebra.norm K (frameTransition (tensorFrame e f) (tensorFrame e' f')) =
      Algebra.norm K (frameTransition e e') * Algebra.norm K (frameTransition f f') := by
  rw [tensorFrame_transition, map_mul]

/-- The `K`-basis induced by an actual `B`-linear rank-one frame. -/
def frameBasis (b : Module.Basis (Fin n) K B) (e : P ≃ₗ[B] B) :
    Module.Basis (Fin n) K P := b.map (e.symm.restrictScalars K)

@[simp] theorem frameBasis_det (b : Module.Basis (Fin n) K B)
    (e : P ≃ₗ[B] B) (v : Fin n → P) :
    (frameBasis b e).det v = b.det (fun i => e (v i)) := by
  exact b.det_map (e.symm.restrictScalars K) v

/-- Exact frame-change determinant, computed from multiplication in `B`. -/
theorem frameBasis_change_det (b : Module.Basis (Fin n) K B) (e e' : P ≃ₗ[B] B) :
    (frameBasis b e').det (frameBasis b e) = Algebra.norm K (frameTransition e e') := by
  rw [frameBasis_det]
  have h : (fun i => e' (frameBasis b e i)) =
      (Algebra.lmul K B (frameTransition e e')) ∘ b := by
    funext i
    simpa [frameBasis] using frame_apply_change e e' (e.symm (b i))
  rw [h, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  rfl

theorem frameBasis_base_change_det (b b' : Module.Basis (Fin n) K B)
    (e : P ≃ₗ[B] B) : (frameBasis b' e).det (frameBasis b e) = b'.det b := by
  rw [frameBasis_det b' e]
  congr 1
  funext i
  change e (e.symm (b i)) = b i
  exact e.apply_symm_apply (b i)

/-- The actual finite norm square. Its normalization sends the tensor of the
top wedge of the tensor frame and the top wedge of `B` to the tensor of the
top wedges of the two individual frames. -/
def finiteNormSquare (b : Module.Basis (Fin n) K B)
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :
    ((⋀[K]^n (P ⊗[B] Q)) ⊗[K] (⋀[K]^n B)) ≃ₗ[K]
      ((⋀[K]^n P) ⊗[K] (⋀[K]^n Q)) :=
  (tensorDetCoordinate (frameBasis b (tensorFrame e f)) b).trans
    (tensorDetCoordinate (frameBasis b e) (frameBasis b f)).symm

@[simp] theorem finiteNormSquare_coordinate (b : Module.Basis (Fin n) K B)
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B)
    (z : (⋀[K]^n (P ⊗[B] Q)) ⊗[K] (⋀[K]^n B)) :
    tensorDetCoordinate (frameBasis b e) (frameBasis b f) (finiteNormSquare b e f z) =
      tensorDetCoordinate (frameBasis b (tensorFrame e f)) b z := by
  simp [finiteNormSquare]

/-- Normalization on the actual determinant generator, with no chosen line map. -/
theorem finiteNormSquare_generator (b : Module.Basis (Fin n) K B)
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :
    finiteNormSquare b e f
      (detVector (frameBasis b (tensorFrame e f)) ⊗ₜ[K] detVector b) =
      detVector (frameBasis b e) ⊗ₜ[K] detVector (frameBasis b f) := by
  apply (tensorDetCoordinate (frameBasis b e) (frameBasis b f)).injective
  simp

/-- Equality of actual maps for arbitrary changes of both `B`-linear frames. -/
theorem finiteNormSquare_frame_independent (b : Module.Basis (Fin n) K B)
    (e e' : P ≃ₗ[B] B) (f f' : Q ≃ₗ[B] B) :
    finiteNormSquare b e' f' = finiteNormSquare b e f := by
  apply LinearEquiv.ext
  intro z
  apply (tensorDetCoordinate (frameBasis b e') (frameBasis b f')).injective
  rw [finiteNormSquare_coordinate]
  rw [tensorDetCoordinate_change (frameBasis b e) (frameBasis b e')
    (frameBasis b f) (frameBasis b f')]
  rw [finiteNormSquare_coordinate]
  rw [tensorDetCoordinate_change (frameBasis b (tensorFrame e f))
    (frameBasis b (tensorFrame e' f')) b b]
  rw [frameBasis_change_det, frameBasis_change_det, frameBasis_change_det,
    norm_tensorFrame_transition, Module.Basis.det_self, mul_one]

/-- The auxiliary `K`-basis of the finite algebra also cancels in the square. -/
theorem finiteNormSquare_basis_independent (b b' : Module.Basis (Fin n) K B)
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :
    finiteNormSquare b' e f = finiteNormSquare b e f := by
  apply LinearEquiv.ext
  intro z
  apply (tensorDetCoordinate (frameBasis b' e) (frameBasis b' f)).injective
  rw [finiteNormSquare_coordinate]
  rw [tensorDetCoordinate_change (frameBasis b e) (frameBasis b' e)
    (frameBasis b f) (frameBasis b' f)]
  rw [finiteNormSquare_coordinate]
  rw [tensorDetCoordinate_change (frameBasis b (tensorFrame e f))
    (frameBasis b' (tensorFrame e f)) b b']
  rw [frameBasis_base_change_det, frameBasis_base_change_det, frameBasis_base_change_det]

end RankOneFrames

section Naturality

variable {K B P Q P' Q' : Type*} [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup P] [Module B P] [Module K P] [IsScalarTower K B P]
  [AddCommGroup Q] [Module B Q] [Module K Q] [IsScalarTower K B Q]
  [AddCommGroup P'] [Module B P'] [Module K P'] [IsScalarTower K B P']
  [AddCommGroup Q'] [Module B Q'] [Module K Q'] [IsScalarTower K B Q']
  {n : ℕ}

/-- The actual source transport, using the induced exterior map of the tensor
product of the two module equivalences. -/
def sourceTransport (u : P ≃ₗ[B] P') (v : Q ≃ₗ[B] Q') :
    ((⋀[K]^n (P ⊗[B] Q)) ⊗[K] (⋀[K]^n B)) ≃ₗ[K]
      ((⋀[K]^n (P' ⊗[B] Q')) ⊗[K] (⋀[K]^n B)) :=
  TensorProduct.congr
    (exteriorMapEquiv n ((TensorProduct.congr u v).restrictScalars K))
    (LinearEquiv.refl K (⋀[K]^n B))

/-- The actual target transport, using the two induced exterior maps. -/
def targetTransport (u : P ≃ₗ[B] P') (v : Q ≃ₗ[B] Q') :
    ((⋀[K]^n P) ⊗[K] (⋀[K]^n Q)) ≃ₗ[K]
      ((⋀[K]^n P') ⊗[K] (⋀[K]^n Q')) :=
  TensorProduct.congr (exteriorMapEquiv n (u.restrictScalars K))
    (exteriorMapEquiv n (v.restrictScalars K))

theorem frameBasis_transport (b : Module.Basis (Fin n) K B)
    (e' : P' ≃ₗ[B] B) (u : P ≃ₗ[B] P') :
    (frameBasis b (u.trans e')).map (u.restrictScalars K) = frameBasis b e' := by
  ext i
  simp [frameBasis]

theorem frameCoordinate_transport (b : Module.Basis (Fin n) K B)
    (e' : P' ≃ₗ[B] B) (u : P ≃ₗ[B] P') (x : ⋀[K]^n P) :
    detCoordinate (frameBasis b e') (exteriorMapEquiv n (u.restrictScalars K) x) =
      detCoordinate (frameBasis b (u.trans e')) x := by
  rw [← frameBasis_transport b e' u]
  exact detCoordinate_exteriorMapEquiv (frameBasis b (u.trans e'))
    (u.restrictScalars K) x

theorem tensorFrame_transport (e' : P' ≃ₗ[B] B) (f' : Q' ≃ₗ[B] B)
    (u : P ≃ₗ[B] P') (v : Q ≃ₗ[B] Q') :
    tensorFrame (u.trans e') (v.trans f') =
      (TensorProduct.congr u v).trans (tensorFrame e' f') := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro p q
  simp

theorem targetCoordinate_transport (b : Module.Basis (Fin n) K B)
    (e' : P' ≃ₗ[B] B) (f' : Q' ≃ₗ[B] B)
    (u : P ≃ₗ[B] P') (v : Q ≃ₗ[B] Q')
    (z : (⋀[K]^n P) ⊗[K] (⋀[K]^n Q)) :
    tensorDetCoordinate (frameBasis b e') (frameBasis b f') (targetTransport u v z) =
      tensorDetCoordinate (frameBasis b (u.trans e')) (frameBasis b (v.trans f')) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearEquiv.map_zero]
  | tmul x y => simp [targetTransport, frameCoordinate_transport]
  | add x y hx hy => simp only [LinearEquiv.map_add, hx, hy]

omit [Module K Q] [IsScalarTower K B Q] [Module K Q'] [IsScalarTower K B Q'] in
theorem sourceCoordinate_transport (b : Module.Basis (Fin n) K B)
    (e' : P' ≃ₗ[B] B) (f' : Q' ≃ₗ[B] B)
    (u : P ≃ₗ[B] P') (v : Q ≃ₗ[B] Q')
    (z : (⋀[K]^n (P ⊗[B] Q)) ⊗[K] (⋀[K]^n B)) :
    tensorDetCoordinate (frameBasis b (tensorFrame e' f')) b (sourceTransport u v z) =
      tensorDetCoordinate (frameBasis b (tensorFrame (u.trans e') (v.trans f'))) b z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearEquiv.map_zero]
  | tmul x y =>
    simp only [sourceTransport, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      tensorDetCoordinate_tmul, frameCoordinate_transport]
    rw [tensorFrame_transport]
  | add x y hx hy => simp only [LinearEquiv.map_add, hx, hy]

/-- The finite norm square commutes with arbitrary actual module equivalences;
both sides use exterior maps, not a supplied determinant-line map. -/
theorem finiteNormSquare_natural (b : Module.Basis (Fin n) K B)
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B)
    (e' : P' ≃ₗ[B] B) (f' : Q' ≃ₗ[B] B)
    (u : P ≃ₗ[B] P') (v : Q ≃ₗ[B] Q') :
    (finiteNormSquare b e f).trans (targetTransport u v) =
      (sourceTransport u v).trans (finiteNormSquare b e' f') := by
  rw [← finiteNormSquare_frame_independent b e (u.trans e') f (v.trans f')]
  apply LinearEquiv.ext
  intro z
  apply (tensorDetCoordinate (frameBasis b e') (frameBasis b f')).injective
  change tensorDetCoordinate (frameBasis b e') (frameBasis b f')
      (targetTransport u v (finiteNormSquare b (u.trans e') (v.trans f') z)) =
    tensorDetCoordinate (frameBasis b e') (frameBasis b f')
      (finiteNormSquare b e' f' (sourceTransport u v z))
  rw [targetCoordinate_transport, finiteNormSquare_coordinate,
    finiteNormSquare_coordinate, sourceCoordinate_transport]

end Naturality

section FreeCanonical

variable {K B P Q P' Q' : Type*} [CommRing K] [CommRing B] [Algebra K B]
  [AddCommGroup P] [Module B P] [Module K P] [IsScalarTower K B P]
  [AddCommGroup Q] [Module B Q] [Module K Q] [IsScalarTower K B Q]
  [AddCommGroup P'] [Module B P'] [Module K P'] [IsScalarTower K B P']
  [AddCommGroup Q'] [Module B Q'] [Module K Q'] [IsScalarTower K B Q']
  {n : ℕ}

omit [Module K P] [IsScalarTower K B P] in
/-- Freeness and actual invertibility yield an actual rank-one frame over any
commutative algebra, without a supplied generator. -/
def freeInvertibleFrame [Module.Free B P] [Module.Invertible B P] : P ≃ₗ[B] B :=
  (Module.Invertible.free_iff_linearEquiv.mp inferInstance).some

/-- The actual finite norm square over a commutative base for free invertible
modules. Finite freeness of the algebra is retained as its finite basis. -/
def finiteNormSquareFree (b : Module.Basis (Fin n) K B)
    [Module.Free B P] [Module.Invertible B P]
    [Module.Free B Q] [Module.Invertible B Q] :
    ((⋀[K]^n (P ⊗[B] Q)) ⊗[K] (⋀[K]^n B)) ≃ₗ[K]
      ((⋀[K]^n P) ⊗[K] (⋀[K]^n Q)) :=
  finiteNormSquare b (freeInvertibleFrame (P := P)) (freeInvertibleFrame (P := Q))

theorem finiteNormSquareFree_eq (b : Module.Basis (Fin n) K B)
    [Module.Free B P] [Module.Invertible B P]
    [Module.Free B Q] [Module.Invertible B Q]
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :
    finiteNormSquareFree (P := P) (Q := Q) b = finiteNormSquare b e f :=
  finiteNormSquare_frame_independent b e freeInvertibleFrame f freeInvertibleFrame

theorem finiteNormSquareFree_basis_independent (b b' : Module.Basis (Fin n) K B)
    [Module.Free B P] [Module.Invertible B P]
    [Module.Free B Q] [Module.Invertible B Q] :
    finiteNormSquareFree (P := P) (Q := Q) b' = finiteNormSquareFree b :=
  finiteNormSquare_basis_independent b b' _ _

theorem finiteNormSquareFree_eq_all (b b' : Module.Basis (Fin n) K B)
    [Module.Free B P] [Module.Invertible B P]
    [Module.Free B Q] [Module.Invertible B Q]
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :
    finiteNormSquareFree (P := P) (Q := Q) b = finiteNormSquare b' e f := by
  rw [finiteNormSquareFree_eq b e f, finiteNormSquare_basis_independent b b' e f]

/-- The commutative-base free endpoint is natural for the actual induced
exterior maps of arbitrary equivalences of free invertible modules. -/
theorem finiteNormSquareFree_natural (b : Module.Basis (Fin n) K B)
    [Module.Free B P] [Module.Invertible B P]
    [Module.Free B Q] [Module.Invertible B Q]
    [Module.Free B P'] [Module.Invertible B P']
    [Module.Free B Q'] [Module.Invertible B Q']
    (u : P ≃ₗ[B] P') (v : Q ≃ₗ[B] Q') :
    (finiteNormSquareFree (P := P) (Q := Q) b).trans (targetTransport u v) =
      (sourceTransport u v).trans (finiteNormSquareFree (P := P') (Q := Q') b) :=
  finiteNormSquare_natural b _ _ _ _ u v

end FreeCanonical

section Canonical

variable {K B P Q P' Q' : Type*} [Field K] [CommRing B] [Algebra K B]
  [AddCommGroup P] [Module B P] [Module K P] [IsScalarTower K B P]
  [AddCommGroup Q] [Module B Q] [Module K Q] [IsScalarTower K B Q]
  [AddCommGroup P'] [Module B P'] [Module K P'] [IsScalarTower K B P']
  [AddCommGroup Q'] [Module B Q'] [Module K Q'] [IsScalarTower K B Q']
  {n : ℕ}

/-- A finite dimensional algebra over a field is Artinian. The supplied finite
basis produces the finiteness instance, rather than assuming Artinianity. -/
theorem isArtinianRing_of_basis (b : Module.Basis (Fin n) K B) : IsArtinianRing B := by
  letI : Module.Finite K B := Module.Finite.of_basis b
  exact IsArtinianRing.of_finite K B

omit [Module K P] [IsScalarTower K B P] in
/-- Actual invertibility over a finite field algebra supplies an actual frame:
Artinianity implies semilocality, whose Picard group is trivial. -/
theorem nonempty_invertible_frame (b : Module.Basis (Fin n) K B)
    [Module.Invertible B P] : Nonempty (P ≃ₗ[B] B) := by
  letI : IsArtinianRing B := isArtinianRing_of_basis b
  exact Module.Invertible.free_iff_linearEquiv.mp inferInstance

omit [Module K P] [IsScalarTower K B P] in
/-- An internally chosen frame from actual invertibility. Independence is
proved on the resulting square, so this choice is not a normalization premise. -/
def invertibleFrame (b : Module.Basis (Fin n) K B) [Module.Invertible B P] :
    P ≃ₗ[B] B := (nonempty_invertible_frame (P := P) b).some

/-- The canonical finite norm square for actual invertible modules. Only a
finite basis of the algebra remains as an auxiliary construction input. -/
def finiteNormSquareCanonical (b : Module.Basis (Fin n) K B)
    [Module.Invertible B P] [Module.Invertible B Q] :
    ((⋀[K]^n (P ⊗[B] Q)) ⊗[K] (⋀[K]^n B)) ≃ₗ[K]
      ((⋀[K]^n P) ⊗[K] (⋀[K]^n Q)) :=
  finiteNormSquare b (invertibleFrame (P := P) b) (invertibleFrame (P := Q) b)

/-- The canonical endpoint equals the explicitly normalized construction for
every pair of actual frames, including ones unrelated to the internal choices. -/
theorem finiteNormSquareCanonical_eq (b : Module.Basis (Fin n) K B)
    [Module.Invertible B P] [Module.Invertible B Q]
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :
    finiteNormSquareCanonical (P := P) (Q := Q) b = finiteNormSquare b e f :=
  finiteNormSquare_frame_independent b e (invertibleFrame b) f (invertibleFrame b)

theorem finiteNormSquareCanonical_basis_independent (b b' : Module.Basis (Fin n) K B)
    [Module.Invertible B P] [Module.Invertible B Q] :
    finiteNormSquareCanonical (P := P) (Q := Q) b' = finiteNormSquareCanonical b := by
  rw [finiteNormSquareCanonical_eq b' (invertibleFrame (P := P) b)
    (invertibleFrame (P := Q) b), finiteNormSquareCanonical_eq b
    (invertibleFrame (P := P) b) (invertibleFrame (P := Q) b)]
  exact finiteNormSquare_basis_independent b b' _ _

/-- Equality with every explicitly framed construction using any other finite
basis as well. -/
theorem finiteNormSquareCanonical_eq_all (b b' : Module.Basis (Fin n) K B)
    [Module.Invertible B P] [Module.Invertible B Q]
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :
    finiteNormSquareCanonical (P := P) (Q := Q) b = finiteNormSquare b' e f := by
  rw [finiteNormSquareCanonical_eq b e f, finiteNormSquare_basis_independent b b' e f]

/-- Naturality for actual invertible modules, with no supplied rank-one frames
and no determinant-line map premise. -/
theorem finiteNormSquareCanonical_natural (b : Module.Basis (Fin n) K B)
    [Module.Invertible B P] [Module.Invertible B Q]
    [Module.Invertible B P'] [Module.Invertible B Q']
    (u : P ≃ₗ[B] P') (v : Q ≃ₗ[B] Q') :
    (finiteNormSquareCanonical (P := P) (Q := Q) b).trans (targetTransport u v) =
      (sourceTransport u v).trans (finiteNormSquareCanonical (P := P') (Q := Q') b) :=
  finiteNormSquare_natural b _ _ _ _ u v

end Canonical

end ArithCoh.Mumford.FiniteNormSquare
