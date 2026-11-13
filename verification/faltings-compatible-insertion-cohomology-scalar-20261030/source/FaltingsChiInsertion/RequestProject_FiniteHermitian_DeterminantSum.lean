module

public import RequestProject.FiniteHermitian.AcyclicTransport
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Ordered finite determinant sums and successive acyclic elimination

The order in each cochain degree is the `V` summand followed by the `W`
summand. Product bases are reindexed by `finSumFinEquiv`, so this order is
also the order of the actual top exterior generators. Coordinates on the
actual exterior powers and tensor/dual lines construct the equivalences;
no determinant-line equivalence or determinant identity is assumed.

The factorization sends the ordered sum generator to the tensor product of
the two cochain determinant generators. The block determinant identity
proves that this map is independent of all four cochain bases. These are
ordinary complex tensor lines: regrouping uses ordinary tensor symmetry,
without a Koszul factor. No graded/Koszul adapter, global graded determinant
functor, or comparison with an integral determinant functor is asserted.

For actual invertible differentials, the contraction of their product is
the tensor product contraction after this factorization. Eliminating the
two blocks in either order gives that same linear map. No harmonic
determinant identification or analytic torsion is used or claimed.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.FiniteHermitian

-- Use the proved coordinate API rather than unfolding exterior/tensor quotient implementations.
attribute [local irreducible] detCoordinate detLineCoordinate acyclicTrivialization

section TensorCoordinates

variable {A B : Type*} [AddCommMonoid A] [Module ℂ A]
  [AddCommMonoid B] [Module ℂ B]

/-- Tensor coordinates are formed by actual tensor congruence and the scalar unitor. -/
def tensorLineCoordinate (a : A ≃ₗ[ℂ] ℂ) (b : B ≃ₗ[ℂ] ℂ) :
    A ⊗[ℂ] B ≃ₗ[ℂ] ℂ :=
  (TensorProduct.congr a b).trans (TensorProduct.lid ℂ ℂ)

@[simp] theorem tensorLineCoordinate_tmul
    (a : A ≃ₗ[ℂ] ℂ) (b : B ≃ₗ[ℂ] ℂ) (x : A) (y : B) :
    tensorLineCoordinate a b (x ⊗ₜ[ℂ] y) = a x * b y := by
  simp [tensorLineCoordinate, smul_eq_mul]

/-- The tensor contraction of two scalar-valued linear maps. -/
def tensorContraction (f : A →ₗ[ℂ] ℂ) (g : B →ₗ[ℂ] ℂ) :
    A ⊗[ℂ] B →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map f g)

@[simp] theorem tensorContraction_tmul
    (f : A →ₗ[ℂ] ℂ) (g : B →ₗ[ℂ] ℂ) (x : A) (y : B) :
    tensorContraction f g (x ⊗ₜ[ℂ] y) = f x * g y := by
  simp [tensorContraction, smul_eq_mul]

/-- Eliminate the first tensor factor, retaining the actual second line. -/
def tensorEliminateLeft (f : A →ₗ[ℂ] ℂ) : A ⊗[ℂ] B →ₗ[ℂ] B :=
  (TensorProduct.lid ℂ B).toLinearMap.comp
    (TensorProduct.map f (LinearMap.id : B →ₗ[ℂ] B))

/-- Eliminate the second tensor factor, retaining the actual first line. -/
def tensorEliminateRight (g : B →ₗ[ℂ] ℂ) : A ⊗[ℂ] B →ₗ[ℂ] A :=
  (TensorProduct.rid ℂ A).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) g)

@[simp] theorem tensorEliminateLeft_tmul (f : A →ₗ[ℂ] ℂ) (x : A) (y : B) :
    tensorEliminateLeft f (x ⊗ₜ[ℂ] y) = f x • y := by
  simp [tensorEliminateLeft]

@[simp] theorem tensorEliminateRight_tmul (g : B →ₗ[ℂ] ℂ) (x : A) (y : B) :
    tensorEliminateRight g (x ⊗ₜ[ℂ] y) = g y • x := by
  simp [tensorEliminateRight]

theorem tensorEliminateLeft_then_contract (f : A →ₗ[ℂ] ℂ) (g : B →ₗ[ℂ] ℂ) :
    g.comp (tensorEliminateLeft f) = tensorContraction f g := by
  apply TensorProduct.ext'
  intro x y
  simp [smul_eq_mul]

theorem tensorEliminateRight_then_contract (f : A →ₗ[ℂ] ℂ) (g : B →ₗ[ℂ] ℂ) :
    f.comp (tensorEliminateRight g) = tensorContraction f g := by
  apply TensorProduct.ext'
  intro x y
  simp [smul_eq_mul, mul_comm]

end TensorCoordinates

section OrderedBases

variable {n m : ℕ} {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Concatenate vectors with the `V` entries first and the `W` entries second. -/
def orderedSumFamily (v : Fin n → V) (w : Fin m → W) : Fin (n + m) → V × W :=
  fun i => Sum.elim (fun j => (v j, 0)) (fun j => (0, w j))
    (finSumFinEquiv.symm i)

/-- The product basis, genuinely indexed by `Fin (n + m)` in summand order. -/
def orderedSumBasis (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) : Module.Basis (Fin (n + m)) ℂ (V × W) :=
  (b.prod c).reindex finSumFinEquiv

@[simp] theorem orderedSumBasis_apply (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) (i : Fin (n + m)) :
    orderedSumBasis b c i = orderedSumFamily b c i := by
  simp only [orderedSumBasis, Module.Basis.reindex_apply, Module.Basis.prod_apply,
    orderedSumFamily, Function.comp_def, LinearMap.inl_apply, LinearMap.inr_apply]

theorem orderedSumBasis_coe (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) :
    (orderedSumBasis b c : Fin (n + m) → V × W) = orderedSumFamily b c := by
  funext i
  exact orderedSumBasis_apply b c i

@[simp] theorem orderedSumBasis_castAdd (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) (i : Fin n) :
    orderedSumBasis b c (Fin.castAdd m i) = (b i, 0) := by
  simp [orderedSumFamily]

@[simp] theorem orderedSumBasis_natAdd (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) (j : Fin m) :
    orderedSumBasis b c (Fin.natAdd n j) = (0, c j) := by
  simp [orderedSumFamily]

/-- The determinant identity is proved from the actual block coordinate matrix. -/
theorem orderedSumBasis_det_family (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) (v : Fin n → V) (w : Fin m → W) :
    (orderedSumBasis b c).det (orderedSumFamily v w) = b.det v * c.det w := by
  have h : (b.prod c).toMatrix (orderedSumFamily v w ∘ finSumFinEquiv) =
      Matrix.fromBlocks (b.toMatrix v) 0 0 (c.toMatrix w) := by
    ext i j
    cases i <;> cases j <;>
      simp [Module.Basis.toMatrix_apply, orderedSumFamily]
  calc
    (orderedSumBasis b c).det (orderedSumFamily v w) =
        (b.prod c).det (orderedSumFamily v w ∘ finSumFinEquiv) :=
      Module.Basis.det_reindex (b.prod c) (orderedSumFamily v w) finSumFinEquiv
    _ = (Matrix.fromBlocks (b.toMatrix v) 0 0 (c.toMatrix w)).det := by
      rw [Module.Basis.det_apply, h]
    _ = b.det v * c.det w := by
      simp only [Matrix.det_fromBlocks_zero₂₁, Module.Basis.det_apply]

/-- Change of ordered product bases has the product of the two transition determinants. -/
theorem orderedSumBasis_det_basis (b b' : Module.Basis (Fin n) ℂ V)
    (c c' : Module.Basis (Fin m) ℂ W) :
    (orderedSumBasis b c).det (orderedSumBasis b' c') = b.det b' * c.det c' := by
  rw [orderedSumBasis_coe]
  exact orderedSumBasis_det_family b c b' c'

end OrderedBases

section GeneratorExtensionality

variable {n m : ℕ} {V W N : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommMonoid N] [Module ℂ N]

/-- Equality on the top exterior generator is equality of actual linear maps. -/
theorem detExterior_linearMap_ext (b : Module.Basis (Fin n) ℂ V)
    {f g : (⋀[ℂ]^n V) →ₗ[ℂ] N} (h : f (detVector b) = g (detVector b)) : f = g := by
  apply LinearMap.ext
  intro x
  calc
    f x = f (detCoordinate b x • detVector b) :=
      congrArg f (detVector_reconstruct b x).symm
    _ = g (detCoordinate b x • detVector b) := by rw [map_smul, map_smul, h]
    _ = g x := congrArg g (detVector_reconstruct b x)

/-- Equality on a cochain determinant generator is equality of actual linear maps. -/
theorem detLine_linearMap_ext (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) {f g : DetLine n m V W →ₗ[ℂ] N}
    (h : f (detLineVector b c) = g (detLineVector b c)) : f = g := by
  apply LinearMap.ext
  intro t
  calc
    f t = f (detLineCoordinate b c t • detLineVector b c) :=
      congrArg f (detLineVector_reconstruct b c t).symm
    _ = g (detLineCoordinate b c t • detLineVector b c) := by
      rw [map_smul, map_smul, h]
    _ = g t := congrArg g (detLineVector_reconstruct b c t)

end GeneratorExtensionality

section ExteriorFactorization

variable {n m : ℕ} {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Actual ordered top-exterior factorization constructed from exterior coordinates. -/
def detExteriorSum (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) :
    (⋀[ℂ]^(n + m) (V × W)) ≃ₗ[ℂ] ((⋀[ℂ]^n V) ⊗[ℂ] (⋀[ℂ]^m W)) :=
  (detCoordinate (orderedSumBasis b c)).trans
    (tensorLineCoordinate (A := ⋀[ℂ]^n V) (B := ⋀[ℂ]^m W)
      (detCoordinate b) (detCoordinate c)).symm

theorem detExteriorSum_coordinates (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) (x : ⋀[ℂ]^(n + m) (V × W)) :
    tensorLineCoordinate (A := ⋀[ℂ]^n V) (B := ⋀[ℂ]^m W)
        (detCoordinate b) (detCoordinate c) (detExteriorSum b c x) =
      detCoordinate (orderedSumBasis b c) x := by
  simp only [detExteriorSum, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

@[simp] theorem detExteriorSum_detVector (b : Module.Basis (Fin n) ℂ V)
    (c : Module.Basis (Fin m) ℂ W) :
    detExteriorSum b c (detVector (orderedSumBasis b c)) =
      detVector b ⊗ₜ[ℂ] detVector c := by
  apply (tensorLineCoordinate (A := ⋀[ℂ]^n V) (B := ⋀[ℂ]^m W)
    (detCoordinate b) (detCoordinate c)).injective
  simp only [detExteriorSum_coordinates, detCoordinate_detVector,
    tensorLineCoordinate_tmul, one_mul]

theorem detExteriorSum_basis_independent (b b' : Module.Basis (Fin n) ℂ V)
    (c c' : Module.Basis (Fin m) ℂ W) :
    detExteriorSum b c = detExteriorSum b' c' := by
  apply LinearEquiv.toLinearMap_injective
  apply detExterior_linearMap_ext (N := (⋀[ℂ]^n V) ⊗[ℂ] (⋀[ℂ]^m W))
    (orderedSumBasis b c) (f := (detExteriorSum b c).toLinearMap)
    (g := (detExteriorSum b' c').toLinearMap)
  simp only [LinearEquiv.coe_coe]
  apply (tensorLineCoordinate (A := ⋀[ℂ]^n V) (B := ⋀[ℂ]^m W)
    (detCoordinate b') (detCoordinate c')).injective
  rw [detExteriorSum_detVector, tensorLineCoordinate_tmul, detExteriorSum_coordinates]
  simp only [detCoordinate_apply_detVector, orderedSumBasis_det_basis]

end ExteriorFactorization

section CochainFactorization

variable {n₀ n₁ m₀ m₁ : ℕ} {V₀ V₁ W₀ W₁ : Type*}
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]

/-- Actual ordinary determinant-line factorization, with `V` before `W` in each degree. -/
def detLineSum (b₀ : Module.Basis (Fin n₀) ℂ V₀)
    (b₁ : Module.Basis (Fin n₁) ℂ V₁) (c₀ : Module.Basis (Fin m₀) ℂ W₀)
    (c₁ : Module.Basis (Fin m₁) ℂ W₁) :
    DetLine (n₀ + m₀) (n₁ + m₁) (V₀ × W₀) (V₁ × W₁) ≃ₗ[ℂ]
      (DetLine n₀ n₁ V₀ V₁ ⊗[ℂ] DetLine m₀ m₁ W₀ W₁) :=
  (detLineCoordinate (orderedSumBasis b₀ c₀) (orderedSumBasis b₁ c₁)).trans
    (tensorLineCoordinate (A := DetLine n₀ n₁ V₀ V₁) (B := DetLine m₀ m₁ W₀ W₁)
      (detLineCoordinate b₀ b₁) (detLineCoordinate c₀ c₁)).symm

theorem detLineSum_coordinates (b₀ : Module.Basis (Fin n₀) ℂ V₀)
    (b₁ : Module.Basis (Fin n₁) ℂ V₁) (c₀ : Module.Basis (Fin m₀) ℂ W₀)
    (c₁ : Module.Basis (Fin m₁) ℂ W₁)
    (t : DetLine (n₀ + m₀) (n₁ + m₁) (V₀ × W₀) (V₁ × W₁)) :
    tensorLineCoordinate (A := DetLine n₀ n₁ V₀ V₁) (B := DetLine m₀ m₁ W₀ W₁)
        (detLineCoordinate b₀ b₁) (detLineCoordinate c₀ c₁)
        (detLineSum b₀ b₁ c₀ c₁ t) =
      detLineCoordinate (orderedSumBasis b₀ c₀) (orderedSumBasis b₁ c₁) t := by
  simp only [detLineSum, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

/-- The generator formula fixes both summand order and the ordinary tensor convention. -/
@[simp] theorem detLineSum_detLineVector (b₀ : Module.Basis (Fin n₀) ℂ V₀)
    (b₁ : Module.Basis (Fin n₁) ℂ V₁) (c₀ : Module.Basis (Fin m₀) ℂ W₀)
    (c₁ : Module.Basis (Fin m₁) ℂ W₁) :
    detLineSum b₀ b₁ c₀ c₁
        (detLineVector (orderedSumBasis b₀ c₀) (orderedSumBasis b₁ c₁)) =
      detLineVector b₀ b₁ ⊗ₜ[ℂ] detLineVector c₀ c₁ := by
  apply (tensorLineCoordinate (A := DetLine n₀ n₁ V₀ V₁) (B := DetLine m₀ m₁ W₀ W₁)
    (detLineCoordinate b₀ b₁)
    (detLineCoordinate c₀ c₁)).injective
  simp only [detLineSum_coordinates, detLineCoordinate_detLineVector,
    tensorLineCoordinate_tmul, one_mul]

/-- All four bases may change independently; the actual line equivalence is unchanged. -/
theorem detLineSum_basis_independent (b₀ b₀' : Module.Basis (Fin n₀) ℂ V₀)
    (b₁ b₁' : Module.Basis (Fin n₁) ℂ V₁) (c₀ c₀' : Module.Basis (Fin m₀) ℂ W₀)
    (c₁ c₁' : Module.Basis (Fin m₁) ℂ W₁) :
    detLineSum b₀ b₁ c₀ c₁ = detLineSum b₀' b₁' c₀' c₁' := by
  apply LinearEquiv.toLinearMap_injective
  apply detLine_linearMap_ext (N := DetLine n₀ n₁ V₀ V₁ ⊗[ℂ] DetLine m₀ m₁ W₀ W₁)
    (orderedSumBasis b₀ c₀) (orderedSumBasis b₁ c₁)
    (f := (detLineSum b₀ b₁ c₀ c₁).toLinearMap)
    (g := (detLineSum b₀' b₁' c₀' c₁').toLinearMap)
  simp only [LinearEquiv.coe_coe]
  apply (tensorLineCoordinate (A := DetLine n₀ n₁ V₀ V₁) (B := DetLine m₀ m₁ W₀ W₁)
    (detLineCoordinate b₀' b₁')
    (detLineCoordinate c₀' c₁')).injective
  rw [detLineSum_detLineVector, tensorLineCoordinate_tmul, detLineSum_coordinates]
  simp only [detLineVector, detLineCoordinate_apply_tmul, LinearEquiv.coe_coe,
    detCoordinate_apply_detVector, orderedSumBasis_det_basis]
  exact mul_mul_mul_comm _ _ _ _

end CochainFactorization

section AcyclicSum

variable {n m : ℕ} {V₀ V₁ W₀ W₁ : Type*}
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]

/-- The product differential determinant is computed from its block matrix. -/
theorem differentialDeterminant_orderedSum (b₀ : Module.Basis (Fin n) ℂ V₀)
    (b₁ : Module.Basis (Fin n) ℂ V₁) (c₀ : Module.Basis (Fin m) ℂ W₀)
    (c₁ : Module.Basis (Fin m) ℂ W₁) (d : V₀ ≃ₗ[ℂ] V₁) (e : W₀ ≃ₗ[ℂ] W₁) :
    differentialDeterminant (orderedSumBasis b₀ c₀) (orderedSumBasis b₁ c₁)
        (d.prodCongr e) =
      differentialDeterminant b₀ b₁ d * differentialDeterminant c₀ c₁ e := by
  have h : (fun i => (d.prodCongr e) (orderedSumBasis b₀ c₀ i)) =
      orderedSumFamily (fun i => d (b₀ i)) (fun i => e (c₀ i)) := by
    funext i
    rw [orderedSumBasis_apply]
    cases h : finSumFinEquiv.symm i with
    | inl j => simp [orderedSumFamily, h, LinearEquiv.prodCongr_apply]
    | inr j => simp [orderedSumFamily, h, LinearEquiv.prodCongr_apply]
  unfold differentialDeterminant
  rw [h]
  exact orderedSumBasis_det_family b₁ c₁ (fun i => d (b₀ i)) (fun i => e (c₀ i))

/-- The actual contraction commutes with the actual determinant-line factorization. -/
theorem acyclicContraction_orderedSum (b₀ : Module.Basis (Fin n) ℂ V₀)
    (b₁ : Module.Basis (Fin n) ℂ V₁) (c₀ : Module.Basis (Fin m) ℂ W₀)
    (c₁ : Module.Basis (Fin m) ℂ W₁) (d : V₀ ≃ₗ[ℂ] V₁) (e : W₀ ≃ₗ[ℂ] W₁) :
    acyclicContraction (n := n + m) (d.prodCongr e) =
      (tensorContraction (acyclicContraction (n := n) d)
        (acyclicContraction (n := m) e)).comp (detLineSum b₀ b₁ c₀ c₁).toLinearMap := by
  apply detLine_linearMap_ext (N := ℂ)
    (orderedSumBasis b₀ c₀) (orderedSumBasis b₁ c₁)
    (f := acyclicContraction (n := n + m) (d.prodCongr e))
    (g := (tensorContraction (acyclicContraction (n := n) d)
      (acyclicContraction (n := m) e)).comp (detLineSum b₀ b₁ c₀ c₁).toLinearMap)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, detLineSum_detLineVector,
    tensorContraction_tmul, acyclicContraction_detLineVector]
  exact differentialDeterminant_orderedSum b₀ b₁ c₀ c₁ d e

/-- Compatibility also holds as an equality of actual line equivalences. -/
theorem acyclicTrivialization_orderedSum (b₀ : Module.Basis (Fin n) ℂ V₀)
    (b₁ : Module.Basis (Fin n) ℂ V₁) (c₀ : Module.Basis (Fin m) ℂ W₀)
    (c₁ : Module.Basis (Fin m) ℂ W₁) (d : V₀ ≃ₗ[ℂ] V₁) (e : W₀ ≃ₗ[ℂ] W₁) :
    acyclicTrivialization (orderedSumBasis b₀ c₀) (orderedSumBasis b₁ c₁)
        (d.prodCongr e) =
      (detLineSum b₀ b₁ c₀ c₁).trans
        (tensorLineCoordinate (A := DetLine n n V₀ V₁) (B := DetLine m m W₀ W₁)
          (acyclicTrivialization b₀ b₁ d)
          (acyclicTrivialization c₀ c₁ e)) := by
  have h :
      (tensorLineCoordinate (A := DetLine n n V₀ V₁) (B := DetLine m m W₀ W₁)
        (acyclicTrivialization b₀ b₁ d) (acyclicTrivialization c₀ c₁ e)).toLinearMap =
      tensorContraction (acyclicContraction (n := n) d)
        (acyclicContraction (n := m) e) := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearEquiv.coe_coe, tensorLineCoordinate_tmul,
      acyclicTrivialization_apply, tensorContraction_tmul]
  apply LinearEquiv.ext
  intro t
  rw [acyclicTrivialization_apply, LinearEquiv.trans_apply]
  calc
    acyclicContraction (d.prodCongr e) t =
        tensorContraction (acyclicContraction (n := n) d)
          (acyclicContraction (n := m) e) (detLineSum b₀ b₁ c₀ c₁ t) :=
      LinearMap.congr_fun (acyclicContraction_orderedSum b₀ b₁ c₀ c₁ d e) t
    _ = tensorLineCoordinate (A := DetLine n n V₀ V₁) (B := DetLine m m W₀ W₁)
        (acyclicTrivialization b₀ b₁ d) (acyclicTrivialization c₀ c₁ e)
        (detLineSum b₀ b₁ c₀ c₁ t) :=
      (LinearMap.congr_fun h (detLineSum b₀ b₁ c₀ c₁ t)).symm

/-- First eliminate the `V` block and then the retained `W` determinant line. -/
theorem acyclicElimination_left_first (b₀ : Module.Basis (Fin n) ℂ V₀)
    (b₁ : Module.Basis (Fin n) ℂ V₁) (c₀ : Module.Basis (Fin m) ℂ W₀)
    (c₁ : Module.Basis (Fin m) ℂ W₁) (d : V₀ ≃ₗ[ℂ] V₁) (e : W₀ ≃ₗ[ℂ] W₁) :
    (acyclicContraction (n := m) e).comp
        ((tensorEliminateLeft (acyclicContraction (n := n) d)).comp
          (detLineSum b₀ b₁ c₀ c₁).toLinearMap) =
      acyclicContraction (n := n + m) (d.prodCongr e) := by
  rw [← LinearMap.comp_assoc, tensorEliminateLeft_then_contract]
  exact (acyclicContraction_orderedSum b₀ b₁ c₀ c₁ d e).symm

/-- First eliminate the `W` block and then the retained `V` determinant line. -/
theorem acyclicElimination_right_first (b₀ : Module.Basis (Fin n) ℂ V₀)
    (b₁ : Module.Basis (Fin n) ℂ V₁) (c₀ : Module.Basis (Fin m) ℂ W₀)
    (c₁ : Module.Basis (Fin m) ℂ W₁) (d : V₀ ≃ₗ[ℂ] V₁) (e : W₀ ≃ₗ[ℂ] W₁) :
    (acyclicContraction (n := n) d).comp
        ((tensorEliminateRight (acyclicContraction (n := m) e)).comp
          (detLineSum b₀ b₁ c₀ c₁).toLinearMap) =
      acyclicContraction (n := n + m) (d.prodCongr e) := by
  rw [← LinearMap.comp_assoc, tensorEliminateRight_then_contract]
  exact (acyclicContraction_orderedSum b₀ b₁ c₀ c₁ d e).symm

/-- Two-block successive elimination is order-independent as a linear map. -/
theorem acyclicElimination_order_independent (b₀ : Module.Basis (Fin n) ℂ V₀)
    (b₁ : Module.Basis (Fin n) ℂ V₁) (c₀ : Module.Basis (Fin m) ℂ W₀)
    (c₁ : Module.Basis (Fin m) ℂ W₁) (d : V₀ ≃ₗ[ℂ] V₁) (e : W₀ ≃ₗ[ℂ] W₁) :
    (acyclicContraction (n := m) e).comp
        ((tensorEliminateLeft (acyclicContraction (n := n) d)).comp
          (detLineSum b₀ b₁ c₀ c₁).toLinearMap) =
      (acyclicContraction (n := n) d).comp
        ((tensorEliminateRight (acyclicContraction (n := m) e)).comp
          (detLineSum b₀ b₁ c₀ c₁).toLinearMap) := by
  exact (acyclicElimination_left_first b₀ b₁ c₀ c₁ d e).trans
    (acyclicElimination_right_first b₀ b₁ c₀ c₁ d e).symm

end AcyclicSum
end ArithCoh.FiniteHermitian
