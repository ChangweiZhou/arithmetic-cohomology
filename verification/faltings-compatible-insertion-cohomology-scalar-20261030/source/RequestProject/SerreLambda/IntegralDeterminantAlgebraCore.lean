module

public import RequestProject.SerreLambda.IntegralDeterminantLineMaps
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.Algebra.Module.PUnit

/-!
# Integral determinant algebra retained before cone and geometric comparisons

Exact original determinant, scalar-lattice and base-change declarations extracted
from IntegralTwoTermDeterminantTransport. No cone or geometric premise is supplied.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.SerreLambda
open DRR

section IntegralShear
variable {R : Type*} [CommRing R]

/-- A shear in the first factor, whose determinant will be proved to be one. -/
def upperShear {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (u : B →ₗ[R] A) : (A × B) ≃ₗ[R] A × B where
  toFun z := (z.1 + u z.2, z.2)
  invFun z := (z.1 - u z.2, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  map_add' z w := by ext <;> simp [add_assoc, add_left_comm, add_comm]
  map_smul' r z := by ext <;> simp [smul_add]

@[simp] theorem upperShear_apply {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (u : B →ₗ[R] A) (a : A) (b : B) :
    upperShear u (a, b) = (a + u b, b) := rfl

end IntegralShear

section ShearDeterminant

variable {K A B : Type*} [Field K]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem determinantScalar_upperShear (a : Module.Basis ι K A)
    (b : Module.Basis κ K B) (u : B →ₗ[K] A) :
    determinantScalar (a.prod b) (a.prod b) (upperShear u) = 1 := by
  unfold determinantScalar
  rw [Module.Basis.det_apply]
  have hm : (a.prod b).toMatrix (fun i => upperShear u (a.prod b i)) =
      Matrix.fromBlocks 1 (LinearMap.toMatrix b a u) 0 1 := by
    ext (i | i) (j | j) <;>
      simp [Module.Basis.toMatrix_apply, upperShear, LinearMap.toMatrix_apply,
        Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hm, Matrix.det_fromBlocks_zero₂₁]
  simp

/-- The lower triangular version, used for the identity cone. -/
def lowerShear (u : A →ₗ[K] B) : (A × B) ≃ₗ[K] A × B :=
  (LinearEquiv.prodComm K A B).trans
    ((upperShear u).trans (LinearEquiv.prodComm K B A))

@[simp] theorem lowerShear_apply (u : A →ₗ[K] B) (a : A) (b : B) :
    lowerShear u (a, b) = (a, b + u a) := rfl

theorem determinantScalar_lowerShear (a : Module.Basis ι K A)
    (b : Module.Basis κ K B) (u : A →ₗ[K] B) :
    determinantScalar (a.prod b) (a.prod b) (lowerShear u) = 1 := by
  unfold determinantScalar
  rw [Module.Basis.det_apply]
  have hm : (a.prod b).toMatrix (fun i => lowerShear u (a.prod b i)) =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix a b u) 1 := by
    ext (i | i) (j | j) <;>
      simp [Module.Basis.toMatrix_apply, lowerShear, upperShear, LinearMap.toMatrix_apply,
        Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hm, Matrix.det_fromBlocks_zero₁₂]
  simp

/-- Simultaneously reindexing both bases preserves the coordinate scalar. -/
theorem determinantScalar_reindex {V W : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (a : Module.Basis ι K V) (b : Module.Basis ι K W) (e : ι ≃ κ)
    (φ : V ≃ₗ[K] W) :
    determinantScalar (a.reindex e) (b.reindex e) φ = determinantScalar a b φ := by
  unfold determinantScalar
  rw [Module.Basis.det_reindex]
  congr 1
  funext i
  simp

end ShearDeterminant

section GenericProducts

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {A B C D E F : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Base change of an actual integral product equivalence, with the canonical
tensor/product identifications made explicit. -/
def genericProdEquiv (e : (A × B) ≃ₗ[R] C × D) :
    ((K ⊗[R] A) × (K ⊗[R] B)) ≃ₗ[K] (K ⊗[R] C) × (K ⊗[R] D) :=
  (TensorProduct.prodRight R K K A B).symm.trans
    ((baseChangeEquiv (K := K) e).trans (TensorProduct.prodRight R K K C D))

@[simp] theorem genericProdEquiv_tmul (e : (A × B) ≃ₗ[R] C × D)
    (k : K) (a : A) (b : B) :
    genericProdEquiv (K := K) e (k ⊗ₜ[R] a, k ⊗ₜ[R] b) =
      (k ⊗ₜ[R] (e (a, b)).1, k ⊗ₜ[R] (e (a, b)).2) := by
  simp [genericProdEquiv, baseChangeEquiv]

theorem genericProdEquiv_trans (e : (A × B) ≃ₗ[R] C × D)
    (e' : (C × D) ≃ₗ[R] E × F) :
    genericProdEquiv (K := K) (e.trans e') =
      (genericProdEquiv (K := K) e).trans (genericProdEquiv (K := K) e') := by
  have hbc : baseChangeEquiv (K := K) (e.trans e') =
      (baseChangeEquiv (K := K) e).trans (baseChangeEquiv (K := K) e') :=
    TensorProduct.AlgebraTensorModule.congr_trans
      (LinearEquiv.refl K K) (LinearEquiv.refl K K) e e'
  unfold genericProdEquiv
  rw [hbc]
  apply LinearEquiv.ext
  intro z
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- Base change preserves the explicit section-change shear. -/
theorem genericProdEquiv_upperShear (u : B →ₗ[R] A) :
    genericProdEquiv (K := K) (upperShear u) = upperShear (u.baseChange K) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k a
    simpa [upperShear] using genericProdEquiv_tmul (K := K) (upperShear u) k a (0 : B)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k b
    simpa [upperShear, TensorProduct.tmul_add] using
      genericProdEquiv_tmul (K := K) (upperShear u) k (0 : A) b

/-- The generic equivalence carries the full image lattices onto one another;
this statement does not replace the integral map by an arbitrary lattice map. -/
theorem genericProdEquiv_lattices (e : (A × B) ≃ₗ[R] C × D) :
    ((canLattice R K A).prod (canLattice R K B)).map
      ((genericProdEquiv (K := K) e).toLinearMap.restrictScalars R) =
        (canLattice R K C).prod (canLattice R K D) := by
  ext ⟨z₁, z₂⟩
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, h⟩
    change 1 ⊗ₜ[R] a = x at ha
    change 1 ⊗ₜ[R] b = y at hb
    subst x y
    change genericProdEquiv (K := K) e (1 ⊗ₜ[R] a, 1 ⊗ₜ[R] b) = (z₁, z₂) at h
    rw [genericProdEquiv_tmul] at h
    exact ⟨⟨(e (a, b)).1, congrArg Prod.fst h⟩,
      ⟨(e (a, b)).2, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    change 1 ⊗ₜ[R] c = z₁ at hc
    change 1 ⊗ₜ[R] d = z₂ at hd
    subst z₁ z₂
    refine ⟨(1 ⊗ₜ[R] (e.symm (c, d)).1, 1 ⊗ₜ[R] (e.symm (c, d)).2),
      ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
    change genericProdEquiv (K := K) e
      (1 ⊗ₜ[R] (e.symm (c, d)).1, 1 ⊗ₜ[R] (e.symm (c, d)).2) = _
    rw [genericProdEquiv_tmul, Prod.mk.eta, LinearEquiv.apply_symm_apply]

end GenericProducts

section Coordinates

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem detIdeal_reindex (b : Module.Basis ι K V) (e : ι ≃ κ)
    (Λ : Submodule R V) : detIdeal (b.reindex e) Λ = detIdeal b Λ := by
  apply le_antisymm
  · apply detIdeal_le_of_forall
    intro v hv
    exact ⟨v ∘ e, fun i => hv (e i), (b.det_reindex v e).symm⟩
  · apply detIdeal_le_of_forall
    intro v hv
    refine ⟨v ∘ e.symm, fun i => hv (e.symm i), ?_⟩
    rw [Module.Basis.det_reindex]
    simp [Function.comp_def]

/-- The ordered concatenation of two explicitly finite bases. -/
def finProdBasis {W : Type*} [AddCommGroup W] [Module K W] {m n : ℕ}
    (b : Module.Basis (Fin m) K V) (b' : Module.Basis (Fin n) K W) :
    Module.Basis (Fin (m + n)) K (V × W) :=
  (b.prod b').reindex finSumFinEquiv

end Coordinates

section ScalarLattices

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- Multiplication by an explicitly supplied, nonzero coordinate scalar.
The inverse is multiplication by its field inverse, not an arbitrary module
isomorphism chosen from an ideal-class equality. -/
def scalarLatticeEquiv (c : K) (hc : c ≠ 0) (I J : Submodule R K)
    (hJ : J = Submodule.span R {c} * I) : I ≃ₗ[R] J where
  toFun x := ⟨c * x, by
    rw [hJ]
    exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_singleton c)) x.2⟩
  invFun y := ⟨c⁻¹ * y, by
    have hy := Eq.mp (congrArg (fun N : Submodule R K => (y : K) ∈ N) hJ) y.2
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_span_singleton_mul.mp hy
    rw [← hxy, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    exact hx⟩
  left_inv x := by
    apply Subtype.ext
    change c⁻¹ * (c * (x : K)) = x
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  right_inv y := by
    apply Subtype.ext
    change c * (c⁻¹ * (y : K)) = y
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  map_add' x y := by apply Subtype.ext; exact mul_add _ _ _
  map_smul' r x := by
    apply Subtype.ext
    change c * (r • (x : K)) = r • (c * x)
    simp only [Algebra.smul_def, mul_left_comm]

@[simp] theorem scalarLatticeEquiv_apply (c : K) (hc : c ≠ 0)
    (I J : Submodule R K) (hJ : J = Submodule.span R {c} * I) (x : I) :
    (scalarLatticeEquiv c hc I J hJ x : K) = c * x := rfl

@[simp] theorem scalarLatticeEquiv_one (I : Submodule R K)
    (h : I = Submodule.span R {(1 : K)} * I) :
    scalarLatticeEquiv 1 one_ne_zero I I h = LinearEquiv.refl R I := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  exact one_mul _

/-- Cancellation takes place in the group of actual invertible submodules,
before making any quotient by principal submodules or isomorphism classes. -/
theorem cancelDeterminantProduct (I0 I1 J0 J1 : (Submodule R K)ˣ)
    (c : K) (hc : c ≠ 0)
    (h : (J0 : Submodule R K) * I1 = Submodule.span R {c} * ((I0 : Submodule R K) * J1)) :
    ((J0 * J1⁻¹ : (Submodule R K)ˣ) : Submodule R K) =
      Submodule.span R {c} * ((I0 * I1⁻¹ : (Submodule R K)ˣ) : Submodule R K) := by
  let u : (Submodule R K)ˣ :=
    Units.map (Submodule.spanSingleton R).toMonoidHom (Units.mk0 c hc)
  have hu : J0 * I1 = u * (I0 * J1) := Units.ext h
  have hq : J0 * J1⁻¹ = u * (I0 * I1⁻¹) := by
    calc
      J0 * J1⁻¹ = (J0 * I1) * (I1⁻¹ * J1⁻¹) := by simp [mul_assoc]
      _ = (u * (I0 * J1)) * (I1⁻¹ * J1⁻¹) := congrArg (· * (I1⁻¹ * J1⁻¹)) hu
      _ = u * (I0 * I1⁻¹) := by
        simp only [mul_assoc]
        rw [mul_left_comm J1 I1⁻¹ J1⁻¹, mul_inv_cancel, mul_one]
  exact congrArg Units.val hq

variable [FaithfulSMul R K]

/-- The canonical inverse-ideal/dual identification is induced by evaluation
through multiplication. -/
def inverseLatticeDual (I : (Submodule R K)ˣ) :
    (I⁻¹ : (Submodule R K)ˣ) ≃ₗ[R] Module.Dual R I :=
  Module.Invertible.linearEquivDual
    ((TensorProduct.comm R (I⁻¹ : (Submodule R K)ˣ) I).trans (Submodule.tensorInvEquiv I))

/-- The actual two-term determinant line, including the ordinary linear dual
of the negative-degree determinant lattice. -/
abbrev LambdaLine (I0 I1 : (Submodule R K)ˣ) := I0 ⊗[R] Module.Dual R I1

/-- Multiplication and dual evaluation identify the tensor line with its
fractional-lattice coordinates. -/
def lambdaLatticeEquiv (I0 I1 : (Submodule R K)ˣ) :
    LambdaLine I0 I1 ≃ₗ[R] (I0 * I1⁻¹ : (Submodule R K)ˣ) :=
  (TensorProduct.congr (LinearEquiv.refl R I0) (inverseLatticeDual I1).symm).trans
    (Submodule.tensorEquivMul I0 I1⁻¹)

/-- Turn an explicitly computed cone determinant scalar into an integral
map of the tensor determinant lines, using multiplication and cancellation. -/
def lambdaTransportFromScalar (I0 I1 J0 J1 : (Submodule R K)ˣ)
    (c : K) (hc : c ≠ 0)
    (h : (J0 : Submodule R K) * I1 = Submodule.span R {c} * ((I0 : Submodule R K) * J1)) :
    LambdaLine I0 I1 ≃ₗ[R] LambdaLine J0 J1 :=
  (lambdaLatticeEquiv I0 I1).trans
    ((scalarLatticeEquiv c hc _ _ (cancelDeterminantProduct I0 I1 J0 J1 c hc h)).trans
      (lambdaLatticeEquiv J0 J1).symm)

@[simp] theorem lambdaTransportFromScalar_coordinate (I0 I1 J0 J1 : (Submodule R K)ˣ)
    (c : K) (hc : c ≠ 0)
    (h : (J0 : Submodule R K) * I1 = Submodule.span R {c} * ((I0 : Submodule R K) * J1))
    (x : LambdaLine I0 I1) :
    (lambdaLatticeEquiv J0 J1 (lambdaTransportFromScalar I0 I1 J0 J1 c hc h x) : K) =
      c * (lambdaLatticeEquiv I0 I1 x : K) := by
  change (lambdaLatticeEquiv J0 J1 ((lambdaLatticeEquiv J0 J1).symm
    (scalarLatticeEquiv c hc _ _ (cancelDeterminantProduct I0 I1 J0 J1 c hc h)
      (lambdaLatticeEquiv I0 I1 x))) : K) = _
  rw [LinearEquiv.apply_symm_apply, scalarLatticeEquiv_apply]

@[simp] theorem lambdaTransportFromScalar_one (I0 I1 : (Submodule R K)ˣ)
    (h : (I0 : Submodule R K) * I1 = Submodule.span R {(1 : K)} *
      ((I0 : Submodule R K) * I1)) :
    lambdaTransportFromScalar I0 I1 I0 I1 1 one_ne_zero h =
      LinearEquiv.refl R (LambdaLine I0 I1) := by
  apply LinearEquiv.ext
  intro x
  apply (lambdaLatticeEquiv I0 I1).injective
  apply Subtype.ext
  change (lambdaLatticeEquiv I0 I1
    (lambdaTransportFromScalar I0 I1 I0 I1 1 one_ne_zero h x) : K) =
      (lambdaLatticeEquiv I0 I1 x : K)
  rw [lambdaTransportFromScalar_coordinate, one_mul]

end ScalarLattices

section ModelData

variable (R K : Type*) [CommRing R] [Field K] [Algebra R K]
  (M : Type*) [AddCommGroup M] [Module R M]

/-- A finite generic-fibre basis and the actual invertible determinant lattice.
The equality field fixes the lattice itself, not merely its Picard class. -/
structure IntegralDeterminantData where
  rank : ℕ
  basis : Module.Basis (Fin rank) K (K ⊗[R] M)
  lattice : (Submodule R K)ˣ
  lattice_eq : (lattice : Submodule R K) = detIdeal basis (canLattice R K M)

variable [IsDomain R] [IsDedekindDomain R] [IsFractionRing R K] [Module.Finite R M]

/-- Over a Dedekind domain, explicit generic-fibre bases supply the required
invertible lattices without requiring an integral basis. -/
def IntegralDeterminantData.ofBasis {n : ℕ} (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    IntegralDeterminantData R K M where
  rank := n
  basis := b
  lattice := (isUnit_detIdeal b (canLattice R K M)
    (canLattice_fg R K M) (canLattice_span_eq_top R K M)).unit
  lattice_eq := IsUnit.unit_spec _

end ModelData

end ArithCoh.SerreLambda
