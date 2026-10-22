module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.LinearAlgebra.BilinearMap
public import Lean.Elab.Tactic.Ext

/-!
# The codifferent dual and the canonical adjunction (AC1)

Let `S → R` be a map of commutative rings (the case of interest is `S = ℤ`, `R = 𝓞_K`).
The *inverse different* (in its canonical, basis-free incarnation) is the `R`-module

  `Dinv S R := Hom_S(R, S)`,   with   `(a • φ)(b) := φ(a * b)`.

For an `R`-module `M` the *codifferent dual* is `M† := Hom_R(M, Dinv S R)`.

The main result is the explicit natural equivalence (restriction of scalars ⊣ coinduction)

  `Hom_R(M, Hom_S(R, S)) ≃ Hom_S(M, S)`,     `f ↦ (m ↦ f m 1)`,   `g ↦ (m ↦ (a ↦ g (a • m)))`,

(`codifferentDualEquiv`), together with its naturality in `M` and its compatibility with the
`R`-actions.  No basis of `R` or `M` is used.  For `S = ℤ` this is the conceptual reason the
inverse different appears in the arithmetic dual: `M† ≃ Hom_ℤ(M, ℤ)`
(`codifferentDual_equiv_zDual`).
-/

@[expose] public section

noncomputable section

namespace ArithCoh

/-- The canonical inverse-different module `Dinv S R = Hom_S(R, S)`, as a type synonym so that it
can carry the `R`-module structure `(a • φ)(b) = φ(a * b)`. -/
def Dinv (S R : Type*) [CommRing S] [CommRing R] [Algebra S R] : Type _ := R →ₗ[S] S

namespace Dinv

variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]

instance : AddCommGroup (Dinv S R) := inferInstanceAs (AddCommGroup (R →ₗ[S] S))
instance : Module S (Dinv S R) := inferInstanceAs (Module S (R →ₗ[S] S))

/-- Regard an `S`-linear functional on `R` as an element of `Dinv S R`. -/
def of (φ : R →ₗ[S] S) : Dinv S R := φ

/-- View an element of `Dinv S R` as an `S`-linear functional on `R`. -/
def toLin (φ : Dinv S R) : R →ₗ[S] S := φ

instance : FunLike (Dinv S R) R S := inferInstanceAs (FunLike (R →ₗ[S] S) R S)

@[simp] lemma of_apply (φ : R →ₗ[S] S) (b : R) : of φ b = φ b := rfl
@[simp] lemma toLin_apply (φ : Dinv S R) (b : R) : toLin φ b = φ b := rfl

@[ext] lemma ext {φ ψ : Dinv S R} (h : ∀ b, φ b = ψ b) : φ = ψ := LinearMap.ext h

@[simp] lemma add_apply (φ ψ : Dinv S R) (b : R) : (φ + ψ) b = φ b + ψ b := rfl
@[simp] lemma zero_apply (b : R) : (0 : Dinv S R) b = 0 := rfl
@[simp] lemma neg_apply (φ : Dinv S R) (b : R) : (-φ) b = -φ b := rfl
@[simp] lemma sub_apply (φ ψ : Dinv S R) (b : R) : (φ - ψ) b = φ b - ψ b := rfl
@[simp] lemma sSmul_apply (s : S) (φ : Dinv S R) (b : R) : (s • φ) b = s • φ b := rfl
lemma map_sSmul (φ : Dinv S R) (s : S) (b : R) : φ (s • b) = s • φ b :=
  (toLin φ).map_smul s b
@[simp] lemma map_add' (φ : Dinv S R) (b c : R) : φ (b + c) = φ b + φ c :=
  (toLin φ).map_add b c
@[simp] lemma map_zero' (φ : Dinv S R) : φ 0 = 0 := (toLin φ).map_zero

/-- The `R`-action `(a • φ)(b) = φ(a * b)`. -/
instance : SMul R (Dinv S R) where
  smul a φ := of (toLin φ ∘ₗ LinearMap.mulLeft S a)

@[simp] lemma smul_apply (a : R) (φ : Dinv S R) (b : R) : (a • φ) b = φ (a * b) := rfl

instance : Module R (Dinv S R) where
  one_smul φ := by ext b; simp
  mul_smul a a' φ := by ext b; simp only [smul_apply]; rw [mul_left_comm, mul_assoc]
  smul_zero a := by ext b; simp
  smul_add a φ ψ := by ext b; simp
  add_smul a a' φ := by ext b; simp [add_mul]
  zero_smul φ := by ext b; simp

instance : IsScalarTower S R (Dinv S R) where
  smul_assoc s a φ := by
    ext b
    simp only [smul_apply, sSmul_apply, smul_mul_assoc]
    exact map_sSmul φ s (a * b)

end Dinv

variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
variable {M N : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
  [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower S R N]

/-- The codifferent dual `M† = Hom_R(M, Dinv S R)`. -/
abbrev CodifferentDual (S R M : Type*) [CommRing S] [CommRing R] [Algebra S R]
    [AddCommGroup M] [Module R M] : Type _ :=
  M →ₗ[R] Dinv S R

/-- **AC1, forward map.** `f ↦ (m ↦ f(m)(1))`. -/
def codiffToDual (f : M →ₗ[R] Dinv S R) : M →ₗ[S] S where
  toFun m := f m 1
  map_add' m m' := by simp
  map_smul' s m := by
    rw [← algebraMap_smul R s m, map_smul, Dinv.smul_apply, RingHom.id_apply, mul_one,
      Algebra.algebraMap_eq_smul_one, Dinv.map_sSmul]

/-- **AC1, backward map.** `g ↦ (m ↦ (a ↦ g(a • m)))`. -/
def dualToCodiff (g : M →ₗ[S] S) : M →ₗ[R] Dinv S R where
  toFun m := Dinv.of
      { toFun := fun a => g (a • m)
        map_add' := fun a a' => by simp [add_smul]
        map_smul' := fun s a => by simp [smul_assoc] }
  map_add' m m' := by ext a; simp
  map_smul' b m := by
    ext a
    simp only [RingHom.id_apply, Dinv.smul_apply, Dinv.of_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [smul_smul, mul_comm]

@[simp] lemma codiffToDual_apply (f : M →ₗ[R] Dinv S R) (m : M) : codiffToDual f m = f m 1 := rfl

@[simp] lemma dualToCodiff_apply (g : M →ₗ[S] S) (m : M) (a : R) :
    dualToCodiff (R := R) g m a = g (a • m) := rfl

/-- **AC1 (explicit natural equivalence).** Restriction of scalars is left adjoint to
coinduction: `Hom_R(M, Hom_S(R, S)) ≃ₗ[S] Hom_S(M, S)`, given by `f ↦ (m ↦ f m 1)` with inverse
`g ↦ (m ↦ (a ↦ g (a • m)))`.  Basis-free. -/
def codifferentDualEquiv : (M →ₗ[R] Dinv S R) ≃ₗ[S] (M →ₗ[S] S) where
  toFun := codiffToDual
  invFun := dualToCodiff
  map_add' f f' := by ext m; simp
  map_smul' s f := by ext m; simp
  left_inv f := by
    ext m a
    simp only [dualToCodiff_apply, codiffToDual_apply, map_smul, Dinv.smul_apply, mul_one]
  right_inv g := by ext m; simp

@[simp] lemma codifferentDualEquiv_apply (f : M →ₗ[R] Dinv S R) (m : M) :
    codifferentDualEquiv f m = f m 1 := rfl

@[simp] lemma codifferentDualEquiv_symm_apply (g : M →ₗ[S] S) (m : M) (a : R) :
    codifferentDualEquiv.symm g m a = g (a • m) := rfl

/-- **AC1, naturality.** For an `R`-linear `u : N → M`, the equivalence intertwines precomposition
with `u` and precomposition with `u` viewed as an `S`-linear map. -/
theorem codifferentDualEquiv_naturality (u : N →ₗ[R] M) (f : M →ₗ[R] Dinv S R) :
    codifferentDualEquiv (f ∘ₗ u) = codifferentDualEquiv f ∘ₗ u.restrictScalars S := rfl

/-- **AC1, compatibility with the `R`-actions.** `R` acts on `Hom_R(M, Dinv)` pointwise; on
`Hom_S(M, S)` it acts by precomposition with `a • ·`.  The equivalence intertwines the two. -/
theorem codifferentDualEquiv_smul (a : R) (f : M →ₗ[R] Dinv S R) :
    codifferentDualEquiv (a • f) =
      codifferentDualEquiv f ∘ₗ (LinearMap.lsmul R M a).restrictScalars S := by
  ext m
  simp [map_smul]

/-- **AC1 over `ℤ`.** For any commutative ring `R` and `R`-module `M`, the codifferent dual
`M† = Hom_R(M, Hom_ℤ(R, ℤ))` is canonically isomorphic to the `ℤ`-dual of the underlying abelian
group of `M`. -/
def codifferentDual_equiv_zDual (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    CodifferentDual ℤ R M ≃ₗ[ℤ] (M →ₗ[ℤ] ℤ) :=
  codifferentDualEquiv

end ArithCoh
