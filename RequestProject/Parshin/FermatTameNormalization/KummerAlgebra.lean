module
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.IsAdjoinRoot
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatTameNormalization

section Core
variable (F : Type*) [CommRing F] [Nontrivial F] (n : ℕ) (c : F)

def kummerPolynomial : Polynomial F := Polynomial.X ^ n - Polynomial.C c

/-- The complete Kummer fibre algebra. No irreducibility assumption is made. -/
abbrev KummerAlgebra := AdjoinRoot (kummerPolynomial F n c)

def kummerRoot : KummerAlgebra F n c := AdjoinRoot.root (kummerPolynomial F n c)

theorem kummerPolynomial_monic (hn : 0 < n) : (kummerPolynomial F n c).Monic :=
  Polynomial.monic_X_pow_sub_C c (Nat.ne_of_gt hn)

@[simp] theorem kummerPolynomial_natDegree : (kummerPolynomial F n c).natDegree = n :=
  Polynomial.natDegree_X_pow_sub_C

def kummerBasis (hn : 0 < n) : Module.Basis (Fin n) F (KummerAlgebra F n c) :=
  ((AdjoinRoot.powerBasis' (kummerPolynomial_monic F n c hn)).basis).reindex
    (finCongr (kummerPolynomial_natDegree F n c))

@[simp] theorem kummerBasis_apply (hn : 0 < n) (i : Fin n) :
    kummerBasis F n c hn i = kummerRoot F n c ^ i.val := by
  simp only [kummerBasis, Module.Basis.reindex_apply]
  rw [(AdjoinRoot.powerBasis' (kummerPolynomial_monic F n c hn)).basis_eq_pow]
  rfl

def kummerPowerBasis (hn : 0 < n) : PowerBasis F (KummerAlgebra F n c) where
  gen := kummerRoot F n c
  dim := n
  basis := kummerBasis F n c hn
  basis_eq_pow := kummerBasis_apply F n c hn

theorem kummerRoot_pow : kummerRoot F n c ^ n = algebraMap F (KummerAlgebra F n c) c := by
  have h := AdjoinRoot.eval₂_root (kummerPolynomial F n c)
  simpa [kummerPolynomial, kummerRoot, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
    AdjoinRoot.algebraMap_eq, sub_eq_zero] using h

theorem kummer_finite (hn : 0 < n) : Module.Finite F (KummerAlgebra F n c) :=
  Module.Finite.of_basis (kummerBasis F n c hn)

theorem kummer_finrank [StrongRankCondition F] (hn : 0 < n) : Module.finrank F (KummerAlgebra F n c) = n := by
  rw [Module.finrank_eq_card_basis (kummerBasis F n c hn), Fintype.card_fin]

theorem kummer_nontrivial [IsDomain F] (hn : 0 < n) : Nontrivial (KummerAlgebra F n c) := by
  apply AdjoinRoot.nontrivial
  rw [Polynomial.degree_eq_natDegree (kummerPolynomial_monic F n c hn).ne_zero,
    kummerPolynomial_natDegree]
  exact_mod_cast (Nat.ne_of_gt hn)

end Core
section Rotations
variable (F : Type*) [Field F] (n : ℕ) (c : F)

/-- The quotient universal property constructs the actual rotation homomorphism. -/
def kummerRotationHom (u : F) (hu : u ^ n = 1) :
    KummerAlgebra F n c →ₐ[F] KummerAlgebra F n c :=
  AdjoinRoot.liftHom (kummerPolynomial F n c)
    (algebraMap F (KummerAlgebra F n c) u * kummerRoot F n c) (by
      simp only [kummerPolynomial, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      rw [mul_pow, ← map_pow, hu, map_one, one_mul, kummerRoot_pow, sub_self])

@[simp] theorem kummerRotationHom_root (u : F) (hu : u ^ n = 1) :
    kummerRotationHom F n c u hu (kummerRoot F n c) =
      algebraMap F (KummerAlgebra F n c) u * kummerRoot F n c :=
  AdjoinRoot.liftHom_root _ _

theorem kummerRotationHom_comp_inv (hn : 0 < n) (u : F) (hu : u ^ n = 1) :
    (kummerRotationHom F n c u hu).comp
      (kummerRotationHom F n c u⁻¹ (by simp [inv_pow, hu])) =
        AlgHom.id F (KummerAlgebra F n c) := by
  have hu0 : u ≠ 0 := by intro h; simp [h, hn.ne'] at hu
  apply AdjoinRoot.algHom_ext
  change kummerRotationHom F n c u hu
    (kummerRotationHom F n c u⁻¹ (by simp [inv_pow, hu]) (kummerRoot F n c)) = kummerRoot F n c
  rw [kummerRotationHom_root, map_mul, AlgHom.commutes, kummerRotationHom_root,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu0, map_one, one_mul]

/-- An actual cyclic rotation automorphism, valid for reducible Kummer fibres. -/
def kummerRotation (hn : 0 < n) (u : F) (hu : u ^ n = 1) :
    KummerAlgebra F n c ≃ₐ[F] KummerAlgebra F n c :=
  AlgEquiv.ofAlgHom (kummerRotationHom F n c u hu)
    (kummerRotationHom F n c u⁻¹ (by simp [inv_pow, hu]))
    (kummerRotationHom_comp_inv F n c hn u hu) (by
      simpa using kummerRotationHom_comp_inv F n c hn u⁻¹ (by simp [inv_pow, hu]))

@[simp] theorem kummerRotation_root (hn : 0 < n) (u : F) (hu : u ^ n = 1) :
    kummerRotation F n c hn u hu (kummerRoot F n c) =
      algebraMap F (KummerAlgebra F n c) u * kummerRoot F n c :=
  kummerRotationHom_root F n c u hu

end Rotations

section BaseChange
variable (R F : Type*) [CommRing R] [IsDomain R] [Field F] [Algebra R F]
  (n : ℕ) (c : R)

/-- The natural map of the actual integral quotient into the full generic fibre. -/
def kummerBaseChange : KummerAlgebra R n c →ₐ[R] KummerAlgebra F n (algebraMap R F c) :=
  AdjoinRoot.liftHom (kummerPolynomial R n c) (kummerRoot F n (algebraMap R F c)) (by
    simp only [kummerPolynomial, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [kummerRoot_pow, ← IsScalarTower.algebraMap_apply R F
      (KummerAlgebra F n (algebraMap R F c)), sub_self])

@[simp] theorem kummerBaseChange_root :
    kummerBaseChange R F n c (kummerRoot R n c) = kummerRoot F n (algebraMap R F c) :=
  AdjoinRoot.liftHom_root _ _

@[simp] theorem kummerBaseChange_basis (hn : 0 < n) (i : Fin n) :
    kummerBaseChange R F n c (kummerBasis R n c hn i) =
      kummerBasis F n (algebraMap R F c) hn i := by
  simp only [kummerBasis_apply, map_pow, kummerBaseChange_root]

theorem kummerBaseChange_injective [IsFractionRing R F] (hn : 0 < n) :
    Function.Injective (kummerBaseChange R F n c) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hs : kummerBaseChange R F n c x =
      ∑ i : Fin n, algebraMap R F ((kummerBasis R n c hn).repr x i) •
        kummerBasis F n (algebraMap R F c) hn i := by
    conv_lhs => rw [← (kummerBasis R n c hn).sum_repr x]
    simp only [map_sum, map_smul, kummerBaseChange_basis, algebraMap_smul]
  rw [hs] at hx
  apply (kummerBasis R n c hn).repr.injective
  ext i
  simp only [map_zero, Finsupp.zero_apply]
  apply IsFractionRing.injective R F
  have h := congrArg (kummerBasis F n (algebraMap R F c) hn).equivFun hx
  rw [← Module.Basis.equivFun_symm_apply, LinearEquiv.apply_symm_apply, map_zero] at h
  simpa only [Pi.zero_apply, map_zero] using congrFun h i

theorem kummerBaseChange_range (hn : 0 < n) :
    (kummerBaseChange R F n c).range =
      Algebra.adjoin R {kummerRoot F n (algebraMap R F c)} := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [← (kummerBasis R n c hn).sum_repr x, map_sum]
    apply Subalgebra.sum_mem
    intro i _
    change (kummerBaseChange R F n c).toLinearMap
      ((kummerBasis R n c hn).repr x i • kummerBasis R n c hn i) ∈ _
    rw [LinearMap.map_smul]
    change (kummerBasis R n c hn).repr x i •
      kummerBaseChange R F n c (kummerBasis R n c hn i) ∈ _
    rw [kummerBaseChange_basis, kummerBasis_apply]
    apply Subalgebra.smul_mem
    exact (Algebra.adjoin R {kummerRoot F n (algebraMap R F c)}).pow_mem
      (Algebra.subset_adjoin (Set.mem_singleton (kummerRoot F n (algebraMap R F c)))) i.val
  · apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact ⟨kummerRoot R n c, kummerBaseChange_root R F n c⟩

end BaseChange

end ArithCoh.Parshin.FermatTameNormalization
