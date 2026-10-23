import GateACuspRootSymmetry
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Coprime.Lemmas
/-!
# Gate A3: étale / `μ_N`-torsor structure of the local cusp root algebras off the cusp divisor

Continues `GateACuspRootAlgebra` / `GateACuspRootSymmetry` (`RootAlg θ N = A[t]/(t^N - θ)`, built
WITHOUT a unit assumption on `θ`, so it is defined across the cusp divisor). This module records
what happens on the locus where the cusp coefficient becomes a unit, i.e. on the complement of the
cusp divisor, which is where EtTh's `R_N` is an étale `μ_N`-torsor:

* **Base change** (`baseChangeEquiv`): `A' ⊗[A] A[t]/(t^N - θ) ≃ₐ[A'] A'[t]/(t^N - θ)`,
  `1 ⊗ t ↦ t`, for every `A`-algebra `A'`. So the root algebra built before restriction
  restricts to the root algebra of the restricted coefficient (e.g. on an analytic generic-fibre
  domain where the parameter becomes invertible); the unit-locus statements below can be applied
  after such a restriction instead of to the formal node ring itself.
* **Étaleness** (`rootAlg_etale`): if `θ` and `N` are units of `A`, then `A → A[t]/(t^N - θ)` is
  étale; it is the standard étale algebra of the pair `(X^N - θ, 1)` (`rootAlgEquivPair`).
* **Split algebras** (`splitEquiv`): a monic `p` of degree `≤ n` with roots `r_0, …, r_{n-1}`
  whose pairwise differences are units satisfies `A[X]/(p) ≃ₐ[A] A^n`, `X ↦ (r_k)_k`
  (Chinese remainder theorem; `prod_X_sub_C_eq_of_roots`).
* **Torsor** (`torsorEquiv`, `torsorEquiv_tmul`): if `θ` is a unit and `ζ` is an `N`-th root of
  unity whose powers `1, ζ, …, ζ^{N-1}` have pairwise unit differences (constant étale `μ_N`),
  then `R ⊗[A] R ≃ₐ[R] R^N`, `x ⊗ y ↦ (x · σ_{ζ^k}(y))_k`, `σ` the cover action
  `rootActionHom`. This is the `μ_N`-torsor property of the root algebra off the cusp divisor.

The unit-difference hypothesis on `ζ` is stated explicitly; it does not follow from
`IsPrimitiveRoot ζ N` and `IsUnit (N : A)` over an arbitrary commutative ring.

SCOPE: abstract commutative algebra. No identification with EtTh's canonical `R_N` on `Y_N`, its
second (theta/Kummer) action, all-`N` coherence, `H`-monodromy or `JointNativeAt` is claimed.
-/

noncomputable section

namespace Iut.SourceFaithful.GateACuspRootEtale
open Polynomial GateACuspRootAlgebra

variable {A : Type*} [CommRing A]

/-- The standard étale pair `(X^N - θ, 1)` when `θ` and `N` are units. -/
def rootEtalePair (θ : Aˣ) (N : ℕ) (hN : 0 < N) (hNu : IsUnit (N : A)) : StandardEtalePair A where
  f := X ^ N - C (θ : A)
  monic_f := monic_X_pow_sub_C _ hN.ne'
  g := 1
  cond := by
    refine ⟨C (hNu.unit⁻¹ * (θ⁻¹ : Aˣ) : A) * X, -C ((θ⁻¹ : Aˣ) : A), 1, ?_⟩
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have h1 : ((n + 1 : ℕ) : A) * (hNu.unit⁻¹ : Aˣ) = 1 := by
      have := hNu.mul_val_inv; simp only [Nat.cast_add, Nat.cast_one] at this ⊢; exact this
    have h2 : (θ : A) * ((θ⁻¹ : Aˣ) : A) = 1 := θ.mul_inv
    simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, one_pow, Nat.add_sub_cancel]
    have : (C (((n + 1 : ℕ) : A)) * X ^ n) * (C ((hNu.unit⁻¹ : Aˣ) * ((θ⁻¹ : Aˣ) : A)) * X)
        = C ((θ⁻¹ : Aˣ) : A) * X ^ (n + 1) := by
      rw [show C ((θ⁻¹ : Aˣ) : A) = C (((n + 1 : ℕ) : A) * (hNu.unit⁻¹ : Aˣ) * ((θ⁻¹ : Aˣ) : A))
        by rw [h1, one_mul]]
      simp only [map_mul, pow_succ]; ring
    rw [this]
    have h3 : C ((θ⁻¹ : Aˣ) : A) * C (θ : A) = 1 := by rw [← map_mul, mul_comm, h2, map_one]
    linear_combination h3

end Iut.SourceFaithful.GateACuspRootEtale

namespace Iut.SourceFaithful.GateACuspRootEtale
open Polynomial GateACuspRootAlgebra
variable {A : Type*} [CommRing A]

/-- The root algebra is the standard étale algebra of `rootEtalePair`. -/
def rootAlgEquivPair (θ : Aˣ) (N : ℕ) (hN : 0 < N) (hNu : IsUnit (N : A)) :
    RootAlg (θ : A) N ≃ₐ[A] (rootEtalePair θ N hN hNu).Ring :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (rootEtalePair θ N hN hNu).X
      (rootEtalePair θ N hN hNu).hasMap_X.1)
    ((rootEtalePair θ N hN hNu).lift (AdjoinRoot.root _)
      ⟨by simpa [rootEtalePair, sub_eq_zero] using GateACuspRootSymmetry.root_pow_eq (θ : A) N,
        by simp [rootEtalePair]⟩)
    (StandardEtalePair.hom_ext (by simp))
    (AdjoinRoot.algHom_ext (by simp))

/-- **Off the cusp divisor, with `N` invertible, the local root algebra is étale.** -/
theorem rootAlg_etale (θ : Aˣ) (N : ℕ) (hN : 0 < N) (hNu : IsUnit (N : A)) :
    Algebra.Etale A (RootAlg (θ : A) N) :=
  Algebra.Etale.of_equiv (rootAlgEquivPair θ N hN hNu).symm

end Iut.SourceFaithful.GateACuspRootEtale

namespace Iut.SourceFaithful.GateACuspRootEtale
open Polynomial GateACuspRootAlgebra TensorProduct

variable {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A']

theorem rootAlg_root_pow (θ : A) (N : ℕ) :
    (AdjoinRoot.root (X ^ N - C θ : A[X])) ^ N = AdjoinRoot.of (X ^ N - C θ : A[X]) θ :=
  GateACuspRootSymmetry.root_pow_eq θ N

/-- The forward base-change map `A' ⊗[A] A[t]/(t^N-θ) → A'[t]/(t^N-θ)`. -/
def baseChangeHom (θ : A) (N : ℕ) :
    A' ⊗[A] RootAlg θ N →ₐ[A'] RootAlg (algebraMap A A' θ) N :=
  Algebra.TensorProduct.lift (Algebra.ofId A' _)
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId A _) (AdjoinRoot.root _) (by
      rw [eval₂_root_sub, rootAlg_root_pow, sub_eq_zero]; rfl))
    (fun _ _ => Commute.all _ _)

/-- The inverse map `A'[t]/(t^N-θ) → A' ⊗[A] A[t]/(t^N-θ)`, `t ↦ 1 ⊗ t`. -/
def baseChangeInv (θ : A) (N : ℕ) :
    RootAlg (algebraMap A A' θ) N →ₐ[A'] A' ⊗[A] RootAlg θ N :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A' _) (1 ⊗ₜ AdjoinRoot.root _) (by
    rw [eval₂_root_sub, Algebra.TensorProduct.tmul_pow, one_pow, rootAlg_root_pow,
      sub_eq_zero]
    rw [AlgHom.coe_toRingHom, Algebra.ofId_apply, ← IsScalarTower.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply']
    rfl)

theorem baseChangeHom_tmul (θ : A) (N : ℕ) (a : A') (x : RootAlg θ N) :
    baseChangeHom (A' := A') θ N (a ⊗ₜ x) =
      algebraMap A' _ a * AdjoinRoot.liftAlgHom _ (Algebra.ofId A _) (AdjoinRoot.root _)
        (by rw [eval₂_root_sub, rootAlg_root_pow, sub_eq_zero]; rfl) x := by
  simp [baseChangeHom]

/-- **Base change of the local root algebra**: `A' ⊗[A] A[t]/(t^N-θ) ≃ A'[t]/(t^N-θ)`. -/
def baseChangeEquiv (θ : A) (N : ℕ) :
    A' ⊗[A] RootAlg θ N ≃ₐ[A'] RootAlg (algebraMap A A' θ) N :=
  AlgEquiv.ofAlgHom (baseChangeHom θ N) (baseChangeInv θ N)
    (AdjoinRoot.algHom_ext (by simp [baseChangeHom, baseChangeInv]))
    (by
      apply Algebra.TensorProduct.ext
      · ext
      · apply AdjoinRoot.algHom_ext
        simp [baseChangeHom, baseChangeInv])

@[simp] theorem baseChangeEquiv_root (θ : A) (N : ℕ) :
    baseChangeEquiv (A' := A') θ N (1 ⊗ₜ AdjoinRoot.root _) = AdjoinRoot.root _ := by
  simp [baseChangeEquiv, baseChangeHom]

end Iut.SourceFaithful.GateACuspRootEtale

namespace Iut.SourceFaithful.GateACuspRootEtale
open Polynomial

section Split
variable {R : Type*} [CommRing R]

theorem isCoprime_X_sub_C_of_isUnit_sub {a b : R} (h : IsUnit (a - b)) :
    IsCoprime (X - C a : R[X]) (X - C b) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨-C ((u⁻¹ : Rˣ) : R), C ((u⁻¹ : Rˣ) : R), ?_⟩
  have h1 : C ((u⁻¹ : Rˣ) : R) * (C a - C b) = 1 := by
    rw [← map_sub, ← map_mul, ← hu, Units.inv_mul, map_one]
  linear_combination h1

variable {n : ℕ} (p : R[X]) (r : Fin n → R)

theorem prod_X_sub_C_eq_of_roots (hp : p.Monic) (hdeg : p.natDegree ≤ n)
    (hr : ∀ k, p.eval (r k) = 0) (hu : Pairwise fun i j => IsUnit (r i - r j)) :
    ∏ k, (X - C (r k)) = p := by
  nontriviality R
  refine (eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (r k)) hp ?_ ?_).symm
  · exact Fintype.prod_dvd_of_coprime (fun i j hij => isCoprime_X_sub_C_of_isUnit_sub (hu hij))
      (fun k => dvd_iff_isRoot.mpr (hr k))
  · rw [natDegree_finsetProd_X_sub_C_eq_card]; simpa using hdeg

theorem span_eq_iInf_of_roots (hp : p.Monic) (hdeg : p.natDegree ≤ n)
    (hr : ∀ k, p.eval (r k) = 0) (hu : Pairwise fun i j => IsUnit (r i - r j)) :
    Ideal.span {p} = ⨅ k, Ideal.span {X - C (r k)} := by
  rw [Ideal.iInf_span_singleton (fun i j hij => isCoprime_X_sub_C_of_isUnit_sub (hu hij)),
    prod_X_sub_C_eq_of_roots p r hp hdeg hr hu]

/-- Evaluation of `R[X]/(p)` at the roots `r k`. -/
def evalRoots (hr : ∀ k, p.eval (r k) = 0) : AdjoinRoot p →ₐ[R] (Fin n → R) :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId R _) r (by
    funext k
    rw [Polynomial.eval₂_eq_sum_range]
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, AlgHom.coe_toRingHom,
      Algebra.ofId_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Pi.zero_apply]
    rw [← hr k, Polynomial.eval_eq_sum_range])

theorem evalRoots_mk (hr : ∀ k, p.eval (r k) = 0) (q : R[X]) :
    evalRoots p r hr (AdjoinRoot.mk p q) = fun k => q.eval (r k) := by
  rw [evalRoots, AdjoinRoot.liftAlgHom_mk]
  funext k
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  simp

theorem evalRoots_bijective (hp : p.Monic) (hdeg : p.natDegree ≤ n)
    (hr : ∀ k, p.eval (r k) = 0) (hu : Pairwise fun i j => IsUnit (r i - r j)) :
    Function.Bijective (evalRoots p r hr) := by
  let e : AdjoinRoot p ≃+* (Fin n → R) :=
    ((Ideal.quotEquivOfEq (span_eq_iInf_of_roots p r hp hdeg hr hu)).trans
      (Ideal.quotientInfRingEquivPiQuotient _ (fun i j hij =>
        (Ideal.isCoprime_span_singleton_iff _ _).mpr
          (isCoprime_X_sub_C_of_isUnit_sub (hu hij))))).trans
      (RingEquiv.piCongrRight fun k => (quotientSpanXSubCAlgEquiv (r k)).toRingEquiv)
  have he : ∀ x, evalRoots p r hr x = e x := by
    intro x
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [evalRoots_mk]
    rfl
  have : (evalRoots p r hr : AdjoinRoot p → Fin n → R) = e := funext he
  rw [this]
  exact e.bijective

/-- **Split algebra**: a monic `p` of degree `n` with `n` roots having unit differences gives
`R[X]/(p) ≃ R^n`, `X ↦ (r k)_k`. -/
def splitEquiv (hp : p.Monic) (hdeg : p.natDegree ≤ n)
    (hr : ∀ k, p.eval (r k) = 0) (hu : Pairwise fun i j => IsUnit (r i - r j)) :
    AdjoinRoot p ≃ₐ[R] (Fin n → R) :=
  AlgEquiv.ofBijective (evalRoots p r hr) (evalRoots_bijective p r hp hdeg hr hu)

end Split
end Iut.SourceFaithful.GateACuspRootEtale

namespace Iut.SourceFaithful.GateACuspRootEtale
open Polynomial GateACuspRootAlgebra TensorProduct

section Torsor
variable {A : Type*} [CommRing A] (θ : Aˣ) (N : ℕ) (ζ : A)

/-- The `k`-th translate `ζ^k · t` of the tautological root. -/
def rootTranslate (k : Fin N) : RootAlg (θ : A) N :=
  AdjoinRoot.of _ (ζ ^ (k : ℕ)) * AdjoinRoot.root _

theorem isUnit_root (hN : 0 < N) : IsUnit (AdjoinRoot.root (X ^ N - C (θ : A))) := by
  rw [← isUnit_pow_iff hN.ne', rootAlg_root_pow]
  exact θ.isUnit.map _

variable {θ N ζ}

theorem rootTranslate_eval (hζN : ζ ^ N = 1) (k : Fin N) :
    (X ^ N - C (algebraMap A (RootAlg (θ : A) N) θ)).eval (rootTranslate θ N ζ k) = 0 := by
  have hk : (ζ ^ (k : ℕ)) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]
  rw [eval_sub, eval_pow, eval_X, eval_C, rootTranslate, mul_pow, ← map_pow, hk, map_one, one_mul,
    rootAlg_root_pow, sub_eq_zero]
  rfl

theorem rootTranslate_sub_isUnit (hN : 0 < N)
    (hζ : Pairwise fun i j : Fin N => IsUnit (ζ ^ (i : ℕ) - ζ ^ (j : ℕ))) :
    Pairwise fun i j => IsUnit (rootTranslate θ N ζ i - rootTranslate θ N ζ j) := by
  intro i j hij
  rw [rootTranslate, rootTranslate, ← sub_mul, ← map_sub]
  exact ((hζ hij).map _).mul (isUnit_root θ N hN)

/-- **Off the cusp divisor the local root algebra is a split `μ_N`-torsor**: if `θ` is a unit
and `ζ` is an `N`-th root of unity whose powers `1, ζ, …, ζ^{N-1}` have unit differences, then
`R ⊗[A] R ≃ R^N` (`R = A[t]/(t^N - θ)`), with `x ⊗ y ↦ (x · σ_{ζ^k}(y))_k`
(`torsorEquiv_tmul`), `σ` the cover action of `GateACuspRootAlgebra`. -/
def torsorEquiv (hN : 0 < N) (hζN : ζ ^ N = 1)
    (hζ : Pairwise fun i j : Fin N => IsUnit (ζ ^ (i : ℕ) - ζ ^ (j : ℕ))) :
    RootAlg (θ : A) N ⊗[A] RootAlg (θ : A) N ≃ₐ[RootAlg (θ : A) N] (Fin N → RootAlg (θ : A) N) :=
  (baseChangeEquiv (θ : A) N).trans
    (splitEquiv _ (rootTranslate θ N ζ) (monic_X_pow_sub_C _ hN.ne')
      ((natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le N) (by simp)))
      (rootTranslate_eval hζN) (rootTranslate_sub_isUnit hN hζ))

theorem torsorEquiv_one_tmul_root (hN : 0 < N) (hζN : ζ ^ N = 1)
    (hζ : Pairwise fun i j : Fin N => IsUnit (ζ ^ (i : ℕ) - ζ ^ (j : ℕ))) :
    torsorEquiv hN hζN hζ (1 ⊗ₜ AdjoinRoot.root _) = rootTranslate θ N ζ := by
  simp only [torsorEquiv, AlgEquiv.trans_apply, baseChangeEquiv_root]
  rw [splitEquiv, AlgEquiv.ofBijective_apply, evalRoots, AdjoinRoot.liftAlgHom_root]

theorem pow_rootOfUnity (hζN : ζ ^ N = 1) (k : ℕ) : (ζ ^ k) ^ N = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζN, one_pow]

theorem torsorEquiv_one_tmul_of (hN : 0 < N) (hζN : ζ ^ N = 1)
    (hζ : Pairwise fun i j : Fin N => IsUnit (ζ ^ (i : ℕ) - ζ ^ (j : ℕ))) (a : A) :
    torsorEquiv (θ := θ) hN hζN hζ (1 ⊗ₜ AdjoinRoot.of _ a) =
      algebraMap (RootAlg (θ : A) N) (Fin N → RootAlg (θ : A) N) (AdjoinRoot.of _ a) := by
  have h : (1 : RootAlg (θ : A) N) ⊗ₜ[A] AdjoinRoot.of (X ^ N - C (θ : A)) a =
      algebraMap (RootAlg (θ : A) N) _ (AdjoinRoot.of _ a) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [show AdjoinRoot.of (X ^ N - C (θ : A)) a = algebraMap A (RootAlg (θ : A) N) a from rfl,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  rw [h, AlgEquiv.commutes]

/-- **The torsor isomorphism is `x ⊗ y ↦ (x · σ_{ζ^k}(y))_k`.** -/
theorem torsorEquiv_tmul (hN : 0 < N) (hζN : ζ ^ N = 1)
    (hζ : Pairwise fun i j : Fin N => IsUnit (ζ ^ (i : ℕ) - ζ ^ (j : ℕ)))
    (x y : RootAlg (θ : A) N) (k : Fin N) :
    torsorEquiv hN hζN hζ (x ⊗ₜ y) k =
      x * rootActionHom (θ : A) N (ζ ^ (k : ℕ)) (pow_rootOfUnity hζN k) y := by
  have hx : x ⊗ₜ[A] y = algebraMap (RootAlg (θ : A) N) _ x * (1 ⊗ₜ y) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hx, map_mul, AlgEquiv.commutes, Pi.mul_apply]
  congr 1
  have key : (Pi.evalRingHom (fun _ : Fin N => RootAlg (θ : A) N) k).comp
      ((torsorEquiv hN hζN hζ).toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := A) (A := RootAlg (θ : A) N)).toRingHom) =
      rootActionHom (θ : A) N (ζ ^ (k : ℕ)) (pow_rootOfUnity hζN k) := by
    apply AdjoinRoot.ringHom_ext
    · ext a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, RingEquiv.toRingHom_eq_coe,
        AlgEquiv.toRingEquiv_toRingHom, Pi.evalRingHom_apply, rootActionHom_of]
      rw [torsorEquiv_one_tmul_of]; rfl
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, RingEquiv.toRingHom_eq_coe,
        AlgEquiv.toRingEquiv_toRingHom, Pi.evalRingHom_apply, rootActionHom_root]
      rw [torsorEquiv_one_tmul_root]; rfl
  exact congr($key y)

end Torsor
end Iut.SourceFaithful.GateACuspRootEtale

#print axioms Iut.SourceFaithful.GateACuspRootEtale.rootAlg_etale
#print axioms Iut.SourceFaithful.GateACuspRootEtale.baseChangeEquiv
#print axioms Iut.SourceFaithful.GateACuspRootEtale.splitEquiv
#print axioms Iut.SourceFaithful.GateACuspRootEtale.torsorEquiv
#print axioms Iut.SourceFaithful.GateACuspRootEtale.torsorEquiv_tmul
