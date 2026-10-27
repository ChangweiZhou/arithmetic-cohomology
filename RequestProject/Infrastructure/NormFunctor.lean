import RequestProject.Mumford.UniversalWeierstrass.Deligne
import RequestProject.Infrastructure.RankOneDet

/-!
# The norm of line bundles along a finite flat divisor, as a functor

General infrastructure over a commutative ring `k`. Let `B` be a `k`-algebra, free of rank `n`.
The norm line `N_{B/k}(L) = Hom_k(det_k B, det_k L)` (`NormLine.lean`) is a functor:

* `normMap e : N(L) ≃ N(L')` for an isomorphism `e : L ≃ L'` of `B`-modules, with
  - `normMap_normOf`: `N(m) ↦ N(e m)`;
  - `normMap_refl` and `normMap_trans`: functoriality.
* `normTensor : N(L) ⊗ N(L') ≃ N(L ⊗_B L')` for invertible (free rank-one) `L`, `L'`.
  `normTensor_normOf`: `N(m) ⊗ N(m') ↦ N(m ⊗ m')` for **every** pair of generators, so the
  isomorphism does not depend on the generators used to build it.

Along a finite divisor `D = V(J) ⊂ Spec R` (`Deligne.lean`), the norm-convention pairing
`⟨𝒪(D), M⟩ = N_D(M|_D)` inherits these: `pairingMap` and `pairingMap_pairingOf`.
-/

noncomputable section

open Module TensorProduct

namespace ArithCoh.Infrastructure

open ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B]
  {L L' L'' : Type*} [AddCommGroup L] [Module B L] [Module k L] [IsScalarTower k B L]
  [AddCommGroup L'] [Module B L'] [Module k L'] [IsScalarTower k B L']
  [AddCommGroup L''] [Module B L''] [Module k L''] [IsScalarTower k B L''] (n : ℕ)

/-- Pullback of top forms along `e : L → L'`. -/
def topPullback (e : L →ₗ[B] L') : TopForms k L' n →ₗ[k] TopForms k L n where
  toFun ω := ω.compLinearMap (e.restrictScalars k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma topPullback_apply (e : L →ₗ[B] L') (ω : TopForms k L' n) (v : Fin n → L) :
    topPullback n e ω v = ω (fun i => e (v i)) := rfl

/-- **The norm functor on isomorphisms.** -/
def normMap (e : L ≃ₗ[B] L') : normLine k B L n ≃ₗ[k] normLine k B L' n where
  toFun φ := φ ∘ₗ topPullback n e.toLinearMap
  invFun φ := φ ∘ₗ topPullback n e.symm.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := by
    refine LinearMap.ext fun ω => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply]
    congr 1
    refine AlternatingMap.ext fun v => ?_
    simp
  right_inv φ := by
    refine LinearMap.ext fun ω => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply]
    congr 1
    refine AlternatingMap.ext fun v => ?_
    simp

/-- **`N(m) ↦ N(e m)`.** -/
theorem normMap_normOf (e : L ≃ₗ[B] L') (m : L) :
    normMap n e (normOf (k := k) (B := B) n m) = normOf (k := k) (B := B) n (e m) := by
  refine LinearMap.ext fun ω => AlternatingMap.ext fun v => ?_
  simp [normMap, map_smul]

theorem normMap_refl : normMap (k := k) (B := B) (L := L) n (LinearEquiv.refl B L) =
    LinearEquiv.refl k _ := by
  refine LinearEquiv.ext fun φ => LinearMap.ext fun ω => ?_
  simp only [normMap, LinearEquiv.coe_mk, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.refl_apply]
  congr 1

theorem normMap_trans (e : L ≃ₗ[B] L') (e' : L' ≃ₗ[B] L'') :
    normMap (k := k) n (e.trans e') = (normMap n e).trans (normMap n e') := by
  refine LinearEquiv.ext fun φ => LinearMap.ext fun ω => ?_
  simp only [normMap, LinearEquiv.coe_mk, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.trans_apply]
  congr 1

/-! ### Multiplicativity for invertible modules -/

section Tensor

variable (bB : Basis (Fin n) k B)

include bB in
lemma mulBy_bijective_of_basis {M : Type*} [AddCommGroup M] [Module B M] [Module k M]
    [IsScalarTower k B M] (b : Basis Unit B M) :
    Function.Bijective (mulBy (k := k) (B := B) (b ())) := by
  constructor
  · intro x y h
    simp only [mulBy_apply] at h
    have := congrArg (fun z => b.repr z ()) h
    simpa using this
  · intro z
    refine ⟨b.repr z (), ?_⟩
    simp only [mulBy_apply]
    conv_rhs => rw [← b.sum_repr z]
    simp

lemma coef_unique' {M : Type*} [AddCommGroup M] [Module k M] {m : M}
    (h : ∀ f : M, ∃! c : k, f = c • m) {f : M} {c : k} (hc : f = c • m) : (h f).choose = c :=
  ((h f).choose_spec.2 c hc).symm

/-- A free rank-one module from a generator with unique coefficients. -/
def basisOfUnique' {M : Type*} [AddCommGroup M] [Module k M] (m : M)
    (h : ∀ f : M, ∃! c : k, f = c • m) : Basis Unit k M :=
  Basis.ofEquivFun
    { toFun := fun f _ => (h f).choose
      invFun := fun c => c () • m
      map_add' := fun f g => by
        funext u
        show (h (f + g)).choose = (h f).choose + (h g).choose
        exact coef_unique' h (by rw [add_smul, ← (h f).choose_spec.1, ← (h g).choose_spec.1])
      map_smul' := fun c f => by
        funext u
        show (h (c • f)).choose = c * (h f).choose
        exact coef_unique' h (by rw [mul_smul, ← (h f).choose_spec.1])
      left_inv := fun f => ((h f).choose_spec.1).symm
      right_inv := fun c => by
        funext u
        exact coef_unique' h rfl }

lemma basisOfUnique'_apply {M : Type*} [AddCommGroup M] [Module k M] (m : M)
    (h : ∀ f : M, ∃! c : k, f = c • m) (u : Unit) : basisOfUnique' m h u = m := by
  simp [basisOfUnique']

/-- `N(L)` is a line, with basis `N(l)`. -/
def normBasis {M : Type*} [AddCommGroup M] [Module B M] [Module k M] [IsScalarTower k B M]
    (b : Basis Unit B M) : Basis Unit k (normLine k B M n) :=
  basisOfUnique' (normOf (k := k) (B := B) n (b ()))
    (normOf_generator bB (b ()) (mulBy_bijective_of_basis n bB b))

lemma normBasis_apply {M : Type*} [AddCommGroup M] [Module B M] [Module k M]
    [IsScalarTower k B M] (b : Basis Unit B M) (u : Unit) :
    normBasis n bB b u = normOf (k := k) (B := B) n (b ()) :=
  basisOfUnique'_apply _ _ u

variable [Module.Free B L] [Module.Free B L']

/-- The basis `l ⊗ l'` of `L ⊗_B L'`. -/
def tensorUnitBasis (b : Basis Unit B L) (b' : Basis Unit B L') : Basis Unit B (L ⊗[B] L') :=
  (b.tensorProduct b').reindex (Equiv.ofUnique _ _)

lemma tensorUnitBasis_apply (b : Basis Unit B L) (b' : Basis Unit B L') (u : Unit) :
    tensorUnitBasis b b' u = b () ⊗ₜ b' () := by
  simp only [tensorUnitBasis, Basis.reindex_apply]
  exact Basis.tensorProduct_apply b b' () ()

/-- **`N(L) ⊗ N(L') ≃ N(L ⊗ L')`**, built from generators `l`, `l'`. -/
def normTensor (b : Basis Unit B L) (b' : Basis Unit B L') :
    normLine k B L n ⊗[k] normLine k B L' n ≃ₗ[k] normLine k B (L ⊗[B] L') n :=
  lineEquiv ((normBasis n bB b).tensorProduct (normBasis n bB b'))
    (normBasis n bB (tensorUnitBasis b b'))

/-- **Independence of the generators**: `N(m) ⊗ N(m') ↦ N(m ⊗ m')` for every `m`, `m'`. -/
theorem normTensor_normOf (b : Basis Unit B L) (b' : Basis Unit B L') (m : L) (m' : L') :
    normTensor n bB b b' (normOf (k := k) (B := B) n m ⊗ₜ normOf (k := k) (B := B) n m') =
      normOf (k := k) (B := B) n (m ⊗ₜ[B] m') := by
  have hm : m = b.repr m () • b () := by
    conv_lhs => rw [← b.sum_repr m]
    simp
  have hm' : m' = b'.repr m' () • b' () := by
    conv_lhs => rw [← b'.sum_repr m']
    simp
  set u := b.repr m ()
  set u' := b'.repr m' ()
  have e1 : normTensor n bB b b' (normOf (k := k) (B := B) n (b ()) ⊗ₜ
      normOf (k := k) (B := B) n (b' ())) = normOf (k := k) (B := B) n (b () ⊗ₜ[B] b' ()) := by
    rw [← normBasis_apply n bB b (), ← normBasis_apply n bB b' (),
      ← Basis.tensorProduct_apply, normTensor, lineEquiv_apply, normBasis_apply,
      tensorUnitBasis_apply]
  rw [hm, hm', normOf_smul bB, normOf_smul bB, TensorProduct.smul_tmul_smul, map_smul, e1,
    TensorProduct.smul_tmul_smul, normOf_smul bB,
    show Algebra.norm k (u * u') = Algebra.norm k u * Algebra.norm k u' from map_mul _ _ _]

end Tensor

/-! ### Along a finite divisor -/

section Divisor

variable {R : Type*} [CommRing R] [Algebra k R] (D : FiniteDivisor (k := k) R)
  {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- **The pairing `⟨𝒪(D), ·⟩` on isomorphisms**: `M ≃ M'` induces `N_D(M|_D) ≃ N_D(M'|_D)`. -/
def pairingMap (e : M ≃ₗ[R] M') : pairing D M ≃ₗ[k] pairing D M' :=
  normMap D.d ((LinearEquiv.baseChange R (R ⧸ D.J) M M' e))

theorem pairingMap_pairingOf (e : M ≃ₗ[R] M') (m : M) :
    pairingMap D e (pairingOf D m) = pairingOf D (e m) := by
  rw [pairingMap, pairingOf, pairingOf, normMap_normOf, LinearEquiv.baseChange_tmul]

theorem pairingMap_trans {M'' : Type*} [AddCommGroup M''] [Module R M''] (e : M ≃ₗ[R] M')
    (e' : M' ≃ₗ[R] M'') :
    pairingMap D (e.trans e') = (pairingMap D e).trans (pairingMap D e') := by
  rw [pairingMap, pairingMap, pairingMap, ← normMap_trans]
  congr 1
  refine LinearEquiv.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a b => simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

end Divisor

end ArithCoh.Infrastructure
