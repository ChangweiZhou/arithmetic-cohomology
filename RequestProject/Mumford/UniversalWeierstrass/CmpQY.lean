import RequestProject.Mumford.UniversalWeierstrass.TwistQY
import RequestProject.Mumford.UniversalWeierstrass.NormMap
import RequestProject.Infrastructure.BaseChangeIncl

/-!
# Near `O`, `𝒪(n·O − Q) = 𝒪(n·O)`: the norms along `j·O` agree

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §36 and the committed receipt.

Let `Q = (x₀, y₀)` with `y₀` a unit. On `D₊Y`, `L(−Q) ⊂ L` for `L = 𝒪(n·O)`.
* `gY j = 1 − (y₀ z)^{j+1}` vanishes at `Q` and is `≡ 1 mod I_O^j`. Since `z(Q) = 1/y₀`,
  `gY · L ⊂ L(−Q)`. By `baseChange_bijective_mod` the inclusion becomes an isomorphism on `j·O`.
* `cmpPY n : N_{nO}((L(−Q) ⊗ ω⁻¹)|_{nO}) ≃ N_{nO}((L ⊗ ω⁻¹)|_{nO})` for `n ≥ 0`, and `cmpNY m` for
  `L = 𝒪(−m·O)`.
* **`cmpPY_eq`, `cmpNY_eq`: each is the functoriality map `pairingMap` of the inclusion.** So it
  involves no choice.
-/

open Module TensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (x₀ y₀ : k)
  (hQ : y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)
  (hy : IsUnit y₀)

/-- `gY j = 1 − (y₀ z)^{j+1}`: `0` at `Q`, `≡ 1` modulo `I_O^j`. -/
def gY (j : ℕ) : YRing W := 1 - (algebraMap k (YRing W) y₀ * zY W) ^ (j + 1)

lemma evOv_gY (j : ℕ) : evOv W x₀ y₀ hQ hy (resY W (gY W y₀ j)) = 0 := by
  have h1 : evOv W x₀ y₀ hQ hy (resY W (algebraMap k (YRing W) y₀ * zY W)) = 1 := by
    rw [map_mul, AlgHom.commutes, resY_zY, map_mul, evOv_algebraMap, evOv_ovY]
    rw [show ((hy.unit ^ (-1 : ℤ) : kˣ) : k) = ((hy.unit⁻¹ : kˣ) : k) by rw [zpow_neg_one]]
    exact IsUnit.mul_val_inv hy
  rw [gY, map_sub, map_one, map_pow, map_sub, map_one, map_pow, h1, one_pow, sub_self]

lemma one_sub_gY_mem (j : ℕ) : 1 - gY W y₀ j ∈ IO W ^ j := by
  rw [gY, sub_sub_cancel, mul_pow]
  refine Ideal.mul_mem_left _ _ ?_
  exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow (zY_mem_IO W) _)

lemma zeroSectionHom_gY (j : ℕ) : zeroSectionHom W (gY W y₀ j) = 1 := by
  rw [gY, map_sub, map_one, map_pow, map_mul, zeroSectionHom_zY, mul_zero, zero_pow (by omega),
    sub_zero]

lemma gY_smul_mem {N : Submodule (YRing W) (OvRing W)} {h : OvRing W} (hh : h ∈ N) (j : ℕ) :
    gY W y₀ j • h ∈ N ⊓ kerOv W x₀ y₀ hQ hy :=
  ⟨N.smul_mem _ hh, show evOv W x₀ y₀ hQ hy (gY W y₀ j • h) = 0 by
    rw [smul_YOv, map_mul, evOv_gY, zero_mul]⟩

/-! ### The comparison maps on `D₊Y` -/

section Cmp

variable (N : Submodule (YRing W) (OvRing W)) (j : ℕ)

/-- The inclusion `(N ∩ ker evOv) ⊗ ω⁻¹ → N ⊗ ω⁻¹`. -/
def ιQY : ↥(N ⊓ kerOv W x₀ y₀ hQ hy) ⊗[YRing W] ωYinv W →ₗ[YRing W] ↥N ⊗[YRing W] ωYinv W :=
  (Submodule.inclusion (inf_le_left : N ⊓ kerOv W x₀ y₀ hQ hy ≤ N)).rTensor _

/-- Multiplication by `gY j`, `N ⊗ ω⁻¹ → (N ∩ ker evOv) ⊗ ω⁻¹`. -/
def ψQY : ↥N ⊗[YRing W] ωYinv W →ₗ[YRing W] ↥(N ⊓ kerOv W x₀ y₀ hQ hy) ⊗[YRing W] ωYinv W :=
  LinearMap.rTensor _
    { toFun := fun h => ⟨gY W y₀ j • (h : OvRing W), gY_smul_mem W x₀ y₀ hQ hy h.2 j⟩
      map_add' := fun a b => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c a => Subtype.ext (by simp only [Submodule.coe_smul, RingHom.id_apply]; rw [smul_comm]) }

lemma ψQY_ιQY (x) : ψQY W x₀ y₀ hQ hy N j (ιQY W x₀ y₀ hQ hy N x) = gY W y₀ j • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul h ψ =>
    rw [ιQY, LinearMap.rTensor_tmul, ψQY, LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]

lemma ιQY_ψQY (x) : ιQY W x₀ y₀ hQ hy N (ψQY W x₀ y₀ hQ hy N j x) = gY W y₀ j • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul h ψ =>
    rw [ψQY, LinearMap.rTensor_tmul, ιQY, LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]

/-- **On `j·O` the inclusion is an isomorphism.** -/
theorem ιQY_bijective : Function.Bijective
    (LinearMap.baseChange (YRing W ⧸ IO W ^ j) (ιQY W x₀ y₀ hQ hy N)) :=
  baseChange_bijective_mod (IO W ^ j) _ (ψQY W x₀ y₀ hQ hy N j) (gY W y₀ j)
    (ψQY_ιQY W x₀ y₀ hQ hy N j) (ιQY_ψQY W x₀ y₀ hQ hy N j) (one_sub_gY_mem W y₀ j)

/-- If `1 ⊗ m` generates `O_{jO} ⊗ (N ⊗ ω⁻¹)`, so does `1 ⊗ m'` for any `m'` with `ι m' = gY • m`. -/
theorem mulBy_gen_of (m : ↥N ⊗[YRing W] ωYinv W)
    (hm : Function.Bijective (mulBy (k := k) (B := YRing W ⧸ IO W ^ j)
      ((1 : YRing W ⧸ IO W ^ j) ⊗ₜ[YRing W] m)))
    (m' : ↥(N ⊓ kerOv W x₀ y₀ hQ hy) ⊗[YRing W] ωYinv W)
    (hm' : ιQY W x₀ y₀ hQ hy N m' = gY W y₀ j • m) :
    Function.Bijective (mulBy (k := k) (B := YRing W ⧸ IO W ^ j)
      ((1 : YRing W ⧸ IO W ^ j) ⊗ₜ[YRing W] m')) := by
  set BC := LinearMap.baseChange (YRing W ⧸ IO W ^ j) (ιQY W x₀ y₀ hQ hy N)
  have hBC := ιQY_bijective W x₀ y₀ hQ hy N j
  have key : ∀ b : YRing W ⧸ IO W ^ j, BC (b • ((1 : YRing W ⧸ IO W ^ j) ⊗ₜ[YRing W] m')) =
      b • ((1 : YRing W ⧸ IO W ^ j) ⊗ₜ[YRing W] m) := by
    intro b
    rw [map_smul, LinearMap.baseChange_tmul, hm', tmul_smul_of_sub_mem _ _ (one_sub_gY_mem W y₀ j)]
  constructor
  · intro a b hab
    simp only [mulBy_apply] at hab
    have := congrArg BC hab
    rw [key, key] at this
    exact hm.1 this
  · intro t
    obtain ⟨b, hb⟩ := hm.2 (BC t)
    refine ⟨b, hBC.1 ?_⟩
    simp only [mulBy_apply] at hb ⊢
    rw [key, hb]

end Cmp

/-! ### `n ≥ 0` -/

/-- `L(−Q) ⊗ ω⁻¹` on `D₊Y`, `L = 𝒪(n·O)`. -/
abbrev MPY (n : ℕ) := ↥(LYP W x₀ y₀ hQ hy n) ⊗[YRing W] ωYinv W

/-- Its local generator at `O`: `gY · e_n ⊗ θ^∨`. -/
def m0PY (n : ℕ) : MPY W x₀ y₀ hQ hy n :=
  (⟨gY W y₀ n • (eN W n : OvRing W), gY_smul_mem W x₀ y₀ hQ hy (eN W n).2 n⟩ :
    ↥(LYP W x₀ y₀ hQ hy n)) ⊗ₜ θdual W

lemma ιQY_m0PY (n : ℕ) : ιQY W x₀ y₀ hQ hy (MtwY W n) (m0PY W x₀ y₀ hQ hy n) = gY W y₀ n • m0 W n := by
  rw [m0PY, ιQY, LinearMap.rTensor_tmul, m0, TensorProduct.smul_tmul']; rfl

/-- **`N_{nO}((L(−Q) ⊗ ω⁻¹)|_{nO})`**, free of rank one on `N(gY · e_n ⊗ θ^∨)`. -/
def pairingPYBasis (n : ℕ) : Basis Unit k (pairing (nODiv W n) (MPY W x₀ y₀ hQ hy n)) :=
  basisOfUnique (pairingOf (nODiv W n) (m0PY W x₀ y₀ hQ hy n)) (fun f =>
    normOf_generator (onoBasis W n) _ (mulBy_gen_of W x₀ y₀ hQ hy (MtwY W n) n (m0 W n)
      (restrict_generator W (le_refl n)) _ (ιQY_m0PY W x₀ y₀ hQ hy n)) f)

/-- **The comparison** `N_{nO}(L(−Q) ⊗ ω⁻¹) ≃ N_{nO}(L ⊗ ω⁻¹)`. -/
def cmpPY (n : ℕ) : pairing (nODiv W n) (MPY W x₀ y₀ hQ hy n) ≃ₗ[k] pairingN W n :=
  lineEquiv (pairingPYBasis W x₀ y₀ hQ hy n) (pairingBasis W n)

lemma cmpPY_gen (n : ℕ) :
    cmpPY W x₀ y₀ hQ hy n (pairingPYBasis W x₀ y₀ hQ hy n ()) = pairingGen W n := by
  rw [cmpPY, lineEquiv_apply]; exact basisOfUnique_apply _ _ _

/-- **`cmpPY` is the map induced by the inclusion `L(−Q) ⊂ L`.** -/
theorem cmpPY_eq (n : ℕ) :
    (cmpPY W x₀ y₀ hQ hy n : _ →ₗ[k] _) = pairingMap (nODiv W n) (ιQY W x₀ y₀ hQ hy (MtwY W n)) := by
  refine (pairingPYBasis W x₀ y₀ hQ hy n).ext fun u => ?_
  rw [LinearEquiv.coe_coe, cmpPY_gen,
    show pairingPYBasis W x₀ y₀ hQ hy n u = pairingOf (nODiv W n) (m0PY W x₀ y₀ hQ hy n) from
      basisOfUnique_apply _ _ _,
    pairingMap_pairingOf, ιQY_m0PY, pairingOf_smul,
    show Algebra.norm k (Ideal.Quotient.mk (nODiv W n).J (gY W y₀ n)) = zeroSectionHom W (gY W y₀ n) ^ n
      from norm_nODiv W n _, zeroSectionHom_gY, one_pow, one_smul]
  rfl

/-! ### `n = −m < 0` -/

/-- `L(−Q) ⊗ ω⁻¹` on `D₊Y`, `L = 𝒪(−m·O)`. -/
abbrev MNY (m : ℕ) := ↥(LYN W x₀ y₀ hQ hy m) ⊗[YRing W] ωYinv W

/-- Its local generator at `O`: `gY · e_{−m} ⊗ θ^∨`. -/
def m0NY (m : ℕ) : MNY W x₀ y₀ hQ hy m :=
  (⟨gY W y₀ m • (eG W (-(m : ℤ)) : OvRing W), gY_smul_mem W x₀ y₀ hQ hy (eG W _).2 m⟩ :
    ↥(LYN W x₀ y₀ hQ hy m)) ⊗ₜ θdual W

lemma ιQY_m0NY (m : ℕ) :
    ιQY W x₀ y₀ hQ hy (FilY W (-(m : ℤ))) (m0NY W x₀ y₀ hQ hy m) = gY W y₀ m • m0G W (-(m : ℤ)) := by
  rw [m0NY, ιQY, LinearMap.rTensor_tmul, m0G, TensorProduct.smul_tmul']; rfl

/-- **`N_{mO}((L(−Q) ⊗ ω⁻¹)|_{mO})`**, free of rank one. -/
def pairingNYBasis (m : ℕ) : Basis Unit k (pairing (nODiv W m) (MNY W x₀ y₀ hQ hy m)) :=
  basisOfUnique (pairingOf (nODiv W m) (m0NY W x₀ y₀ hQ hy m)) (fun f =>
    normOf_generator (onoBasis W m) _ (mulBy_gen_of W x₀ y₀ hQ hy (FilY W (-(m : ℤ))) m
      (m0G W _) (restrictG_generator W _ m) _ (ιQY_m0NY W x₀ y₀ hQ hy m)) f)

/-- **The comparison** `N_{mO}(L(−Q) ⊗ ω⁻¹) ≃ N_{mO}(L ⊗ ω⁻¹)`, `L = 𝒪(−m·O)`. -/
def cmpNY (m : ℕ) : pairing (nODiv W m) (MNY W x₀ y₀ hQ hy m) ≃ₗ[k] pairingG W (-(m : ℤ)) m :=
  lineEquiv (pairingNYBasis W x₀ y₀ hQ hy m) (pairingBasisG W _ m)

lemma cmpNY_gen (m : ℕ) :
    cmpNY W x₀ y₀ hQ hy m (pairingNYBasis W x₀ y₀ hQ hy m ()) = pairingGenG W _ m := by
  rw [cmpNY, lineEquiv_apply]; exact basisOfUnique_apply _ _ _

/-- **`cmpNY` is the map induced by the inclusion.** -/
theorem cmpNY_eq (m : ℕ) :
    (cmpNY W x₀ y₀ hQ hy m : _ →ₗ[k] _) =
      pairingMap (nODiv W m) (ιQY W x₀ y₀ hQ hy (FilY W (-(m : ℤ)))) := by
  refine (pairingNYBasis W x₀ y₀ hQ hy m).ext fun u => ?_
  rw [LinearEquiv.coe_coe, cmpNY_gen,
    show pairingNYBasis W x₀ y₀ hQ hy m u = pairingOf (nODiv W m) (m0NY W x₀ y₀ hQ hy m) from
      basisOfUnique_apply _ _ _,
    pairingMap_pairingOf, ιQY_m0NY, pairingOf_smul,
    show Algebra.norm k (Ideal.Quotient.mk (nODiv W m).J (gY W y₀ m)) = zeroSectionHom W (gY W y₀ m) ^ m
      from norm_nODiv W m _, zeroSectionHom_gY, one_pow, one_smul]
  rfl

end ArithCoh.UniversalWeierstrass
