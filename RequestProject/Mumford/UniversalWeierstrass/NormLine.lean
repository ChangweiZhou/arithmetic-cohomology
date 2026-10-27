import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Norm.Defs
import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# The norm line of an invertible module over a finite free algebra

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

For a commutative `k`-algebra `B` that is free of rank `n` over `k`, and a `B`-module `L`, the
constitution's norm line is `N_{B/k}(L) = Hom_k(det_k B, det_k L)`. This is the convention of
`DRR/Divisor/NormLine.lean`: `N_{D/S}(L) = Hom_R(det_R π_* 𝒪_D, det_R π_* L)`. We write it dually,
with `det^∨ = top alternating forms`:

  `normLine B L n = (L [⋀^Fin n]→ₗ[k] k) →ₗ[k] (B [⋀^Fin n]→ₗ[k] k)`.

* `normOf m` (`m : L`) is the canonical element induced by `B → L`, `b ↦ b • m`
  (pullback of top forms). It does not depend on any choice of basis.
* `normOf_smul`: `normOf (u • m) = Nm_{B/k}(u) • normOf m`. This is the defining
  multiplicativity of the norm, and the source of all degree factors `c^{deg D}`.
* `normOf_algebraMap_smul`: for `c ∈ k`, `normOf (c • m) = c ^ n • normOf m`.
-/

noncomputable section

namespace ArithCoh.UniversalWeierstrass

open Module

variable (k : Type*) [CommRing k]

/-- Top alternating forms (`(det M)^∨`). -/
abbrev TopForms (M : Type*) [AddCommGroup M] [Module k M] (n : ℕ) := M [⋀^Fin n]→ₗ[k] k

variable {k} {B : Type*} [CommRing B] [Algebra k B]
  {L : Type*} [AddCommGroup L] [Module B L] [Module k L] [IsScalarTower k B L]

variable (k B L) in
/-- **The norm line** `N_{B/k}(L) = Hom_k(det_k B, det_k L)`, in dual (top-form) form. -/
abbrev normLine (n : ℕ) := TopForms k L n →ₗ[k] TopForms k B n

/-- `b ↦ b • m`, as a `k`-linear map `B → L`. -/
def mulBy (m : L) : B →ₗ[k] L where
  toFun b := b • m
  map_add' a b := add_smul a b m
  map_smul' c b := by rw [smul_assoc, RingHom.id_apply]

@[simp] lemma mulBy_apply (m : L) (b : B) : mulBy (k := k) m b = b • m := rfl

/-- The canonical element `N(m)` of the norm line. -/
def normOf (n : ℕ) (m : L) : normLine k B L n where
  toFun ω := ω.compLinearMap (mulBy m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma normOf_apply (n : ℕ) (m : L) (ω : TopForms k L n) (v : Fin n → B) :
    normOf (k := k) (B := B) n m ω v = ω (fun i => v i • m) := rfl

/-- A top form on a free module of rank `n` scales by the determinant. -/
lemma topForm_comp {n : ℕ} (bB : Basis (Fin n) k B) (θ : TopForms k B n) (f : B →ₗ[k] B)
    (v : Fin n → B) : θ (f ∘ v) = LinearMap.det f * θ v := by
  rw [θ.eq_smul_basis_det bB]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Basis.det_comp]
  ring

/-- **The norm rule.** `N(u • m) = Nm_{B/k}(u) • N(m)`. -/
theorem normOf_smul {n : ℕ} (bB : Basis (Fin n) k B) (u : B) (m : L) :
    normOf (k := k) (B := B) n (u • m) = Algebra.norm k u • normOf (k := k) (B := B) n m := by
  refine LinearMap.ext fun ω => AlternatingMap.ext fun v => ?_
  simp only [normOf_apply, LinearMap.smul_apply, AlternatingMap.smul_apply, smul_eq_mul]
  have h := topForm_comp bB (normOf (k := k) (B := B) n m ω) (Algebra.lmul k B u) v
  simp only [normOf_apply, Function.comp_apply] at h
  rw [Algebra.norm_apply]
  have e : (fun i => v i • u • m) = (fun i => (u * v i) • m) := by
    funext i; rw [← mul_smul, mul_comm]
  rw [e]
  exact h

/-- For a scalar `c ∈ k`: `N(c • m) = c ^ n • N(m)`. This is the degree factor of a divisor of
degree `n`. -/
theorem normOf_algebraMap_smul {n : ℕ} (bB : Basis (Fin n) k B) (c : k) (m : L) :
    normOf (k := k) (B := B) n (c • m) = c ^ n • normOf (k := k) (B := B) n m := by
  have : c • m = algebraMap k B c • m := (algebraMap_smul B c m).symm
  rw [this, normOf_smul bB, Algebra.norm_algebraMap_of_basis bB, Fintype.card_fin]

/-- **`N(m)` generates the norm line** when `b ↦ b • m` is a `k`-linear isomorphism `B ≃ L`:
every element of `N_{B/k}(L)` is a unique scalar multiple of `normOf m`. -/
theorem normOf_generator {n : ℕ} (bB : Basis (Fin n) k B) (m : L)
    (hm : Function.Bijective (mulBy (k := k) (B := B) m)) (f : normLine k B L n) :
    ∃! c : k, f = c • normOf (k := k) (B := B) n m := by
  let e : B ≃ₗ[k] L := LinearEquiv.ofBijective (mulBy m) hm
  have he : ∀ b, e b = b • m := fun _ => rfl
  -- the inverse of `normOf m`
  let inv : TopForms k B n → TopForms k L n := fun θ => θ.compLinearMap (e.symm : L →ₗ[k] B)
  have hN : ∀ θ, normOf (k := k) (B := B) n m (inv θ) = θ := by
    intro θ
    refine AlternatingMap.ext fun v => ?_
    simp only [normOf_apply, inv, AlternatingMap.compLinearMap_apply]
    congr 1; funext i
    change e.symm (e (v i)) = v i
    exact e.symm_apply_apply _
  have hN' : ∀ ω, inv (normOf (k := k) (B := B) n m ω) = ω := by
    intro ω
    refine AlternatingMap.ext fun v => ?_
    simp only [normOf_apply, inv, AlternatingMap.compLinearMap_apply]
    congr 1; funext i
    change e (e.symm (v i)) = v i
    exact e.apply_symm_apply _
  let c : k := f (inv bB.det) bB
  have key : ∀ θ : TopForms k B n, θ = θ bB • bB.det := fun θ => θ.eq_smul_basis_det bB
  refine ⟨c, ?_, ?_⟩
  · refine LinearMap.ext fun ω => ?_
    have h1 : ω = (normOf (k := k) (B := B) n m ω bB) • inv bB.det := by
      have := congrArg inv (key (normOf (k := k) (B := B) n m ω))
      rw [hN'] at this
      rw [this]
      refine AlternatingMap.ext fun v => ?_
      have hb : (fun i => e.symm (bB i • m)) = ⇑bB := funext fun i => e.symm_apply_apply (bB i)
      simp [inv, AlternatingMap.compLinearMap_apply, hb, Basis.det_self]
    rw [h1, map_smul, LinearMap.smul_apply, map_smul, hN, key (f (inv bB.det))]
    simp only [c, smul_smul, mul_comm]
  · intro c' hc'
    have := congrArg (fun g : normLine k B L n => g (inv bB.det) bB) hc'
    simp only [LinearMap.smul_apply, hN, AlternatingMap.smul_apply, Basis.det_self, smul_eq_mul,
      mul_one] at this
    exact this.symm

end ArithCoh.UniversalWeierstrass
