import RequestProject.Mumford.UniversalWeierstrass.TwistN
import RequestProject.Mumford.UniversalWeierstrass.Lambda
import RequestProject.Infrastructure.DetLine
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# `λ(𝒪(n·O))` and the determinant isomorphisms of the restriction sequences

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §15 and the committed receipt.

`lam W N = det H⁰(𝒪(N·O)) ⊗ (det H¹(𝒪(N·O)))^∨`, as the `DetLine` of `H¹ → H⁰`. This is the
cohomological indexing of the constitution.

**The restriction sequence** `0 → 𝒪(N·O) → 𝒪((N+1)·O) → 𝒪((N+1)·O)|_O → 0` gives:
* `restrictIso W n : λ(𝒪((n+2)·O)) ≃ λ(𝒪((n+1)·O)) ⊗ 𝒪((n+2)·O)|_O`, for `N = n + 1 ≥ 1`. Here
  `0 → H⁰(N) → H⁰(N+1) → L|_O → 0` is exact and both `H¹` vanish.
  - `restrictIso_gen` says it is the determinant isomorphism of that short exact sequence. For
    **every** basis `b` of `H⁰(N)` and **every** complement `ℓ` of `H⁰(N)` in `H⁰(N+1)`, it sends
    `det(b, ℓ) ↦ det(b) ⊗ ℓ|_O`. So it involves no choice.
* `restrictIsoZero W : λ(𝒪(O)) ≃ λ(𝒪) ⊗ 𝒪(O)|_O`, the case `N = 0`. Here `H⁰(0) ≅ H⁰(1)`, and the
  connecting map `δ : 𝒪(O)|_O ≅ H¹(𝒪)` is an isomorphism (`deltaEquiv`).
  - `restrictIsoZero_gen` says that for every generator `t` of `H⁰(𝒪)` and every generator `q` of
    `𝒪(O)|_O`, it sends `det(t) ↦ det(t) ⊗ (δq)^∨ ⊗ q`.
-/

open Polynomial Module TensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure (DetLine gen genBasis gen_change Split)

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### Finiteness of `H¹` -/

instance h1N_free (N : ℕ) : Module.Free k (H1N W N) := by
  rcases N with _ | n
  · infer_instance
  · haveI := h1N_subsingleton W (n := n + 1) (by omega); infer_instance

instance h1N_finite (N : ℕ) : Module.Finite k (H1N W N) := by
  rcases N with _ | n
  · infer_instance
  · haveI := h1N_subsingleton W (n := n + 1) (by omega); infer_instance

lemma finrank_H1N_succ (n : ℕ) : finrank k (H1N W (n + 1)) = 0 := by
  haveI := h1N_subsingleton W (n := n + 1) (by omega)
  exact finrank_zero_of_subsingleton

lemma finrank_H1N_zero : finrank k (H1N W 0) = 1 := by
  rw [LinearEquiv.finrank_eq ((h1NZeroEquiv W).trans (h1Equiv W)), finrank_self]

/-! ### The determinant line -/

/-- **`λ(𝒪(N·O)) = det H⁰ ⊗ (det H¹)^∨`.** -/
abbrev lam (N : ℕ) := DetLine k (H1N W N) (H0N W N)

/-- The empty basis of `H¹(𝒪((n+1)·O)) = 0`. -/
def h1EmptyBasis (n : ℕ) : Basis (Fin (finrank k (H1N W (n + 1)))) k (H1N W (n + 1)) :=
  haveI := h1N_subsingleton W (n := n + 1) (by omega)
  (Basis.empty (H1N W (n + 1)) : Basis (Fin 0) k (H1N W (n + 1))).reindex
    (finCongr (finrank_H1N_succ W n).symm)

/-! ### The split inclusions `H⁰(N) → H⁰(N+1)`, `N ≥ 1` -/

lemma h0Incl_injective (n : ℕ) : Function.Injective (h0Incl W n) := by
  intro a b h
  apply h0Val_injective W n
  have := congrArg (h0Val W (n + 1)) h
  rwa [h0Val_incl, h0Val_incl] at this

/-- The section of weight `n + 2`, a complement of `H⁰(𝒪((n+1)·O))` in `H⁰(𝒪((n+2)·O))`. -/
def newSec (n : ℕ) : H0N W (n + 1 + 1) := h0Sec W (n + 1 + 1) ⟨n + 1, by simp [rk]⟩

lemma secIdx_succ (n : ℕ) : secIdx (n + 1) = wtIdx ((n : ℤ) + 2) := by
  simp only [secIdx, secWt, if_neg (Nat.succ_ne_zero n)]
  congr 1

lemma h0Val_newSec (n : ℕ) : h0Val W (n + 1 + 1) (newSec W n) = ovBasis W (wtIdx (n + 2)) := by
  rw [newSec, h0Val_sec]
  exact congrArg _ (secIdx_succ n)

lemma lc_newSec (n : ℕ) : lc W (n + 2) (h0Val W (n + 1 + 1) (newSec W n)) = 1 := by
  rw [h0Val_newSec]
  have := lc_basis (W := W) (wtIdx ((n : ℤ) + 2))
  rwa [wt_wtIdx] at this

lemma h0Val_mem_Fil (N : ℕ) (a : H0N W N) : h0Val W N a ∈ Fil W N := by
  rw [h0Val_apply, ← Mtw_eq_Fil]; exact ((a : ZRing W × Mtw W N).2).2

/-- **The splitting of `0 → H⁰(N) → H⁰(N+1) → L|_O → 0`** by the weight-`(N+1)` section, with
coordinate the leading coefficient. -/
def splitN (n : ℕ) : Split (h0Incl W (n + 1)) 1 where
  ℓ _ := newSec W n
  π := LinearMap.pi fun _ => lc W (n + 2) ∘ₗ h0Val W (n + 1 + 1)
  π_u x := by
    funext j
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, h0Val_incl, Pi.zero_apply]
    exact lc_eq_zero_of_mem (by
      have := h0Val_mem_Fil W (n + 1) x; push_cast at this ⊢; convert this using 2; ring)
  π_ℓ j := by
    funext i
    simp only [LinearMap.pi_apply, LinearMap.comp_apply]
    rw [Subsingleton.elim i j, Pi.single_eq_same]
    have := lc_newSec W n
    push_cast at this ⊢
    exact this
  ker x hx := by
    have h0 : lc W (n + 2) (h0Val W (n + 1 + 1) x) = 0 := by
      have := congrFun hx 0
      simpa using this
    have hF : h0Val W (n + 1 + 1) x ∈ Fil W ((n + 1 : ℕ) : ℤ) := by
      have h1 := mem_Fil_pred (h0Val_mem_Fil W (n + 2) x) (by push_cast at h0 ⊢; exact h0)
      push_cast at h1 ⊢; convert h1 using 2; ring
    obtain ⟨⟨f, h⟩, hfh⟩ := x
    have hm : (h : OvRing W) ∈ Mtw W (n + 1) := by rw [Mtw_eq_Fil]; exact hF
    refine ⟨⟨(f, ⟨h, hm⟩), (mem_H0N W).mpr ((mem_H0N W).mp hfh)⟩, ?_⟩
    rfl
  inj := h0Incl_injective W (n + 1)

/-- The coordinate basis of `H⁰(𝒪((n+1)·O))`, built from the weight-`0` section by adjoining
the sections of weight `2, 3, …, n + 1` (`Split.top`). -/
def h0b : (n : ℕ) → Basis (Fin (finrank k (H0N W (n + 1)))) k (H0N W (n + 1))
  | 0 => (h0Basis W 1).reindex (finCongr (finrank_H0N W 1).symm)
  | n + 1 => (splitN W n).top (h0b n)

/-- The coordinate generator of `λ(𝒪((n+1)·O))`. -/
def lamGen (n : ℕ) : lam W (n + 1) := gen (h1EmptyBasis W n) (h0b W n)

/-! ### `𝒪(N·O)|_O` as a basis -/

/-- The basis `qGen` of `𝒪((n+1)·O)|_O`. -/
def qBasis (n : ℕ) : Basis Unit k (QN W n) := (Basis.singleton Unit k).map (qEquiv W n).symm

@[simp] lemma qBasis_apply (n : ℕ) (u : Unit) : qBasis W n u = qGen W n := by
  rw [qBasis, Basis.map_apply, Basis.singleton_apply, LinearEquiv.symm_apply_eq, qEquiv_qGen]

lemma eq_smul_qGen (n : ℕ) (q : QN W n) : q = qCoeff W n q • qGen W n := by
  apply (qEquiv W n).injective
  rw [map_smul, qEquiv_qGen, smul_eq_mul, mul_one]
  rfl

/-! ### The restriction isomorphism for `N ≥ 1` -/

/-- **The determinant isomorphism of the restriction sequence** (`N = n + 1 ≥ 1`):
`λ(𝒪((n+2)·O)) ≃ λ(𝒪((n+1)·O)) ⊗ 𝒪((n+2)·O)|_O`. -/
def restrictIso (n : ℕ) : lam W (n + 1 + 1) ≃ₗ[k] lam W (n + 1) ⊗[k] QN W (n + 1) :=
  (genBasis (h1EmptyBasis W (n + 1)) (h0b W (n + 1))).equiv
    ((genBasis (h1EmptyBasis W n) (h0b W n)).tensorProduct (qBasis W (n + 1)))
    (Equiv.prodPUnit (Fin 1)).symm

lemma restrictIso_lamGen (n : ℕ) :
    restrictIso W n (lamGen W (n + 1)) = lamGen W n ⊗ₜ qGen W (n + 1) := by
  have := (genBasis (h1EmptyBasis W (n + 1)) (h0b W (n + 1))).equiv_apply 0
    ((genBasis (h1EmptyBasis W n) (h0b W n)).tensorProduct (qBasis W (n + 1)))
    (Equiv.prodPUnit (Fin 1)).symm
  simp only [ArithCoh.Infrastructure.genBasis_apply, Equiv.prodPUnit_symm_apply,
    Basis.tensorProduct_apply, qBasis_apply] at this
  exact this

lemma h1EmptyBasis_det_self (n : ℕ) (e : Basis (Fin (finrank k (H1N W (n + 1)))) k (H1N W (n + 1))) :
    e = h1EmptyBasis W n := by
  haveI := h1N_subsingleton W (n := n + 1) (by omega)
  ext i; exact Subsingleton.elim _ _

set_option maxHeartbeats 2000000 in
/-- **`restrictIso` is the determinant of the restriction sequence, with no choice.** For every
basis `b` of `H⁰(𝒪((n+1)·O))` and every splitting `s` of `H⁰(N) → H⁰(N+1)` by a complementary
section `s.ℓ 0`, it sends `det(b, s.ℓ 0) ↦ det(b) ⊗ (s.ℓ 0)|_O`. -/
theorem restrictIso_gen (n : ℕ) (s : Split (h0Incl W (n + 1)) 1)
    (b : Basis (Fin (finrank k (H0N W (n + 1)))) k (H0N W (n + 1))) :
    restrictIso W n (gen (h1EmptyBasis W (n + 1)) (s.top b)) =
      gen (h1EmptyBasis W n) b ⊗ₜ qMap W (n + 1) (s.ℓ 0) := by
  have hc := gen_change (h1EmptyBasis W (n + 1)) (h1EmptyBasis W (n + 1))
    ((splitN W n).top (h0b W n)) (s.top b)
  have hb := gen_change (h1EmptyBasis W n) (h1EmptyBasis W n) (h0b W n) b
  have hdet := Split.top_det (splitN W n) s (h0b W n) b
  have hπ : (Matrix.of fun i j => (splitN W n).π (s.ℓ j) i).det =
      qCoeff W (n + 1) (qMap W (n + 1) (s.ℓ 0)) := by
    rw [Matrix.det_unique, Matrix.of_apply]
    simp only [splitN, LinearMap.pi_apply, LinearMap.comp_apply]
    rw [qCoeff_qMap]
    rfl
  rw [hπ] at hdet
  have e1 : gen (h1EmptyBasis W (n + 1)) (s.top b) =
      ((h0b W n).det b * qCoeff W (n + 1) (qMap W (n + 1) (s.ℓ 0))) • lamGen W (n + 1) := by
    rw [hc, hdet, Basis.det_self, mul_one]; rfl
  have e2 : gen (h1EmptyBasis W n) b = (h0b W n).det b • lamGen W n := by
    rw [hb, Basis.det_self, mul_one]; rfl
  have e3 : qMap W (n + 1) (s.ℓ 0) = qCoeff W (n + 1) (qMap W (n + 1) (s.ℓ 0)) • qGen W (n + 1) :=
    eq_smul_qGen W (n + 1) _
  calc restrictIso W n (gen (h1EmptyBasis W (n + 1)) (s.top b))
      = restrictIso W n (((h0b W n).det b * qCoeff W (n + 1) (qMap W (n + 1) (s.ℓ 0))) •
          lamGen W (n + 1)) := congrArg _ e1
    _ = ((h0b W n).det b * qCoeff W (n + 1) (qMap W (n + 1) (s.ℓ 0))) •
          restrictIso W n (lamGen W (n + 1)) := LinearEquiv.map_smul (restrictIso W n) _ _
    _ = ((h0b W n).det b * qCoeff W (n + 1) (qMap W (n + 1) (s.ℓ 0))) •
          (lamGen W n ⊗ₜ[k] qGen W (n + 1)) := by
        rw [restrictIso_lamGen]
    _ = ((h0b W n).det b • lamGen W n) ⊗ₜ[k]
          (qCoeff W (n + 1) (qMap W (n + 1) (s.ℓ 0)) • qGen W (n + 1)) := by
        rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
        congr 1; ring
    _ = _ := by rw [← e2, ← e3]

/-! ### `N = 0`: the connecting map -/

/-- `h1N` of the class of `−h`, the connecting map on representatives. -/
def deltaRaw : Mtw W 1 →ₗ[k] H1N W 0 :=
  -(Submodule.mkQ _ ∘ₗ (Mtw W 1).subtype)

/-- **The connecting map** `δ : 𝒪(O)|_O → H¹(𝒪)` of the restriction sequence `0 → 𝒪 → 𝒪(O) →
𝒪(O)|_O → 0`: lift `q` to `(0, h)` with `h ∈ I_O^{-1}`, and take the class of `d(0, h) = −h`. -/
def delta : QN W 0 →ₗ[k] H1N W 0 :=
  Submodule.liftQ _ (deltaRaw W) (by
    intro h hh
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hh
    rw [LinearMap.mem_ker, deltaRaw, LinearMap.neg_apply, neg_eq_zero, LinearMap.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.subtype_apply]
    exact ⟨(0, -⟨_, hh⟩), by simp⟩)

lemma delta_qGen : delta W (qGen W 0) = -(Submodule.Quotient.mk (ovBasis W i₀) : H1N W 0) := by
  have : wtIdx ((0 : ℕ) + 1 : ℤ) = i₀ := by
    rw [show ((0 : ℕ) + 1 : ℤ) = wt i₀ by simp [wt, i₀], wtIdx_wt]
  simp only [delta, qGen, Submodule.liftQ_apply, deltaRaw, LinearMap.neg_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply]
  rw [this]

lemma h1Equiv_delta_qGen : h1Equiv W (h1NZeroEquiv W (delta W (qGen W 0))) = -1 := by
  rw [delta_qGen, map_neg, map_neg]
  have : h1NZeroEquiv W (Submodule.Quotient.mk (ovBasis W i₀)) = xi W := rfl
  rw [this, h1Equiv_xi]

/-- The basis `[x²/y]` of `H¹(𝒪)`. -/
def h1NBasis : Basis Unit k (H1N W 0) :=
  (Basis.singleton Unit k).map ((h1NZeroEquiv W).trans (h1Equiv W)).symm

lemma h1NBasis_apply (u : Unit) :
    h1NBasis W u = (Submodule.Quotient.mk (ovBasis W i₀) : H1N W 0) := by
  apply ((h1NZeroEquiv W).trans (h1Equiv W)).injective
  rw [h1NBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, Basis.singleton_apply,
    LinearEquiv.trans_apply]
  exact (h1Equiv_xi W).symm

/-- **`δ` is an isomorphism** `𝒪(O)|_O ≅ H¹(𝒪)`. -/
def deltaEquiv : QN W 0 ≃ₗ[k] H1N W 0 :=
  ((qBasis W 0).equiv (h1NBasis W) (Equiv.refl Unit)).trans (LinearEquiv.neg k)

lemma deltaEquiv_eq : (deltaEquiv W : QN W 0 →ₗ[k] H1N W 0) = delta W := by
  refine (qBasis W 0).ext fun u => ?_
  rw [LinearEquiv.coe_coe, deltaEquiv, LinearEquiv.trans_apply, Basis.equiv_apply,
    Equiv.refl_apply, LinearEquiv.coe_neg, Pi.neg_apply, id, h1NBasis_apply, qBasis_apply,
    delta_qGen]

end ArithCoh.UniversalWeierstrass
