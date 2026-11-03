import RequestProject.Mumford.UniversalWeierstrass.TwistQ

/-!
# `λ` along any point step out of `𝒪(n·O)`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §36 and the committed receipt.

The constructions of `TwistQ.lean`, for an arbitrary `PointStep` `C' ⊂ Čech(𝒪(n·O))` with quotient
`k[0]`. Only the step is used, not the shape of `C'`.

* **`n ≥ 0`** (`gP…`). Assume the constant section evaluates to `1` (`hS`). Then:
  - `H¹(C') ≅ H¹(𝒪(n·O))`;
  - `H⁰(C')` has the basis `s_j − e(s_j)·1`;
  - `gR : λ(𝒪(n·O)) ≃ λ(C') ⊗ k`, with `gR_gen : det ↦ (−1)^r det' ⊗ 1`.
* **`n = −m < 0`** (`gN…`). Take lifts `ℓ_j ∈ H¹(C')` of the reference basis of `H¹(𝒪(−m·O))`.
  Then `gRN : λ(𝒪(−m·O)) ≃ λ(C') ⊗ k`, with `gRN_gen : det ↦ det' ⊗ 1`.
-/

open Polynomial Module TensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)
  {C₀' C₁' : Type*} [AddCommGroup C₀'] [Module k C₀'] [AddCommGroup C₁'] [Module k C₁']
  (d' : C₀' →ₗ[k] C₁')

/-! ### `n ≥ 0` -/

section Pos

variable {n : ℕ} (S : PointStep d' (dN W n) k) (hS : S.evH0 (h0ref W n (idx0 W n)) = 1)

include hS in
lemma gP_surjective : Function.Surjective S.evH0 := by
  intro c
  refine ⟨c • h0ref W n (idx0 W n), ?_⟩
  rw [map_smul, hS, smul_eq_mul, mul_one]

/-- `H¹(C') ≅ H¹(𝒪(n·O))`. -/
def gH1Equiv : (C₁' ⧸ LinearMap.range d') ≃ₗ[k] H1N W n :=
  LinearEquiv.ofBijective _ (S.h1Map_bijective_of_surjective (gP_surjective W d' S hS))

lemma gP_hab (y : LinearMap.ker d') : S.evH0 (S.h0Map y) = 0 := by
  rw [← LinearMap.mem_ker, ← PointStep.range_h0Map]; exact ⟨y, rfl⟩

lemma gP_hker (x : H0N W n) (hx : S.evH0 x = 0) : ∃ y, S.h0Map y = x := by
  have : x ∈ LinearMap.ker S.evH0 := hx
  rw [← PointStep.range_h0Map] at this
  exact this

include hS in
lemma gP_zero : S.evH0 (h0refR W n 0) = Basis.singleton Unit k () := by
  rw [h0refR_apply, Basis.singleton_apply]; exact hS

/-- The basis `s_j − e(s_j)·1` of `H⁰(C')`. -/
def gH0Ker : Basis (Fin (rr n)) k (LinearMap.ker d') :=
  kerBasis S.h0Map_injective (gP_hab W d' S) (gP_hker W d' S) (Basis.singleton Unit k)
    (h0refR W n) (gP_zero W d' S hS)

include S hS in
lemma finrank_gH0 : finrank k (LinearMap.ker d') = rr n := by
  rw [finrank_eq_card_basis (gH0Ker W d' S hS), Fintype.card_fin]

/-- The basis of `H⁰(C')`, indexed by `Fin (finrank)`. -/
def gH0Basis : Basis (Fin (finrank k (LinearMap.ker d'))) k (LinearMap.ker d') :=
  (gH0Ker W d' S hS).reindex (finCongr (finrank_gH0 W d' S hS).symm)

/-- The basis of `H¹(C')`, transported from `H¹(𝒪(n·O))`. -/
def gH1Basis : Basis (Fin (finrank k (C₁' ⧸ LinearMap.range d'))) k (C₁' ⧸ LinearMap.range d') :=
  mapB (gH1Equiv W d' S hS).symm (h1ref W n)

/-- The generator of `λ(C')`. -/
def gLamGen : DetLine k (C₁' ⧸ LinearMap.range d') (LinearMap.ker d') :=
  gen (gH1Basis W d' S hS) (gH0Basis W d' S hS)

/-- **The determinant isomorphism of the point step**: `λ(𝒪(n·O)) ≃ λ(C') ⊗ k`. -/
def gR : lam W n ≃ₗ[k] DetLine k (C₁' ⧸ LinearMap.range d') (LinearMap.ker d') ⊗[k] k :=
  (detStepS S.h0Map_injective (gP_hab W d' S) (gP_hker W d' S)
    (Basis.singleton Unit k) (h1ref W n) (gH0Basis W d' S hS) (h0refR W n 0)
    (gP_zero W d' S hS)).trans
    (TensorProduct.congr (detCongr (gH1Equiv W d' S hS).symm (LinearEquiv.refl k _) (h1ref W n)
      (gH0Basis W d' S hS)) (LinearEquiv.refl k k))

/-- **`gR` on reference generators**: `det ↦ (−1)^r det' ⊗ 1`. -/
theorem gR_gen :
    gR W d' S hS (gen (h1ref W n) (h0ref W n)) =
      ((-1 : k) ^ rr n) • (gLamGen W d' S hS ⊗ₜ (1 : k)) := by
  set s0 := splitOfLift S.h0Map_injective (gP_hab W d' S) (gP_hker W d' S)
    (Basis.singleton Unit k) (h0refR W n 0) (gP_zero W d' S hS)
  set T := s0.top (gH0Basis W d' S hS)
  have hM := finrank_H0N_eq W n
  have hFin := s0.finrank_eq (gH0Basis W d' S hS)
  have hdet : (h0ref W n).det T = (-1) ^ rr n := by
    refine det_rotate_unipotent (h0ref W n) hM T
      (fun j => kerCoeff (b := S.evH0) (Basis.singleton Unit k) (h0refR W n) j) (fun j => ?_) ?_
    · have hlt : (j : ℕ) < finrank k (LinearMap.ker d') := by rw [finrank_gH0 W d' S hS]; exact j.isLt
      have : Fin.cast hFin (Fin.cast hM.symm j.castSucc) =
          Fin.castAdd 1 ⟨j, hlt⟩ := Fin.ext (by simp)
      rw [Split.top_apply, this, Fin.append_left, Function.comp_apply, gH0Basis,
        Basis.reindex_apply]
      have hj : (finCongr (finrank_gH0 W d' S hS).symm).symm ⟨j, hlt⟩ = j := Fin.ext rfl
      rw [hj, gH0Ker, a_kerBasis, h0refR_apply, h0refR_apply]
    · have : Fin.cast hFin (Fin.cast hM.symm (Fin.last (rr n))) =
          Fin.natAdd (finrank k (LinearMap.ker d')) 0 :=
        Fin.ext (by simp [finrank_gH0 W d' S hS])
      rw [Split.top_apply, this, Fin.append_right]
      show h0refR W n 0 = _
      rw [h0refR_apply]
  have hsq : ((-1 : k) ^ rr n) * (-1) ^ rr n = 1 := by rw [← mul_pow]; norm_num
  have hg : gen (h1ref W n) (h0ref W n) = ((-1 : k) ^ rr n) • gen (h1ref W n) T := by
    rw [gen_change (h1ref W n) (h1ref W n) (h0ref W n) T, Basis.det_self, mul_one, hdet, smul_smul,
      hsq, one_smul]
  rw [hg, map_smul, gR, LinearEquiv.trans_apply, detStepS_gen _ _ _ _ _ _ _ _ s0,
    TensorProduct.congr_tmul, detCongr_gen, LinearEquiv.refl_apply, mapB_refl]
  congr 2
  show S.evH0 (h0refR W n 0) = 1
  rw [gP_zero W d' S hS, Basis.singleton_apply]

end Pos

/-! ### `n = −m < 0` -/

section Neg

variable {m : ℕ} (hm : 1 ≤ m) (S : PointStep d' (dNeg W m) k)
  (ℓ : Fin (finrank k (H1Neg W m)) → C₁' ⧸ LinearMap.range d')
  (hℓ : ∀ j, S.h1Map (ℓ j) = h1NegBasis W hm j)

include hm in
lemma gN_ev_zero : S.evH0 = 0 := by
  ext x
  rw [H0Neg_trivial W hm x, map_zero]; rfl

/-- `H⁰(C') ≅ H⁰(𝒪(−m·O)) = 0`. -/
def gH0NEquiv : LinearMap.ker d' ≃ₗ[k] H0Neg W m :=
  LinearEquiv.ofBijective _ (S.h0Map_bijective_of_zero (gN_ev_zero W d' hm S))

lemma gN_hcδ (y : k) : S.h1Map (S.conn y) = 0 := by
  rw [← LinearMap.mem_ker, ← PointStep.range_conn]; exact ⟨y, rfl⟩

lemma gN_hkerc (x : C₁' ⧸ LinearMap.range d') (hx : S.h1Map x = 0) : ∃ y, S.conn y = x := by
  have : x ∈ LinearMap.ker S.h1Map := hx
  rw [← PointStep.range_conn] at this
  exact this

/-- The splitting of `k → H¹(C')` by the lifts `ℓ`. -/
def gSplitN : Split S.conn (finrank k (H1Neg W m)) :=
  splitOfLifts (S.conn_injective_of_zero (gN_ev_zero W d' hm S)) (gN_hkerc W d' S) (gN_hcδ W d' S)
    (h1NegBasis W hm) ℓ hℓ

/-- The basis `(δ 1, ℓ)` of `H¹(C')`. -/
def gH1NBasis : Basis (Fin (finrank k (C₁' ⧸ LinearMap.range d'))) k (C₁' ⧸ LinearMap.range d') :=
  (gSplitN W d' hm S ℓ hℓ).top (topL (Basis.singleton Unit k))

/-- The (empty) basis of `H⁰(C')`. -/
def gH0NBasis : Basis (Fin (finrank k (LinearMap.ker d'))) k (LinearMap.ker d') :=
  mapB (gH0NEquiv W d' hm S).symm (h0NegBasis W hm)

/-- The generator of `λ(C')`. -/
def gLamNGen : DetLine k (C₁' ⧸ LinearMap.range d') (LinearMap.ker d') :=
  gen (gH1NBasis W d' hm S ℓ hℓ) (gH0NBasis W d' hm S)

/-- **The determinant isomorphism of the point step**: `λ(𝒪(−m·O)) ≃ λ(C') ⊗ k`. -/
def gRN : lamNeg W m ≃ₗ[k] DetLine k (C₁' ⧸ LinearMap.range d') (LinearMap.ker d') ⊗[k] k :=
  (detStepZ S.h1Map_surjective (gN_hcδ W d' S) (gN_hkerc W d' S)
    (Basis.singleton Unit k) (gSplitN W d' hm S ℓ hℓ) (h0NegBasis W hm)).trans
    (TensorProduct.congr (detCongr (LinearEquiv.refl k _) (gH0NEquiv W d' hm S).symm
      (gH1NBasis W d' hm S ℓ hℓ) (h0NegBasis W hm)) (LinearEquiv.refl k k))

/-- **`gRN` on reference generators**: `det ↦ det' ⊗ 1`. -/
theorem gRN_gen : gRN W d' hm S ℓ hℓ (lamNegGen W hm) = gLamNGen W d' hm S ℓ hℓ ⊗ₜ (1 : k) := by
  rw [lamNegGen, gRN, LinearEquiv.trans_apply,
    detStepZ_gen _ _ _ _ _ _ (gSplitN W d' hm S ℓ hℓ) (topL (Basis.singleton Unit k)) _
      (fun j => (hℓ j).symm),
    TensorProduct.congr_tmul, detCongr_gen, LinearEquiv.refl_apply, mapB_refl, topL_apply,
    Basis.singleton_apply]
  rfl

end Neg

end ArithCoh.UniversalWeierstrass
