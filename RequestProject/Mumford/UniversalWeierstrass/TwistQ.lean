import RequestProject.Mumford.UniversalWeierstrass.LambdaVar
import RequestProject.Mumford.UniversalWeierstrass.RestrictNeg
import RequestProject.Mumford.UniversalWeierstrass.PointBundle
import RequestProject.Infrastructure.CechPointStep
import RequestProject.Infrastructure.PointStepBases

/-!
# `𝒪(n·O − Q)` for every `n ∈ ℤ`, `Q = (x₀, 0)`: Čech complexes, `H⁰`, `H¹`, `λ`, and the
# restriction sequence along `Q`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §34 and the committed receipt.

`Q = (x₀, 0)` does not meet `D₊Y` (`PointBundle.lean`). So `L(−Q)` for `L = 𝒪(n·O)` is `m_Q` on
`D₊Z` and `𝒪(n·O)` on `D₊Y`, and both agree on the overlap (`mQ_overlap`). Its Čech complex is
* `dQP n : m_Q × 𝒪(n·O)(D₊Y) → O(overlap)` for `n ≥ 0`;
* `dQN m : m_Q × 𝒪(−m·O)(D₊Y) → O(overlap)` for `n = −m < 0`.

**The restriction sequence** `0 → L(−Q) → L → k_Q → 0` is a `PointStep` (`stepP`, `stepN`), with
`e` the evaluation at `Q`. Its long exact sequence (`Infrastructure/CechPointStep.lean`) computes
the cohomology of `L(−Q)` from that of `L`:
* `n ≥ 0`. The section `1` evaluates to `1`, so `H⁰(L) → k` is onto. Hence
  `H¹(L(−Q)) ≅ H¹(L)`, and `H⁰(L(−Q))` is the kernel, with the basis `s_j − s_j(Q)·1`
  (`h0QPBasis`).
* `n < 0`. `H⁰(L) = 0`, so `H⁰(L(−Q)) = 0` and `0 → k → H¹(L(−Q)) → H¹(L) → 0`
  (`h1QNBasis`).

**λ.** `lamQP n`, `lamQN m` are free of rank one on explicit basis determinants.
* `rQP n : λ(𝒪(n·O)) ≃ λ(𝒪(n·O − Q)) ⊗ k` and `rQN m : λ(𝒪(−m·O)) ≃ λ(𝒪(−m·O − Q)) ⊗ k` are the
  determinant isomorphisms of the sequence (`detStepS`, `detStepZ`). They are characterized for
  every splitting and every basis (`detStepS_gen`, `detStepZ_gen`).
* `rQP_gen`: `det ↦ (−1)^{r} det' ⊗ 1`, where `r = h⁰(𝒪(n·O)) − 1`. `rQN_gen`: `det ↦ det' ⊗ 1`.
-/

open Polynomial Module TensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)
  (x₀ : k) (hQ : (0 : k) ^ 2 + W.a₁ * x₀ * 0 + W.a₃ * 0 = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)

/-! ### Evaluation at `Q` -/

/-- Evaluation at `Q`, `O(D₊Z) → k`, as a `k`-linear map. -/
def evQk : ZRing W →ₗ[k] k where
  toFun := evQ W x₀ 0 hQ
  map_add' := map_add _
  map_smul' c f := by
    rw [Algebra.smul_def, map_mul, evQ_algebraMap, RingHom.id_apply, smul_eq_mul]

lemma evQk_apply (f : ZRing W) : evQk W x₀ hQ f = evQ W x₀ 0 hQ f := rfl

/-- `m_Q`, as a `k`-module. -/
abbrev mQk := (mQ W x₀ 0 hQ).restrictScalars k

/-! ### The Čech complexes -/

/-- **The Čech differential of `𝒪(n·O − Q)`**, `n ≥ 0`. -/
def dQP (n : ℕ) : (mQk W x₀ hQ × Mtw W n) →ₗ[k] OvRing W :=
  (resZ W).toLinearMap ∘ₗ (mQk W x₀ hQ).subtype ∘ₗ LinearMap.fst k _ _ -
    (Mtw W n).subtype ∘ₗ LinearMap.snd k _ _

@[simp] lemma dQP_apply (n : ℕ) (f : mQk W x₀ hQ) (h : Mtw W n) :
    dQP W x₀ hQ n (f, h) = resZ W f - (h : OvRing W) := rfl

/-- **The Čech differential of `𝒪(−m·O − Q)`.** -/
def dQN (m : ℕ) : (mQk W x₀ hQ × Fil W (-(m : ℤ))) →ₗ[k] OvRing W :=
  (resZ W).toLinearMap ∘ₗ (mQk W x₀ hQ).subtype ∘ₗ LinearMap.fst k _ _ -
    (Fil W _).subtype ∘ₗ LinearMap.snd k _ _

@[simp] lemma dQN_apply (m : ℕ) (f : mQk W x₀ hQ) (h : Fil W (-(m : ℤ))) :
    dQN W x₀ hQ m (f, h) = resZ W f - (h : OvRing W) := rfl

abbrev H0QP (n : ℕ) := LinearMap.ker (dQP W x₀ hQ n)
abbrev H1QP (n : ℕ) := OvRing W ⧸ LinearMap.range (dQP W x₀ hQ n)
abbrev H0QN (m : ℕ) := LinearMap.ker (dQN W x₀ hQ m)
abbrev H1QN (m : ℕ) := OvRing W ⧸ LinearMap.range (dQN W x₀ hQ m)

/-- `λ(𝒪(n·O − Q))`, `n ≥ 0`. -/
abbrev lamQP (n : ℕ) := DetLine k (H1QP W x₀ hQ n) (H0QP W x₀ hQ n)
/-- `λ(𝒪(−m·O − Q))`. -/
abbrev lamQN (m : ℕ) := DetLine k (H1QN W x₀ hQ m) (H0QN W x₀ hQ m)

lemma evQ_mem_zero (f : mQk W x₀ hQ) : evQ W x₀ 0 hQ f = 0 := f.2

/-- `f − f(Q)` lies in `m_Q`. -/
lemma sub_evQ_mem (f : ZRing W) : f - algebraMap k (ZRing W) (evQ W x₀ 0 hQ f) ∈ mQ W x₀ 0 hQ := by
  rw [RingHom.mem_ker, map_sub, evQ_algebraMap, sub_self]

/-! ### The restriction sequences along `Q` -/

/-- **`0 → 𝒪(n·O − Q) → 𝒪(n·O) → k_Q → 0`**, `n ≥ 0`. -/
def stepP (n : ℕ) : PointStep (dQP W x₀ hQ n) (dN W n) k where
  i₀ := LinearMap.prodMap (mQk W x₀ hQ).subtype LinearMap.id
  i₁ := LinearMap.id
  e := evQk W x₀ hQ ∘ₗ LinearMap.fst k _ _
  comm x := rfl
  inj₀ := by
    rintro ⟨f, h⟩ ⟨f', h'⟩ e
    simp only [LinearMap.prodMap_apply, Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext e.1) e.2
  inj₁ := fun _ _ h => h
  e_i₀ x := evQ_mem_zero W x₀ hQ x.1
  ker_e x hx _ := ⟨(⟨x.1, hx⟩, x.2), rfl⟩
  lift_e c := ⟨(algebraMap k (ZRing W) c, 0), by
    simp [evQk_apply, evQ_algebraMap], ⟨_, rfl⟩⟩
  span₁ c := ⟨0, c, by simp⟩

/-- **`0 → 𝒪(−m·O − Q) → 𝒪(−m·O) → k_Q → 0`.** -/
def stepN (m : ℕ) : PointStep (dQN W x₀ hQ m) (dNeg W m) k where
  i₀ := LinearMap.prodMap (mQk W x₀ hQ).subtype LinearMap.id
  i₁ := LinearMap.id
  e := evQk W x₀ hQ ∘ₗ LinearMap.fst k _ _
  comm x := rfl
  inj₀ := by
    rintro ⟨f, h⟩ ⟨f', h'⟩ e
    simp only [LinearMap.prodMap_apply, Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext e.1) e.2
  inj₁ := fun _ _ h => h
  e_i₀ x := evQ_mem_zero W x₀ hQ x.1
  ker_e x hx _ := ⟨(⟨x.1, hx⟩, x.2), rfl⟩
  lift_e c := ⟨(algebraMap k (ZRing W) c, 0), by
    simp [evQk_apply, evQ_algebraMap], ⟨_, rfl⟩⟩
  span₁ c := ⟨0, c, by simp⟩

/-! ### The reference bases of `𝒪(n·O)`, `n ≥ 0` -/

/-- The reference basis of `H⁰(𝒪(n·O))`: `1`, then the sections of weight `2, …, n`. -/
def h0ref : (n : ℕ) → Basis (Fin (finrank k (H0N W n))) k (H0N W n)
  | 0 => h0bZero W
  | m + 1 => h0b W m

/-- The reference basis of `H¹(𝒪(n·O))`: `[x²/y]` for `n = 0`, empty for `n ≥ 1`. -/
def h1ref : (n : ℕ) → Basis (Fin (finrank k (H1N W n))) k (H1N W n)
  | 0 => h1bZero W
  | m + 1 => h1EmptyBasis W m

/-- `h⁰(𝒪(n·O)) − 1`. -/
def rr (n : ℕ) : ℕ := rk n - 1

lemma finrank_H0N_eq (n : ℕ) : finrank k (H0N W n) = rr n + 1 := by
  rw [finrank_H0N, rr, rk]; split_ifs <;> omega

/-- The index of the constant section. -/
def idx0 (n : ℕ) : Fin (finrank k (H0N W n)) := Fin.cast (finrank_H0N_eq W n).symm 0

lemma h0Sec_zero_fst (N : ℕ) (j : Fin (rk N)) (hj : (j : ℕ) = 0) :
    ((h0Sec W N j : H0N W N) : ZRing W × Mtw W N).1 = 1 := by
  show zBasis W (zIdx (secIdx j)) = 1
  have h00 : secIdx (j : ℕ) = ((0 : ℤ), (0 : Fin 3)) := by
    rw [hj, secIdx, secWt, if_pos rfl]
    have h := wtIdx_wt ((0 : ℤ), (0 : Fin 3)); simpa [wt] using h
  rw [h00, zIdx, zBasis_apply]
  simp

lemma h0b_zero_fst (m : ℕ) (i : Fin (finrank k (H0N W (m + 1)))) (hi : (i : ℕ) = 0) :
    ((h0b W m i : H0N W (m + 1)) : ZRing W × Mtw W (m + 1)).1 = 1 := by
  induction m with
  | zero =>
    rw [h0b, Basis.reindex_apply, h0Basis_apply]
    exact h0Sec_zero_fst W 1 _ (by simp)
  | succ m ih =>
    rw [h0b, Split.top_apply]
    have hlt : (0 : ℕ) < finrank k (H0N W (m + 1)) := by rw [finrank_H0N_eq]; omega
    have : Fin.cast ((splitN W m).finrank_eq (h0b W m)) i = Fin.castAdd 1 ⟨0, hlt⟩ :=
      Fin.ext (by simp [hi])
    rw [this, Fin.append_left]
    exact ih ⟨0, hlt⟩ rfl

lemma h0ref_idx0_fst (n : ℕ) : ((h0ref W n (idx0 W n) : H0N W n) : ZRing W × Mtw W n).1 = 1 := by
  cases n with
  | zero =>
    rw [h0ref, h0bZero, Basis.reindex_apply, h0Basis_apply]
    exact h0Sec_zero_fst W 0 _ (by simp [idx0])
  | succ m => exact h0b_zero_fst W m _ (by simp [idx0])

/-! ### `n ≥ 0`: `H⁰(𝒪(n·O)) → k_Q` is onto -/

lemma stepP_ev_idx0 (n : ℕ) : (stepP W x₀ hQ n).evH0 (h0ref W n (idx0 W n)) = 1 := by
  rw [PointStep.evH0_apply]
  show evQ W x₀ 0 hQ ((h0ref W n (idx0 W n) : H0N W n) : ZRing W × Mtw W n).1 = 1
  rw [h0ref_idx0_fst, map_one]

lemma stepP_ev_surjective (n : ℕ) : Function.Surjective (stepP W x₀ hQ n).evH0 := by
  intro c
  refine ⟨c • h0ref W n (idx0 W n), ?_⟩
  rw [map_smul, stepP_ev_idx0, smul_eq_mul, mul_one]

/-- **`H¹(𝒪(n·O − Q)) ≅ H¹(𝒪(n·O))`**, `n ≥ 0`. -/
def h1QPEquiv (n : ℕ) : H1QP W x₀ hQ n ≃ₗ[k] H1N W n :=
  LinearEquiv.ofBijective _ ((stepP W x₀ hQ n).h1Map_bijective_of_surjective
    (stepP_ev_surjective W x₀ hQ n))

lemma stepP_hab (n : ℕ) (y : H0QP W x₀ hQ n) :
    (stepP W x₀ hQ n).evH0 ((stepP W x₀ hQ n).h0Map y) = 0 := by
  rw [← LinearMap.mem_ker, ← PointStep.range_h0Map]; exact ⟨y, rfl⟩

lemma stepP_hker (n : ℕ) (x : H0N W n) (hx : (stepP W x₀ hQ n).evH0 x = 0) :
    ∃ y, (stepP W x₀ hQ n).h0Map y = x := by
  have : x ∈ LinearMap.ker (stepP W x₀ hQ n).evH0 := hx
  rw [← PointStep.range_h0Map] at this
  exact this

/-- The reference basis, indexed by `Fin (r + 1)`. -/
def h0refR (n : ℕ) : Basis (Fin (rr n + 1)) k (H0N W n) :=
  (h0ref W n).reindex (finCongr (finrank_H0N_eq W n))

lemma h0refR_apply (n : ℕ) (j : Fin (rr n + 1)) :
    h0refR W n j = h0ref W n (Fin.cast (finrank_H0N_eq W n).symm j) := by
  rw [h0refR, Basis.reindex_apply]; rfl

lemma h0refR_zero (n : ℕ) : (stepP W x₀ hQ n).evH0 (h0refR W n 0) = Basis.singleton Unit k () := by
  rw [h0refR_apply, Basis.singleton_apply]
  exact stepP_ev_idx0 W x₀ hQ n

/-- **The basis `s_j − s_j(Q)·1` of `H⁰(𝒪(n·O − Q))`.** -/
def h0QPker (n : ℕ) : Basis (Fin (rr n)) k (H0QP W x₀ hQ n) :=
  kerBasis (stepP W x₀ hQ n).h0Map_injective (stepP_hab W x₀ hQ n) (stepP_hker W x₀ hQ n)
    (Basis.singleton Unit k) (h0refR W n) (h0refR_zero W x₀ hQ n)

lemma finrank_H0QP (n : ℕ) : finrank k (H0QP W x₀ hQ n) = rr n := by
  rw [finrank_eq_card_basis (h0QPker W x₀ hQ n), Fintype.card_fin]

/-- The basis of `H⁰(𝒪(n·O − Q))`, indexed by `Fin (finrank)`. -/
def h0QPBasis (n : ℕ) : Basis (Fin (finrank k (H0QP W x₀ hQ n))) k (H0QP W x₀ hQ n) :=
  (h0QPker W x₀ hQ n).reindex (finCongr (finrank_H0QP W x₀ hQ n).symm)

/-- The basis of `H¹(𝒪(n·O − Q))`, transported from `H¹(𝒪(n·O))`. -/
def h1QPBasis (n : ℕ) : Basis (Fin (finrank k (H1QP W x₀ hQ n))) k (H1QP W x₀ hQ n) :=
  mapB (h1QPEquiv W x₀ hQ n).symm (h1ref W n)

/-- The generator of `λ(𝒪(n·O − Q))`. -/
def lamQPGen (n : ℕ) : lamQP W x₀ hQ n := gen (h1QPBasis W x₀ hQ n) (h0QPBasis W x₀ hQ n)

/-- **The determinant isomorphism of `0 → 𝒪(n·O − Q) → 𝒪(n·O) → k_Q → 0`**, `n ≥ 0`:
`λ(𝒪(n·O)) ≃ λ(𝒪(n·O − Q)) ⊗ k`. -/
def rQP (n : ℕ) : lam W n ≃ₗ[k] lamQP W x₀ hQ n ⊗[k] k :=
  (detStepS (stepP W x₀ hQ n).h0Map_injective (stepP_hab W x₀ hQ n) (stepP_hker W x₀ hQ n)
    (Basis.singleton Unit k) (h1ref W n) (h0QPBasis W x₀ hQ n) (h0refR W n 0)
    (h0refR_zero W x₀ hQ n)).trans
    (TensorProduct.congr (detCongr (h1QPEquiv W x₀ hQ n).symm (LinearEquiv.refl k _) (h1ref W n)
      (h0QPBasis W x₀ hQ n)) (LinearEquiv.refl k k))

lemma mapB_refl {M : Type*} [AddCommGroup M] [Module k M] (b : Basis (Fin (finrank k M)) k M) :
    mapB (LinearEquiv.refl k M) b = b := by
  ext i; rw [mapB_apply]; rfl

/-- **`rQP` on reference generators**: `det ↦ (−1)^r det' ⊗ 1`, `r = h⁰(𝒪(n·O)) − 1`. -/
theorem rQP_gen (n : ℕ) :
    rQP W x₀ hQ n (gen (h1ref W n) (h0ref W n)) =
      ((-1 : k) ^ rr n) • (lamQPGen W x₀ hQ n ⊗ₜ (1 : k)) := by
  set S := stepP W x₀ hQ n
  set s0 := splitOfLift S.h0Map_injective (stepP_hab W x₀ hQ n) (stepP_hker W x₀ hQ n)
    (Basis.singleton Unit k) (h0refR W n 0) (h0refR_zero W x₀ hQ n)
  set T := s0.top (h0QPBasis W x₀ hQ n)
  have hM := finrank_H0N_eq W n
  have hFin := s0.finrank_eq (h0QPBasis W x₀ hQ n)
  have hdet : (h0ref W n).det T = (-1) ^ rr n := by
    refine det_rotate_unipotent (h0ref W n) hM T
      (fun j => kerCoeff (b := S.evH0) (Basis.singleton Unit k) (h0refR W n) j) (fun j => ?_) ?_
    · have hlt : (j : ℕ) < finrank k (H0QP W x₀ hQ n) := by rw [finrank_H0QP]; exact j.isLt
      have : Fin.cast hFin (Fin.cast hM.symm j.castSucc) =
          Fin.castAdd 1 ⟨j, hlt⟩ := Fin.ext (by simp)
      rw [Split.top_apply, this, Fin.append_left, Function.comp_apply, h0QPBasis,
        Basis.reindex_apply]
      have hj : (finCongr (finrank_H0QP W x₀ hQ n).symm).symm ⟨j, hlt⟩ = j := Fin.ext rfl
      rw [hj, h0QPker, a_kerBasis, h0refR_apply, h0refR_apply]
    · have : Fin.cast hFin (Fin.cast hM.symm (Fin.last (rr n))) =
          Fin.natAdd (finrank k (H0QP W x₀ hQ n)) 0 := Fin.ext (by simp [finrank_H0QP])
      rw [Split.top_apply, this, Fin.append_right]
      show h0refR W n 0 = _
      rw [h0refR_apply]
  have hsq : ((-1 : k) ^ rr n) * (-1) ^ rr n = 1 := by rw [← mul_pow]; norm_num
  have hg : gen (h1ref W n) (h0ref W n) = ((-1 : k) ^ rr n) • gen (h1ref W n) T := by
    rw [gen_change (h1ref W n) (h1ref W n) (h0ref W n) T, Basis.det_self, mul_one, hdet, smul_smul,
      hsq, one_smul]
  rw [hg, map_smul, rQP, LinearEquiv.trans_apply, detStepS_gen _ _ _ _ _ _ _ _ s0,
    TensorProduct.congr_tmul, detCongr_gen, LinearEquiv.refl_apply, mapB_refl]
  congr 2
  show S.evH0 (h0refR W n 0) = 1
  rw [h0refR_zero, Basis.singleton_apply]

/-! ### `n = −m < 0`: `H⁰ = 0` and `0 → k → H¹(L(−Q)) → H¹(L) → 0` -/

lemma stepN_ev_zero (m : ℕ) (hm : 1 ≤ m) : (stepN W x₀ hQ m).evH0 = 0 := by
  ext x
  rw [H0Neg_trivial W hm x, map_zero]; rfl

/-- `H⁰(𝒪(−m·O − Q)) ≅ H⁰(𝒪(−m·O)) = 0`. -/
def h0QNEquiv (m : ℕ) (hm : 1 ≤ m) : H0QN W x₀ hQ m ≃ₗ[k] H0Neg W m :=
  LinearEquiv.ofBijective _ ((stepN W x₀ hQ m).h0Map_bijective_of_zero (stepN_ev_zero W x₀ hQ m hm))

lemma h1NegBasis_apply' (m : ℕ) (hm : 1 ≤ m) (j : Fin (finrank k (H1Neg W m))) :
    h1NegBasis W hm j = Submodule.Quotient.mk
      (ovBasis W (wtIdx (negWt ((finCongr (finrank_H1Neg W hm)) j)))) := by
  apply h1Neg_ext W hm
  funext i
  rw [show h1CoordQ W m hm (h1NegBasis W hm j) i =
      (h1NegBasis W hm).repr (h1NegBasis W hm j) ((finCongr (finrank_H1Neg W hm)).symm i) by
    rw [h1NegBasis_repr, Equiv.apply_symm_apply], Basis.repr_self, h1CoordQ_mk, h1Coord_basis,
    Finsupp.single_apply]
  by_cases hij : (finCongr (finrank_H1Neg W hm)) j = i
  · subst hij; simp
  · rw [if_neg (fun h => hij (by rw [h]; simp)), if_neg (fun h => hij (negIdx_inj h))]

lemma stepN_hcδ (m : ℕ) (y : k) : (stepN W x₀ hQ m).h1Map ((stepN W x₀ hQ m).conn y) = 0 := by
  rw [← LinearMap.mem_ker, ← PointStep.range_conn]; exact ⟨y, rfl⟩

lemma stepN_hkerc (m : ℕ) (x : H1QN W x₀ hQ m) (hx : (stepN W x₀ hQ m).h1Map x = 0) :
    ∃ y, (stepN W x₀ hQ m).conn y = x := by
  have : x ∈ LinearMap.ker (stepN W x₀ hQ m).h1Map := hx
  rw [← PointStep.range_conn] at this
  exact this

/-- The lifts `[e_{w_j}] ∈ H¹(𝒪(−m·O − Q))` of the reference basis of `H¹(𝒪(−m·O))`. -/
def liftN (m : ℕ) (hm : 1 ≤ m) (j : Fin (finrank k (H1Neg W m))) : H1QN W x₀ hQ m :=
  Submodule.Quotient.mk (ovBasis W (wtIdx (negWt ((finCongr (finrank_H1Neg W hm)) j))))

lemma h1Map_liftN (m : ℕ) (hm : 1 ≤ m) (j) :
    (stepN W x₀ hQ m).h1Map (liftN W x₀ hQ m hm j) = h1NegBasis W hm j := by
  rw [liftN, PointStep.h1Map_mk, h1NegBasis_apply']; rfl

/-- **The splitting of `k → H¹(𝒪(−m·O − Q))`** by the classes `[e_{w_j}]`. -/
def splitQN (m : ℕ) (hm : 1 ≤ m) : Split (stepN W x₀ hQ m).conn (finrank k (H1Neg W m)) :=
  splitOfLifts ((stepN W x₀ hQ m).conn_injective_of_zero (stepN_ev_zero W x₀ hQ m hm))
    (stepN_hkerc W x₀ hQ m) (stepN_hcδ W x₀ hQ m) (h1NegBasis W hm) (liftN W x₀ hQ m hm)
    (h1Map_liftN W x₀ hQ m hm)

/-- The basis `(δ 1, [e_{w_0}], …)` of `H¹(𝒪(−m·O − Q))`. -/
def h1QNBasis (m : ℕ) (hm : 1 ≤ m) : Basis (Fin (finrank k (H1QN W x₀ hQ m))) k (H1QN W x₀ hQ m) :=
  (splitQN W x₀ hQ m hm).top (topL (Basis.singleton Unit k))

/-- The (empty) basis of `H⁰(𝒪(−m·O − Q))`. -/
def h0QNBasis (m : ℕ) (hm : 1 ≤ m) : Basis (Fin (finrank k (H0QN W x₀ hQ m))) k (H0QN W x₀ hQ m) :=
  mapB (h0QNEquiv W x₀ hQ m hm).symm (h0NegBasis W hm)

/-- The generator of `λ(𝒪(−m·O − Q))`. -/
def lamQNGen (m : ℕ) (hm : 1 ≤ m) : lamQN W x₀ hQ m := gen (h1QNBasis W x₀ hQ m hm) (h0QNBasis W x₀ hQ m hm)

/-- **The determinant isomorphism of `0 → 𝒪(−m·O − Q) → 𝒪(−m·O) → k_Q → 0`**:
`λ(𝒪(−m·O)) ≃ λ(𝒪(−m·O − Q)) ⊗ k`. -/
def rQN (m : ℕ) (hm : 1 ≤ m) : lamNeg W m ≃ₗ[k] lamQN W x₀ hQ m ⊗[k] k :=
  (detStepZ (stepN W x₀ hQ m).h1Map_surjective (stepN_hcδ W x₀ hQ m) (stepN_hkerc W x₀ hQ m)
    (Basis.singleton Unit k) (splitQN W x₀ hQ m hm) (h0NegBasis W hm)).trans
    (TensorProduct.congr (detCongr (LinearEquiv.refl k _) (h0QNEquiv W x₀ hQ m hm).symm
      (h1QNBasis W x₀ hQ m hm) (h0NegBasis W hm)) (LinearEquiv.refl k k))

/-- **`rQN` on reference generators**: `det ↦ det' ⊗ 1`. -/
theorem rQN_gen (m : ℕ) (hm : 1 ≤ m) :
    rQN W x₀ hQ m hm (lamNegGen W hm) = lamQNGen W x₀ hQ m hm ⊗ₜ (1 : k) := by
  rw [lamNegGen, rQN, LinearEquiv.trans_apply,
    detStepZ_gen _ _ _ _ _ _ (splitQN W x₀ hQ m hm) (topL (Basis.singleton Unit k)) _
      (fun j => (h1Map_liftN W x₀ hQ m hm j).symm),
    TensorProduct.congr_tmul, detCongr_gen, LinearEquiv.refl_apply, mapB_refl, topL_apply,
    Basis.singleton_apply]
  rfl

end ArithCoh.UniversalWeierstrass
