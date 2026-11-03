import RequestProject.Deligne.TwoTermBaseChange
import RequestProject.Deligne.RelDivisor
import RequestProject.Deligne.DetFunctor
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Short exact sequences of two-term complexes; `⟨𝒪(D), M⟩` from determinants (D4a)

This is the algebraic core of Deligne (7.1.4)/(7.2.1) for `𝒪(D)`, over any commutative ring `R`.

* **Lines.**
  - `exists_sum_dual_eq_one`: an invertible module `L` has `xᵢ ∈ L` and `ξᵢ ∈ L^∨` with
    `Σ ξᵢ(xᵢ) = 1`.
  - `line_expand`: for `L` of rank one, every `φ : L → N` is `Σ ξᵢ(·) φ(xᵢ)`.
  - `homTensorLine`: `Hom(L₁, L₀) ⊗ Hom(L₁', L₀') ≃ Hom(L₁ ⊗ L₁', L₀ ⊗ L₀')` for lines.
  - `evalLine`: `L ⊗ Hom(L, L') ≃ L'`.
* **`detSES`** (`det` is multiplicative on termwise exact sequences of two-term complexes):
  `det K' ⊗ det K'' ≃ det K`, `φ' ⊗ φ'' ↦ μ⁰ ∘ (φ' ⊗ φ'') ∘ (μ¹)⁻¹`. Here `μⁱ` is D1a's
  `detMulEquiv` in degree `i`, and `det K = Hom(det K¹, det K⁰)`.
* `detSES_baseChange`: compatibility with base change (through D1c's `bcDet`).
* **`detConc0`**: `det (Q → 0) ≃ det Q`.
* **`detDivisor`** (Deligne (7.1.4) and (7.2.1) for `𝒪(D)`, at the level of perfect complexes). Let
  `0 → K' → K → (Q → 0) → 0` be termwise exact, with `Q = 𝒪_D ⊗_B M`, the restriction of `M` to
  an effective relative divisor `D` (D3's `EffDiv`). Then
  `det K ≃ det K' ⊗ (det_R 𝒪_D ⊗ ⟨𝒪(D), M⟩)`.
  For `K, K'` models of `Rf_* M`, `Rf_* M(−D)`, this is `det Rf_*(M) ⊗ det Rf_*(M(−D))^{-1} ≅
  det(𝒪_D) ⊗ ⟨𝒪(D), M⟩`. Taking the ratio of the cases `M` and `𝒪` gives (7.2.1) for `𝒪(D)`.

**Reuse.** D1a's `detMulEquiv`, D1b's `smul_comm_of_rank_one` and `invertible_of_hasRank_one`,
D3's `invertible_hom` and `pairing`. From Mathlib: `homTensorHomMap`,
`Module.Invertible.bijective_of_surjective` and `exteriorPower.zeroEquiv`.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

/-! ### Lines -/

section Lines

variable {L : Type*} [AddCommGroup L] [Module R L]

lemma exists_sum_dual_eq_one [Module.Invertible R L] :
    ∃ s : Finset (Module.Dual R L × L), ∑ p ∈ s, p.1 p.2 = 1 := by
  obtain ⟨t, ht⟩ := (Module.Invertible.bijective (R := R) (M := L)).2 1
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset t
  refine ⟨s, ?_⟩
  rw [← ht, map_sum]
  rfl

variable [Module.Finite R L] [Module.Projective R L]

/-- In rank one, `y = Σ ξᵢ(y) xᵢ` whenever `Σ ξᵢ(xᵢ) = 1`. -/
lemma line_expand_self (hL : HasRank (R := R) L 1) {s : Finset (Module.Dual R L × L)}
    (hs : ∑ p ∈ s, p.1 p.2 = 1) (y : L) : y = ∑ p ∈ s, p.1 y • p.2 := by
  conv_lhs => rw [← one_smul R y, ← hs, Finset.sum_smul]
  exact Finset.sum_congr rfl fun p _ => smul_comm_of_rank_one hL p.1 p.2 y

lemma line_expand (hL : HasRank (R := R) L 1) {s : Finset (Module.Dual R L × L)}
    (hs : ∑ p ∈ s, p.1 p.2 = 1) {N : Type*} [AddCommGroup N] [Module R N] (φ : L →ₗ[R] N) (y : L) :
    φ y = ∑ p ∈ s, p.1 y • φ p.2 := by
  conv_lhs => rw [line_expand_self hL hs y]
  simp

variable {L0 L1 L0' L1' : Type*} [AddCommGroup L0] [Module R L0] [AddCommGroup L1] [Module R L1]
  [AddCommGroup L0'] [Module R L0'] [AddCommGroup L1'] [Module R L1']
  [Module.Finite R L1] [Module.Projective R L1] [Module.Finite R L1'] [Module.Projective R L1']

theorem homTensorHomMap_surjective (h1 : HasRank (R := R) L1 1) (h1' : HasRank (R := R) L1' 1) :
    Function.Surjective (homTensorHomMap (RingHom.id R) L1 L1' L0 L0') := by
  classical
  haveI := invertible_of_hasRank_one h1
  haveI := invertible_of_hasRank_one h1'
  obtain ⟨s, hs⟩ := exists_sum_dual_eq_one (R := R) (L := L1)
  obtain ⟨s', hs'⟩ := exists_sum_dual_eq_one (R := R) (L := L1')
  intro ψ
  choose T hT using fun (p : (Module.Dual R L1 × L1) × (Module.Dual R L1' × L1')) =>
    TensorProduct.exists_finset (ψ (p.1.2 ⊗ₜ p.2.2))
  refine ⟨∑ p ∈ s ×ˢ s', ∑ q ∈ T p, (p.1.1.smulRight q.1) ⊗ₜ (p.2.1.smulRight q.2), ?_⟩
  refine TensorProduct.ext' fun y y' => ?_
  rw [map_sum]
  simp only [map_sum, LinearMap.coeFn_sum, Finset.sum_apply, homTensorHomMap_apply,
    TensorProduct.map_tmul, LinearMap.smulRight_apply, TensorProduct.smul_tmul_smul]
  -- `ψ (y ⊗ y') = Σ ξᵢ(y) ξ'ⱼ(y') ψ(xᵢ ⊗ x'ⱼ)`
  have e1 := line_expand h1 hs (ψ ∘ₗ ((TensorProduct.mk R L1 L1').flip y')) y
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply] at e1
  rw [e1, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e2 := line_expand h1' hs' (ψ ∘ₗ (TensorProduct.mk R L1 L1' p.2)) y'
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at e2
  rw [e2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [hT (p, p'), Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_smul]

/-- **`Hom(L₁, L₀) ⊗ Hom(L₁', L₀') ≃ Hom(L₁ ⊗ L₁', L₀ ⊗ L₀')`** for lines. -/
def homTensorLine [Module.Finite R L0] [Module.Projective R L0] [Module.Finite R L0']
    [Module.Projective R L0'] (h0 : HasRank (R := R) L0 1) (h1 : HasRank (R := R) L1 1)
    (h0' : HasRank (R := R) L0' 1) (h1' : HasRank (R := R) L1' 1) :
    (L1 →ₗ[R] L0) ⊗[R] (L1' →ₗ[R] L0') ≃ₗ[R] (L1 ⊗[R] L1' →ₗ[R] L0 ⊗[R] L0') :=
  haveI := invertible_of_hasRank_one h0
  haveI := invertible_of_hasRank_one h1
  haveI := invertible_of_hasRank_one h0'
  haveI := invertible_of_hasRank_one h1'
  haveI : Module.Invertible R (L1 ⊗[R] L1' →ₗ[R] L0 ⊗[R] L0') := invertible_hom _ _
  haveI : Module.Invertible R (L1 →ₗ[R] L0) := invertible_hom _ _
  haveI : Module.Invertible R (L1' →ₗ[R] L0') := invertible_hom _ _
  LinearEquiv.ofBijective (homTensorHomMap (RingHom.id R) L1 L1' L0 L0')
    (Module.Invertible.bijective_of_surjective (homTensorHomMap_surjective h1 h1'))

@[simp] lemma homTensorLine_tmul [Module.Finite R L0] [Module.Projective R L0]
    [Module.Finite R L0'] [Module.Projective R L0'] (h0 : HasRank (R := R) L0 1)
    (h1 : HasRank (R := R) L1 1) (h0' : HasRank (R := R) L0' 1) (h1' : HasRank (R := R) L1' 1)
    (φ : L1 →ₗ[R] L0) (φ' : L1' →ₗ[R] L0') :
    homTensorLine h0 h1 h0' h1' (φ ⊗ₜ φ') = TensorProduct.map φ φ' := by
  rw [homTensorLine, LinearEquiv.ofBijective_apply, homTensorHomMap_apply]

/-- **Evaluation** `L ⊗ Hom(L, L') ≃ L'`, `x ⊗ φ ↦ φ x`. -/
def evalLine (h1 : HasRank (R := R) L1 1) [Module.Invertible R L0] :
    L1 ⊗[R] (L1 →ₗ[R] L0) ≃ₗ[R] L0 :=
  haveI := invertible_of_hasRank_one h1
  haveI : Module.Invertible R (L1 →ₗ[R] L0) := invertible_hom _ _
  LinearEquiv.ofBijective (TensorProduct.lift (LinearMap.applyₗ (R := R) (M := L1) (M₂ := L0)))
    (Module.Invertible.bijective_of_surjective (by
      classical
      haveI := invertible_of_hasRank_one h1
      obtain ⟨s, hs⟩ := exists_sum_dual_eq_one (R := R) (L := L1)
      intro z
      refine ⟨∑ p ∈ s, p.2 ⊗ₜ (p.1.smulRight z), ?_⟩
      simp only [map_sum, TensorProduct.lift.tmul, LinearMap.applyₗ_apply_apply,
        LinearMap.smulRight_apply]
      rw [← Finset.sum_smul, hs, one_smul]))

@[simp] lemma evalLine_tmul (h1 : HasRank (R := R) L1 1) [Module.Invertible R L0] (x : L1)
    (φ : L1 →ₗ[R] L0) : evalLine h1 (x ⊗ₜ φ) = φ x := rfl

end Lines

/-! ### Short exact sequences of two-term complexes -/

section SES

variable {P0' P1' P0 P1 P0'' P1'' : Type*} [AddCommGroup P0'] [Module R P0'] [AddCommGroup P1']
  [Module R P1'] [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P0''] [Module R P0''] [AddCommGroup P1''] [Module R P1'']
  [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1'] [Module.Projective R P1']
  [Module.Finite R P0''] [Module.Projective R P0''] [Module.Finite R P1'']
  [Module.Projective R P1'']
  {i0 : P0' →ₗ[R] P0} {π0 : P0 →ₗ[R] P0''} {i1 : P1' →ₗ[R] P1} {π1 : P1 →ₗ[R] P1''}
  {a0 c0 a1 c1 : ℕ}

/-- **`det` of a termwise short exact sequence of two-term complexes**:
`det K' ⊗ det K'' ≃ det K`. -/
def detSES (h0 : ShortExact i0 π0) (h1 : ShortExact i1 π1)
    (hA0 : HasRank (R := R) P0' a0) (hC0 : HasRank (R := R) P0'' c0)
    (hA1 : HasRank (R := R) P1' a1) (hC1 : HasRank (R := R) P1'' c1) :
    detCx (R := R) P0' P1' a0 a1 ⊗[R] detCx (R := R) P0'' P1'' c0 c1 ≃ₗ[R]
      detCx (R := R) P0 P1 (a0 + c0) (a1 + c1) :=
  haveI := h0.finite; haveI := h0.projective; haveI := h1.finite; haveI := h1.projective
  (homTensorLine (hasRank_det _ hA0) (hasRank_det _ hA1) (hasRank_det _ hC0)
    (hasRank_det _ hC1)).trans
    (LinearEquiv.arrowCongr (detMulEquiv h1 hA1 hC1) (detMulEquiv h0 hA0 hC0))

theorem detSES_tmul (h0 : ShortExact i0 π0) (h1 : ShortExact i1 π1)
    (hA0 : HasRank (R := R) P0' a0) (hC0 : HasRank (R := R) P0'' c0)
    (hA1 : HasRank (R := R) P1' a1) (hC1 : HasRank (R := R) P1'' c1)
    (φ' : detCx (R := R) P0' P1' a0 a1) (φ'' : detCx (R := R) P0'' P1'' c0 c1)
    (α : ⋀[R]^a1 P1') (γ : ⋀[R]^c1 P1'') :
    detSES h0 h1 hA0 hC0 hA1 hC1 (φ' ⊗ₜ φ'') (detMulEquiv h1 hA1 hC1 (α ⊗ₜ γ)) =
      detMulEquiv h0 hA0 hC0 (φ' α ⊗ₜ φ'' γ) := by
  haveI := h0.finite; haveI := h0.projective; haveI := h1.finite; haveI := h1.projective
  rw [detSES, LinearEquiv.trans_apply, homTensorLine_tmul, LinearEquiv.arrowCongr_apply,
    LinearEquiv.symm_apply_apply, TensorProduct.map_tmul]

variable (S : Type*) [CommRing S] [Algebra R S] [Module.Finite R P0] [Module.Projective R P0]
  [Module.Finite R P1] [Module.Projective R P1]

set_option maxHeartbeats 2000000 in
/-- **`detSES` commutes with base change.** -/
theorem detSES_baseChange (h0 : ShortExact i0 π0) (h1 : ShortExact i1 π1)
    (hA0 : HasRank (R := R) P0' a0) (hC0 : HasRank (R := R) P0'' c0)
    (hA1 : HasRank (R := R) P1' a1) (hC1 : HasRank (R := R) P1'' c1)
    (φ' : detCx (R := R) P0' P1' a0 a1) (φ'' : detCx (R := R) P0'' P1'' c0 c1) :
    bcDet S (detSES h0 h1 hA0 hC0 hA1 hC1 (φ' ⊗ₜ φ'')) =
      detSES (h0.baseChange S) (h1.baseChange S) (hA0.baseChange S) (hC0.baseChange S)
        (hA1.baseChange S) (hC1.baseChange S) (bcDet S φ' ⊗ₜ bcDet S φ'') := by
  refine LinearMap.ext fun x => ?_
  refine extBCR_induction S (p := fun x => bcDet S (detSES h0 h1 hA0 hC0 hA1 hC1 (φ' ⊗ₜ φ'')) x =
    detSES (h0.baseChange S) (h1.baseChange S) (hA0.baseChange S) (hC0.baseChange S)
      (hA1.baseChange S) (hC1.baseChange S) (bcDet S φ' ⊗ₜ bcDet S φ'') x) (fun z => ?_)
    (fun x y hx hy => ?_) (fun s x hx => ?_) x
  · beta_reduce
    obtain ⟨t, rfl⟩ := (detMulEquiv h1 hA1 hC1).surjective z
    induction t using TensorProduct.induction_on with
    | zero => simp only [LinearEquiv.map_zero, LinearMap.map_zero]
    | tmul α γ =>
      rw [bcDet_extBCR, detSES_tmul, detMulEquiv_baseChange, detMulEquiv_baseChange, detSES_tmul,
        bcDet_extBCR, bcDet_extBCR]
    | add t t' ht ht' =>
      rw [LinearEquiv.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, ht, ht']
  · beta_reduce at hx hy ⊢
    rw [LinearMap.map_add, LinearMap.map_add, hx, hy]
  · beta_reduce at hx ⊢
    rw [LinearMap.map_smul, LinearMap.map_smul, hx]

end SES

/-! ### Complexes concentrated in degree `0` -/

section Conc

variable {Q : Type*} [AddCommGroup Q] [Module R Q] {c : ℕ}

/-- **`det (Q → 0) ≃ det Q`**, by evaluation at `1 ∈ ⋀⁰ 0 = R`. -/
def detConc0 : detCx (R := R) Q PUnit c 0 ≃ₗ[R] ⋀[R]^c Q :=
  (LinearEquiv.arrowCongr (exteriorPower.zeroEquiv R PUnit) (LinearEquiv.refl R _)).trans
    (LinearMap.ringLmapEquivSelf R R _)

end Conc

/-! ### `⟨𝒪(D), M⟩` from determinants -/

section Divisor

variable {B : Type*} [CommRing B] [Algebra R B] (D : EffDiv R B) {M : Type*} [AddCommGroup M]
  [Module B M]

/-- `det_R(M|_D) ≃ det_R(𝒪_D) ⊗ ⟨𝒪(D), M⟩` (Deligne (7.1.4) in rank one), when `M|_D` is
finite projective of rank `deg D` over `R`. -/
def detRestrict [Module.Finite R ((B ⧸ Ideal.span {D.f}) ⊗[B] M)]
    [Module.Projective R ((B ⧸ Ideal.span {D.f}) ⊗[B] M)]
    (hM : HasRank (R := R) ((B ⧸ Ideal.span {D.f}) ⊗[B] M) D.deg) :
    ⋀[R]^D.deg ((B ⧸ Ideal.span {D.f}) ⊗[B] M) ≃ₗ[R]
      ⋀[R]^D.deg (B ⧸ Ideal.span {D.f}) ⊗[R] D.pairing M :=
  haveI := invertible_of_hasRank_one (hasRank_det _ hM)
  (evalLine (hasRank_det _ D.rank)).symm

variable {P0' P1' P0 P1 : Type*} [AddCommGroup P0'] [Module R P0'] [AddCommGroup P1']
  [Module R P1'] [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1'] [Module.Projective R P1']
  [Module.Finite R ((B ⧸ Ideal.span {D.f}) ⊗[B] M)]
  [Module.Projective R ((B ⧸ Ideal.span {D.f}) ⊗[B] M)]
  {i0 : P0' →ₗ[R] P0} {π0 : P0 →ₗ[R] (B ⧸ Ideal.span {D.f}) ⊗[B] M} {i1 : P1' →ₗ[R] P1}
  {π1 : P1 →ₗ[R] PUnit} {a0 a1 : ℕ}

/-- **Deligne (7.2.1) for `𝒪(D)`, on perfect complexes.** For a termwise exact sequence
`0 → K' → K → (M|_D → 0) → 0`, `det K ≃ det K' ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), M⟩)`. -/
def detDivisor (h0 : ShortExact i0 π0) (h1 : ShortExact i1 π1) (hA0 : HasRank (R := R) P0' a0)
    (hA1 : HasRank (R := R) P1' a1)
    (hM : HasRank (R := R) ((B ⧸ Ideal.span {D.f}) ⊗[B] M) D.deg) :
    detCx (R := R) P0 P1 (a0 + D.deg) (a1 + 0) ≃ₗ[R]
      detCx (R := R) P0' P1' a0 a1 ⊗[R]
        (⋀[R]^D.deg (B ⧸ Ideal.span {D.f}) ⊗[R] D.pairing M) :=
  (detSES h0 h1 hA0 hM hA1 (fun p => by rw [rankAtStalk_eq_zero_of_subsingleton]; rfl)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl R _) (detConc0.trans (detRestrict D hM)))

end Divisor

end ArithCoh.Deligne
