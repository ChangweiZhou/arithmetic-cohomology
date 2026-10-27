import RequestProject.Mumford.UniversalWeierstrass.Var2Uniform

/-!
# VAR2 and DRR for `𝒪(n·O)`, `𝒪(n·O − Q)` (all `n ∈ ℤ`), from the uniform VAR2

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §35 and the committed receipt.

**The pairing with first slot `n·O − Q`** (norm convention, `Q = (x₀, 0)` disjoint from `O`):
`⟨𝒪(n·O − Q), M⟩ = ⟨𝒪(n·O), M⟩ ⊗ N_Q(M|_Q)^∨`. Near `O` the bundle `𝒪(n·O − Q)` is `𝒪(n·O)`,
since `Q ∉ D₊Y`. On `D₊Z`, `M = m_Q ⊗ ω_Z⁻¹` for every `n`, so `N_Q(M|_Q) = pairQ` (`DRRPoint.lean`).
* `pairQP n = pairingN n ⊗ pairQ^∨` for `n ≥ 0`.
* `pairQN m = pairNeg m ⊗ pairQ^∨` for `n = −(m+1)`.

**The pairing step along `Q`** (`qQP`, `qQN`): `⟨L, M_L⟩ ≃ ⟨L(−Q), M_{L(−Q)}⟩ ⊗ (L|_Q)^{⊗2}`.
* `L|_Q = k` via the frame `1`.
* `pairQ^∨ ≅ k` via the adjunction functional `φQ` (`kToDual`).

**VAR2 along `Q`** (`vQP`, `vQN`): `var2Down` with `r = rQP`, `rQN` (`TwistQ.lean`).

**DRR**, by `drrAssemble` from the uniform VAR2 and Mumford:
* `drrP n` for `𝒪(n·O)`, `n ≥ 0`;
* `drrM m` for `𝒪(−(m+1)·O)`;
* `drrQP n` for `𝒪(n·O − Q)`, `n ≥ 0`;
* `drrQN m` for `𝒪(−(m+1)·O − Q)`.

Each comes with its section theorem: `Δ • det^{⊗12} ↦ (c₂-section ⊗ ⟨η, η⟩) ⊗ p^{⊗6}`, where `p`
is the canonical generator of the pairing.
-/

open Module TensorProduct PiTensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

section Q

variable (x₀ : k)
  (hQ : (0 : k) ^ 2 + W.a₁ * x₀ * 0 + W.a₃ * 0 = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)
  (hu : IsUnit (W.a₁ * x₀ + W.a₃))

/-- The basis `φQ` of `⟨𝒪(Q), M⟩^∨`. -/
def φQBasis : Basis Unit k (Module.Dual k (pairQ W x₀ hQ)) :=
  (Basis.singleton Unit k).map (kToDual W x₀ hQ hu)

lemma φQBasis_apply (u : Unit) : φQBasis W x₀ hQ hu u = φQ W x₀ hQ hu := by
  rw [φQBasis, Basis.map_apply, Basis.singleton_apply, kToDual_one]

/-- **The pairing step along `Q`** for any first-slot line `P` (the part of the pairing at the
other points of the divisor): `P ≃ (P ⊗ ⟨𝒪(Q), M⟩^∨) ⊗ (k ⊗ k)`, `p ↦ (p ⊗ φQ) ⊗ (1 ⊗ 1)`. -/
def qQ (P : Type*) [AddCommMonoid P] [Module k P] :
    P ≃ₗ[k] (P ⊗[k] Module.Dual k (pairQ W x₀ hQ)) ⊗[k] (k ⊗[k] k) :=
  (TensorProduct.rid k P).symm.trans
    (TensorProduct.congr
      ((TensorProduct.rid k P).symm.trans (TensorProduct.congr (LinearEquiv.refl k P)
        (kToDual W x₀ hQ hu)))
      (TensorProduct.lid k k).symm)

lemma qQ_apply (P : Type*) [AddCommMonoid P] [Module k P] (p : P) :
    qQ W x₀ hQ hu P p = (p ⊗ₜ φQ W x₀ hQ hu) ⊗ₜ (Basis.singleton Unit k default ⊗ₜ
      Basis.singleton Unit k default) := by
  simp only [qQ, LinearEquiv.trans_apply, TensorProduct.rid_symm_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, kToDual_one, TensorProduct.lid_symm_apply, Basis.singleton_apply]

/-- `⟨𝒪(n·O − Q), M⟩ = ⟨𝒪(n·O), M⟩ ⊗ ⟨𝒪(Q), M⟩^∨`, `n ≥ 0`. -/
abbrev pairQP (n : ℕ) := pairingN W n ⊗[k] Module.Dual k (pairQ W x₀ hQ)

/-- `⟨𝒪(−(m+1)·O − Q), M⟩ = ⟨𝒪(−(m+1)·O), M⟩ ⊗ ⟨𝒪(Q), M⟩^∨`. -/
abbrev pairQN (m : ℕ) := pairNeg W m ⊗[k] Module.Dual k (pairQ W x₀ hQ)

lemma lamGenN_eq (n : ℕ) : lamGenN W n = gen (h1ref W n) (h0ref W n) := by
  cases n <;> rfl

/-- **VAR2 for `𝒪(n·O − Q)`, `n ≥ 0`**, down the restriction sequence along `Q`. -/
def vQP (n : ℕ) : lamQP W x₀ hQ n ⊗[k] lamQP W x₀ hQ n ≃ₗ[k]
    (lam W 0 ⊗[k] lam W 0) ⊗[k] pairQP W x₀ hQ n :=
  var2Down (rQP W x₀ hQ n) (qQ W x₀ hQ hu (pairingN W n)) (vP W n) (Basis.singleton Unit k)

theorem vQP_gen (n : ℕ) : vQP W x₀ hQ hu n (lamQPGen W x₀ hQ n ⊗ₜ lamQPGen W x₀ hQ n) =
    μ0 W ⊗ₜ (pairingGen W n ⊗ₜ φQ W x₀ hQ hu) := by
  have hv : vP W n (gen (h1ref W n) (h0ref W n) ⊗ₜ gen (h1ref W n) (h0ref W n)) =
      μ0 W ⊗ₜ pairingGen W n := by rw [← lamGenN_eq]; exact vP_gen W n
  have hr : rQP W x₀ hQ n (gen (h1ref W n) (h0ref W n)) =
      ((-1 : k) ^ rr n) • (lamQPGen W x₀ hQ n ⊗ₜ Basis.singleton Unit k default) := by
    rw [rQP_gen, Basis.singleton_apply]
  exact var2Down_apply (rQP W x₀ hQ n) (qQ W x₀ hQ hu (pairingN W n)) (vP W n)
    (Basis.singleton Unit k) _ _ ((-1 : k) ^ rr n) (by rw [← mul_pow]; norm_num) _ _ (μ0 W) hr
    (qQ_apply W x₀ hQ hu _ _) hv

/-- **VAR2 for `𝒪(−(m+1)·O − Q)`.** -/
def vQN (m : ℕ) : lamQN W x₀ hQ (m + 1) ⊗[k] lamQN W x₀ hQ (m + 1) ≃ₗ[k]
    (lam W 0 ⊗[k] lam W 0) ⊗[k] pairQN W x₀ hQ m :=
  var2Down (rQN W x₀ hQ (m + 1) (by omega)) (qQ W x₀ hQ hu (pairNeg W m)) (vM W m) (Basis.singleton Unit k)

theorem vQN_gen (m : ℕ) :
    vQN W x₀ hQ hu m (lamQNGen W x₀ hQ (m + 1) (by omega) ⊗ₜ lamQNGen W x₀ hQ (m + 1) (by omega)) =
      μ0 W ⊗ₜ (pairNegBasis W m () ⊗ₜ φQ W x₀ hQ hu) := by
  have hr : rQN W x₀ hQ (m + 1) (by omega) (lamNegGen W (by omega : 1 ≤ m + 1)) =
      (1 : k) • (lamQNGen W x₀ hQ (m + 1) (by omega) ⊗ₜ Basis.singleton Unit k default) := by
    rw [rQN_gen, Basis.singleton_apply, one_smul]
  exact var2Down_apply (rQN W x₀ hQ (m + 1) (by omega)) (qQ W x₀ hQ hu (pairNeg W m)) (vM W m)
    (Basis.singleton Unit k) _ _ 1 (by ring) _ _ (μ0 W) hr (qQ_apply W x₀ hQ hu _ _) (vM_gen W m)

end Q

/-! ### DRR -/

section DRR

variable {W} (hΔ : W.Δ ∈ nonZeroDivisors k)

lemma mumC2_basis : mumC2 hΔ (W.Δ • PiTensorProduct.tprod k fun _ => lam0Basis W default) =
    c2Section W := by
  simp only [lam0Basis_apply]; exact mumC2_section hΔ

/-- The basis `det` of `λ(𝒪(n·O))`. -/
def lamBasisN (n : ℕ) : Basis (Fin 1) k (lam W n) := genBasis (h1ref W n) (h0ref W n)

variable (W) in
/-- **DRR for `𝒪(n·O)`, `n ≥ 0`, from the uniform VAR2.** -/
def drrP (hΔ : W.Δ ∈ nonZeroDivisors k) (n : ℕ) :
    ⨂[k]^12 (lam W n) ≃ₗ[k] (c2Line W ⊗[k] ωωLine W) ⊗[k] ⨂[k]^6 (pairingN W n) :=
  drrAssemble (lamBasisN n) (lam0Basis W) (pairingBasis W n) (ωωBasis W) (vP W n) (mumC2 hΔ)

lemma lamBasisN_apply (n : ℕ) (i : Fin 1) : lamBasisN (W := W) n i = lamGenN W n := by
  rw [lamBasisN, genBasis_apply, lamGenN_eq]

theorem drrP_section (n : ℕ) :
    drrP W hΔ n (W.Δ • PiTensorProduct.tprod k fun _ => lamGenN W n) =
      (c2Section W ⊗ₜ ωωGen W) ⊗ₜ PiTensorProduct.tprod k fun _ => pairingGen W n := by
  have hv : vP W n (lamBasisN n default ⊗ₜ lamBasisN n default) =
      (lam0Basis W default ⊗ₜ lam0Basis W default) ⊗ₜ pairingBasis W n default := by
    rw [lamBasisN_apply, lam0Basis_apply, pairingBasis_apply']; exact vP_gen W n
  have h := drrAssemble_apply (lamBasisN n) (lam0Basis W) (pairingBasis W n) (ωωBasis W) (vP W n)
    (mumC2 hΔ) W.Δ (c2Section W) hv (mumC2_basis hΔ)
  simp only [lamBasisN_apply, ωωBasis_apply, pairingBasis_apply'] at h
  exact h

variable (W) in
/-- **DRR for `𝒪(−(m+1)·O)`, from the uniform VAR2.** -/
def drrM (hΔ : W.Δ ∈ nonZeroDivisors k) (m : ℕ) :
    ⨂[k]^12 (lamNeg W (m + 1)) ≃ₗ[k] (c2Line W ⊗[k] ωωLine W) ⊗[k] ⨂[k]^6 (pairNeg W m) :=
  drrAssemble (lamNegBasis W (by omega : 1 ≤ m + 1)) (lam0Basis W) (pairNegBasis W m) (ωωBasis W)
    (vM W m) (mumC2 hΔ)

theorem drrM_section (m : ℕ) :
    drrM W hΔ m (W.Δ • PiTensorProduct.tprod k fun _ => lamNegGen W (by omega : 1 ≤ m + 1)) =
      (c2Section W ⊗ₜ ωωGen W) ⊗ₜ PiTensorProduct.tprod k fun _ => pairNegBasis W m () := by
  have h := drrAssemble_apply (lamNegBasis W (by omega : 1 ≤ m + 1)) (lam0Basis W)
    (pairNegBasis W m) (ωωBasis W) (vM W m) (mumC2 hΔ) W.Δ (c2Section W) (by
      rw [lamNegBasis_apply, lam0Basis_apply, vM_gen])
    (mumC2_basis hΔ)
  simp only [lamNegBasis_apply, ωωBasis_apply] at h
  exact h

variable (x₀ : k)
  (hQ : (0 : k) ^ 2 + W.a₁ * x₀ * 0 + W.a₃ * 0 = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)
  (hu : IsUnit (W.a₁ * x₀ + W.a₃))

variable (W) in
/-- **DRR for `𝒪(n·O − Q)`, `n ≥ 0`**:
`λ(L)^{⊗12} ≃ (𝒪(Δ) ⊗ ⟨ω, ω⟩) ⊗ ⟨L, L ⊗ ω⁻¹⟩^{⊗6}`. -/
def drrQP (hΔ : W.Δ ∈ nonZeroDivisors k) (n : ℕ) :
    ⨂[k]^12 (lamQP W x₀ hQ n) ≃ₗ[k] (c2Line W ⊗[k] ωωLine W) ⊗[k] ⨂[k]^6 (pairQP W x₀ hQ n) :=
  drrAssemble (genBasis (h1QPBasis W x₀ hQ n) (h0QPBasis W x₀ hQ n)) (lam0Basis W)
    ((pairingBasis W n).tensorProduct (φQBasis W x₀ hQ hu)) (ωωBasis W) (vQP W x₀ hQ hu n)
    (mumC2 hΔ)

theorem drrQP_section (n : ℕ) :
    drrQP W x₀ hQ hu hΔ n (W.Δ • PiTensorProduct.tprod k fun _ => lamQPGen W x₀ hQ n) =
      (c2Section W ⊗ₜ ωωGen W) ⊗ₜ
        PiTensorProduct.tprod k fun _ => pairingGen W n ⊗ₜ φQ W x₀ hQ hu :=
  drrAssemble_apply' (genBasis (h1QPBasis W x₀ hQ n) (h0QPBasis W x₀ hQ n)) (lam0Basis W)
    ((pairingBasis W n).tensorProduct (φQBasis W x₀ hQ hu)) (ωωBasis W) (vQP W x₀ hQ hu n)
    (mumC2 hΔ) _ _ _ _ (genBasis_apply _ _ _) (lam0Basis_apply (W := W) _)
    (by rw [Basis.tensorProduct_apply, pairingBasis_apply', φQBasis_apply]) (ωωBasis_apply _)
    W.Δ (c2Section W) (vQP_gen W x₀ hQ hu n) (mumC2_section hΔ)

variable (W) in
/-- **DRR for `𝒪(−(m+1)·O − Q)`.** -/
def drrQN (hΔ : W.Δ ∈ nonZeroDivisors k) (m : ℕ) :
    ⨂[k]^12 (lamQN W x₀ hQ (m + 1)) ≃ₗ[k] (c2Line W ⊗[k] ωωLine W) ⊗[k] ⨂[k]^6 (pairQN W x₀ hQ m) :=
  drrAssemble (genBasis (h1QNBasis W x₀ hQ (m + 1) (by omega)) (h0QNBasis W x₀ hQ (m + 1) (by omega)))
    (lam0Basis W) ((pairNegBasis W m).tensorProduct (φQBasis W x₀ hQ hu)) (ωωBasis W)
    (vQN W x₀ hQ hu m) (mumC2 hΔ)

theorem drrQN_section (m : ℕ) :
    drrQN W x₀ hQ hu hΔ m
      (W.Δ • PiTensorProduct.tprod k fun _ => lamQNGen W x₀ hQ (m + 1) (by omega)) =
      (c2Section W ⊗ₜ ωωGen W) ⊗ₜ
        PiTensorProduct.tprod k fun _ => pairNegBasis W m () ⊗ₜ φQ W x₀ hQ hu :=
  drrAssemble_apply'
    (genBasis (h1QNBasis W x₀ hQ (m + 1) (by omega)) (h0QNBasis W x₀ hQ (m + 1) (by omega)))
    (lam0Basis W) ((pairNegBasis W m).tensorProduct (φQBasis W x₀ hQ hu)) (ωωBasis W)
    (vQN W x₀ hQ hu m) (mumC2 hΔ) _ _ _ _ (genBasis_apply _ _ _) (lam0Basis_apply (W := W) _)
    (by rw [Basis.tensorProduct_apply, φQBasis_apply]) (ωωBasis_apply _)
    W.Δ (c2Section W) (vQN_gen W x₀ hQ hu m) (mumC2_section hΔ)

end DRR

/-! ### Universal instances -/

/-- **DRR for `𝒪(n·O)`, all `n ∈ ℤ`, on the universal family over `ℤ[a₁, …, a₆]`**, from the
uniform VAR2 (`n ≥ 0` and `n = −(m+1)`). -/
theorem universalWeierstrass_drr_uniform (n : ℕ) (m : ℕ) :
    (∃ Φ : ⨂[RUniv]^12 (lam Wuniv n) ≃ₗ[RUniv]
        (c2Line Wuniv ⊗[RUniv] ωωLine Wuniv) ⊗[RUniv] ⨂[RUniv]^6 (pairingN Wuniv n),
      Φ (Wuniv.Δ • PiTensorProduct.tprod RUniv fun _ => lamGenN Wuniv n) =
        (c2Section Wuniv ⊗ₜ ωωGen Wuniv) ⊗ₜ PiTensorProduct.tprod RUniv fun _ => pairingGen Wuniv n) ∧
    (∃ Φ : ⨂[RUniv]^12 (lamNeg Wuniv (m + 1)) ≃ₗ[RUniv]
        (c2Line Wuniv ⊗[RUniv] ωωLine Wuniv) ⊗[RUniv] ⨂[RUniv]^6 (pairNeg Wuniv m),
      Φ (Wuniv.Δ • PiTensorProduct.tprod RUniv fun _ => lamNegGen Wuniv (by omega : 1 ≤ m + 1)) =
        (c2Section Wuniv ⊗ₜ ωωGen Wuniv) ⊗ₜ PiTensorProduct.tprod RUniv fun _ => pairNegBasis Wuniv m ()) :=
  ⟨⟨drrP Wuniv Wuniv_Δ_mem n, drrP_section Wuniv_Δ_mem n⟩,
    ⟨drrM Wuniv Wuniv_Δ_mem m, drrM_section Wuniv_Δ_mem m⟩⟩

/-- **DRR for `𝒪(n·O − Q)`, all `n ∈ ℤ`, on the universal curve with a smooth section
`Q = (x₀, 0)`** over `ℤ[a₁, a₂, a₄, x₀]` (`n ≥ 0` and `n = −(m+1)`). -/
theorem universalWeierstrass_drr_twistQ (n : ℕ) (m : ℕ) :
    (∃ Φ : ⨂[RQ]^12 (lamQP WQ (MvPolynomial.X 3) WQ_point n) ≃ₗ[RQ]
        (c2Line WQ ⊗[RQ] ωωLine WQ) ⊗[RQ] ⨂[RQ]^6 (pairQP WQ (MvPolynomial.X 3) WQ_point n),
      Φ (WQ.Δ • PiTensorProduct.tprod RQ fun _ => lamQPGen WQ (MvPolynomial.X 3) WQ_point n) =
        (c2Section WQ ⊗ₜ ωωGen WQ) ⊗ₜ PiTensorProduct.tprod RQ fun _ =>
          pairingGen WQ n ⊗ₜ φQ WQ (MvPolynomial.X 3) WQ_point WQ_smooth) ∧
    (∃ Φ : ⨂[RQ]^12 (lamQN WQ (MvPolynomial.X 3) WQ_point (m + 1)) ≃ₗ[RQ]
        (c2Line WQ ⊗[RQ] ωωLine WQ) ⊗[RQ] ⨂[RQ]^6 (pairQN WQ (MvPolynomial.X 3) WQ_point m),
      Φ (WQ.Δ • PiTensorProduct.tprod RQ fun _ =>
          lamQNGen WQ (MvPolynomial.X 3) WQ_point (m + 1) (by omega)) =
        (c2Section WQ ⊗ₜ ωωGen WQ) ⊗ₜ PiTensorProduct.tprod RQ fun _ =>
          pairNegBasis WQ m () ⊗ₜ φQ WQ (MvPolynomial.X 3) WQ_point WQ_smooth) :=
  ⟨⟨drrQP WQ _ WQ_point WQ_smooth WQ_Δ_mem n, drrQP_section (hΔ := WQ_Δ_mem) (x₀ := MvPolynomial.X 3) (hQ := WQ_point) (hu := WQ_smooth) n⟩,
    ⟨drrQN WQ _ WQ_point WQ_smooth WQ_Δ_mem m, drrQN_section (hΔ := WQ_Δ_mem) (x₀ := MvPolynomial.X 3) (hQ := WQ_point) (hu := WQ_smooth) m⟩⟩

end ArithCoh.UniversalWeierstrass
