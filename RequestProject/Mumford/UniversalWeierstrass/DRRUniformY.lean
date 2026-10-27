import RequestProject.Mumford.UniversalWeierstrass.DRRUniform
import RequestProject.Mumford.UniversalWeierstrass.CmpQY
import RequestProject.Mumford.UniversalWeierstrass.PairQY

/-!
# VAR2 and DRR for `𝒪(n·O − Q)`, all `n ∈ ℤ`, `Q = (x₀, y₀)` with `y₀` a unit

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §36 and the committed receipt.

**The pairing** in the norm convention, `⟨𝒪(n·O − Q), M⟩ = ⟨𝒪(n·O), M⟩_{nO} ⊗ N_Q(M|_Q)^∨`:
* `pairPY n = N_{nO}((L(−Q) ⊗ ω⁻¹)|_{nO}) ⊗ pairQ^∨`, `n ≥ 0`;
* `pairNY m = N_{(m+1)O}(…)^∨ ⊗ pairQ^∨`, `n = −(m+1)`.

Here the module near `O` is the actual `D₊Y` module of `L(−Q)` (`CmpQY.lean`), and
`pairQ = N_Q(m_Q ⊗ ω_Z⁻¹)` (`PairQY.lean`).

**The pairing step along `Q`**: `cmpPY`/`cmpNY` (the map induced by `L(−Q) ⊂ L`, `cmpPY_eq`)
followed by the adjunction trivialization `φQ` of `pairQ`.

**VAR2** (`vPY`, `vNY`) is `var2Down` along `rPY`, `rNY` (`TwistQY.lean`), starting from the
uniform VAR2 `vP`, `vM`. **DRR** (`drrPY`, `drrNY`) comes with section theorems.
`universalWeierstrass_drr_twistQY` is over `ℤ[a₁, a₂, a₄, x₀]` with `Q = (x₀, 1)`.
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

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (x₀ y₀ : k)
  (hQ : y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)
  (hy : IsUnit y₀) (hu : IsUnit (2 * y₀ + W.a₁ * x₀ + W.a₃))

/-- The basis `φQ` of `⟨𝒪(Q), M⟩^∨`. -/
def φQYBasis : Basis Unit k (Module.Dual k (PtY.pairQ W x₀ y₀ hQ)) :=
  (Basis.singleton Unit k).map (PtY.kToDual W x₀ y₀ hQ hu)

lemma φQYBasis_apply (u : Unit) : φQYBasis W x₀ y₀ hQ hu u = PtY.φQ W x₀ y₀ hQ hu := by
  rw [φQYBasis, Basis.map_apply, Basis.singleton_apply, PtY.kToDual_one]

/-- **The pairing step along `Q`**: `c : P ≃ P''` (the comparison near `O`), then
`p ↦ (c p ⊗ φQ) ⊗ (1 ⊗ 1)`. -/
def qQY {P P'' : Type*} [AddCommMonoid P] [Module k P] [AddCommMonoid P''] [Module k P'']
    (c : P ≃ₗ[k] P'') : P ≃ₗ[k] (P'' ⊗[k] Module.Dual k (PtY.pairQ W x₀ y₀ hQ)) ⊗[k] (k ⊗[k] k) :=
  c.trans <| (TensorProduct.rid k P'').symm.trans
    (TensorProduct.congr
      ((TensorProduct.rid k P'').symm.trans (TensorProduct.congr (LinearEquiv.refl k P'')
        (PtY.kToDual W x₀ y₀ hQ hu)))
      (TensorProduct.lid k k).symm)

lemma qQY_apply {P P'' : Type*} [AddCommMonoid P] [Module k P] [AddCommMonoid P''] [Module k P'']
    (c : P ≃ₗ[k] P'') (p : P) :
    qQY W x₀ y₀ hQ hu c p = (c p ⊗ₜ PtY.φQ W x₀ y₀ hQ hu) ⊗ₜ (Basis.singleton Unit k default ⊗ₜ
      Basis.singleton Unit k default) := by
  simp only [qQY, LinearEquiv.trans_apply, TensorProduct.rid_symm_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, PtY.kToDual_one, TensorProduct.lid_symm_apply, Basis.singleton_apply]

/-! ### `n ≥ 0` -/

/-- **`⟨𝒪(n·O − Q), M⟩`**, `y₀` a unit. -/
abbrev pairPY (n : ℕ) :=
  pairing (nODiv W n) (MPY W x₀ y₀ hQ hy n) ⊗[k] Module.Dual k (PtY.pairQ W x₀ y₀ hQ)

/-- **VAR2 for `𝒪(n·O − Q)`.** -/
def vPY (n : ℕ) : lamPY W x₀ y₀ hQ hy n ⊗[k] lamPY W x₀ y₀ hQ hy n ≃ₗ[k]
    (lam W 0 ⊗[k] lam W 0) ⊗[k] pairPY W x₀ y₀ hQ hy n :=
  var2Down (rPY W x₀ y₀ hQ hy n) (qQY W x₀ y₀ hQ hu (cmpPY W x₀ y₀ hQ hy n).symm) (vP W n)
    (Basis.singleton Unit k)

theorem vPY_gen (n : ℕ) :
    vPY W x₀ y₀ hQ hy hu n (lamPYGen W x₀ y₀ hQ hy n ⊗ₜ lamPYGen W x₀ y₀ hQ hy n) =
      μ0 W ⊗ₜ (pairingPYBasis W x₀ y₀ hQ hy n () ⊗ₜ PtY.φQ W x₀ y₀ hQ hu) := by
  have hv : vP W n (gen (h1ref W n) (h0ref W n) ⊗ₜ gen (h1ref W n) (h0ref W n)) =
      μ0 W ⊗ₜ pairingGen W n := by rw [← lamGenN_eq]; exact vP_gen W n
  have hr : rPY W x₀ y₀ hQ hy n (gen (h1ref W n) (h0ref W n)) =
      ((-1 : k) ^ rr n) • (lamPYGen W x₀ y₀ hQ hy n ⊗ₜ Basis.singleton Unit k default) := by
    rw [rPY_gen, Basis.singleton_apply]
  have hc : (cmpPY W x₀ y₀ hQ hy n).symm (pairingGen W n) = pairingPYBasis W x₀ y₀ hQ hy n () := by
    rw [LinearEquiv.symm_apply_eq, cmpPY_gen]
  have hq : qQY W x₀ y₀ hQ hu (cmpPY W x₀ y₀ hQ hy n).symm (pairingGen W n) =
      (pairingPYBasis W x₀ y₀ hQ hy n () ⊗ₜ PtY.φQ W x₀ y₀ hQ hu) ⊗ₜ
        (Basis.singleton Unit k default ⊗ₜ Basis.singleton Unit k default) := by
    rw [qQY_apply, hc]
  exact var2Down_apply (rPY W x₀ y₀ hQ hy n) _ (vP W n)
    (Basis.singleton Unit k) _ _ ((-1 : k) ^ rr n) (by rw [← mul_pow]; norm_num) _ _ (μ0 W) hr
    hq hv

/-! ### `n = −(m+1) < 0` -/

/-- **`⟨𝒪(−(m+1)·O − Q), M⟩`**, `y₀` a unit. -/
abbrev pairNY (m : ℕ) :=
  Module.Dual k (pairing (nODiv W (m + 1)) (MNY W x₀ y₀ hQ hy (m + 1))) ⊗[k]
    Module.Dual k (PtY.pairQ W x₀ y₀ hQ)

lemma lineEquiv_dualMap {ι κ A B : Type*} [Unique ι] [Unique κ] [AddCommMonoid A] [Module k A]
    [AddCommMonoid B] [Module k B] (bA : Basis ι k A) (bB : Basis κ k B) :
    (lineEquiv bA bB).dualMap (bB.dualBasis default) = bA.dualBasis default := by
  refine bA.ext fun i => ?_
  rw [LinearEquiv.dualMap_apply, Subsingleton.elim i default, lineEquiv_apply,
    Basis.dualBasis_apply_self, Basis.dualBasis_apply_self]
  rfl

/-- **VAR2 for `𝒪(−(m+1)·O − Q)`.** -/
def vNY (m : ℕ) : lamNY W x₀ y₀ hQ hy (m + 1) ⊗[k] lamNY W x₀ y₀ hQ hy (m + 1) ≃ₗ[k]
    (lam W 0 ⊗[k] lam W 0) ⊗[k] pairNY W x₀ y₀ hQ hy m :=
  var2Down (rNY W x₀ y₀ hQ hy (m + 1) (by omega))
    (qQY W x₀ y₀ hQ hu (cmpNY W x₀ y₀ hQ hy (m + 1)).dualMap) (vM W m) (Basis.singleton Unit k)

theorem vNY_gen (m : ℕ) :
    vNY W x₀ y₀ hQ hy hu m (lamNYGen W x₀ y₀ hQ hy (m + 1) (by omega) ⊗ₜ
      lamNYGen W x₀ y₀ hQ hy (m + 1) (by omega)) =
      μ0 W ⊗ₜ ((pairingNYBasis W x₀ y₀ hQ hy (m + 1)).dualBasis () ⊗ₜ PtY.φQ W x₀ y₀ hQ hu) := by
  have hr : rNY W x₀ y₀ hQ hy (m + 1) (by omega) (lamNegGen W (by omega : 1 ≤ m + 1)) =
      (1 : k) • (lamNYGen W x₀ y₀ hQ hy (m + 1) (by omega) ⊗ₜ Basis.singleton Unit k default) := by
    rw [rNY_gen, Basis.singleton_apply, one_smul]
  have hc : (cmpNY W x₀ y₀ hQ hy (m + 1)).dualMap (pairNegBasis W m ()) =
      (pairingNYBasis W x₀ y₀ hQ hy (m + 1)).dualBasis () := by
    unfold cmpNY pairNegBasis
    exact lineEquiv_dualMap (pairingNYBasis W x₀ y₀ hQ hy (m + 1)) (pairingBasisG W _ (m + 1))
  have hq : qQY W x₀ y₀ hQ hu (cmpNY W x₀ y₀ hQ hy (m + 1)).dualMap (pairNegBasis W m ()) =
      ((pairingNYBasis W x₀ y₀ hQ hy (m + 1)).dualBasis () ⊗ₜ PtY.φQ W x₀ y₀ hQ hu) ⊗ₜ
        (Basis.singleton Unit k default ⊗ₜ Basis.singleton Unit k default) := by
    rw [qQY_apply, hc]
  exact var2Down_apply (rNY W x₀ y₀ hQ hy (m + 1) (by omega)) _ (vM W m)
    (Basis.singleton Unit k) _ _ 1 (by ring) _ _ (μ0 W) hr hq (vM_gen W m)

/-! ### DRR -/

section DRR

variable {W x₀ y₀ hQ hy hu} (hΔ : W.Δ ∈ nonZeroDivisors k)

variable (W x₀ y₀ hQ hy hu) in
/-- **DRR for `𝒪(n·O − Q)`, `n ≥ 0`, `y₀` a unit.** -/
def drrPY (hΔ : W.Δ ∈ nonZeroDivisors k) (n : ℕ) :
    ⨂[k]^12 (lamPY W x₀ y₀ hQ hy n) ≃ₗ[k] (c2Line W ⊗[k] ωωLine W) ⊗[k] ⨂[k]^6 (pairPY W x₀ y₀ hQ hy n) :=
  drrAssemble (genBasis (gH1Basis W _ (stepPY W x₀ y₀ hQ hy n) (stepPY_ev W x₀ y₀ hQ hy n))
      (gH0Basis W _ (stepPY W x₀ y₀ hQ hy n) (stepPY_ev W x₀ y₀ hQ hy n))) (lam0Basis W)
    ((pairingPYBasis W x₀ y₀ hQ hy n).tensorProduct (φQYBasis W x₀ y₀ hQ hu)) (ωωBasis W)
    (vPY W x₀ y₀ hQ hy hu n) (mumC2 hΔ)

theorem drrPY_section (n : ℕ) :
    drrPY W x₀ y₀ hQ hy hu hΔ n (W.Δ • PiTensorProduct.tprod k fun _ => lamPYGen W x₀ y₀ hQ hy n) =
      (c2Section W ⊗ₜ ωωGen W) ⊗ₜ PiTensorProduct.tprod k fun _ =>
        pairingPYBasis W x₀ y₀ hQ hy n () ⊗ₜ PtY.φQ W x₀ y₀ hQ hu :=
  drrAssemble_apply' _ (lam0Basis W)
    ((pairingPYBasis W x₀ y₀ hQ hy n).tensorProduct (φQYBasis W x₀ y₀ hQ hu)) (ωωBasis W)
    (vPY W x₀ y₀ hQ hy hu n) (mumC2 hΔ) _ _ _ _ (genBasis_apply _ _ _) (lam0Basis_apply (W := W) _)
    (by rw [Basis.tensorProduct_apply, φQYBasis_apply]) (ωωBasis_apply _)
    W.Δ (c2Section W) (vPY_gen W x₀ y₀ hQ hy hu n) (mumC2_section hΔ)

variable (W x₀ y₀ hQ hy hu) in
/-- **DRR for `𝒪(−(m+1)·O − Q)`, `y₀` a unit.** -/
def drrNY (hΔ : W.Δ ∈ nonZeroDivisors k) (m : ℕ) :
    ⨂[k]^12 (lamNY W x₀ y₀ hQ hy (m + 1)) ≃ₗ[k]
      (c2Line W ⊗[k] ωωLine W) ⊗[k] ⨂[k]^6 (pairNY W x₀ y₀ hQ hy m) :=
  drrAssemble (genBasis (gH1NBasis W _ (by omega : 1 ≤ m + 1) (stepNY W x₀ y₀ hQ hy (m + 1))
      (liftNY W x₀ y₀ hQ hy (m + 1) (by omega)) (h1Map_liftNY W x₀ y₀ hQ hy (m + 1) (by omega)))
      (gH0NBasis W _ (by omega : 1 ≤ m + 1) (stepNY W x₀ y₀ hQ hy (m + 1)))) (lam0Basis W)
    ((pairingNYBasis W x₀ y₀ hQ hy (m + 1)).dualBasis.tensorProduct (φQYBasis W x₀ y₀ hQ hu))
    (ωωBasis W) (vNY W x₀ y₀ hQ hy hu m) (mumC2 hΔ)

theorem drrNY_section (m : ℕ) :
    drrNY W x₀ y₀ hQ hy hu hΔ m
      (W.Δ • PiTensorProduct.tprod k fun _ => lamNYGen W x₀ y₀ hQ hy (m + 1) (by omega)) =
      (c2Section W ⊗ₜ ωωGen W) ⊗ₜ PiTensorProduct.tprod k fun _ =>
        (pairingNYBasis W x₀ y₀ hQ hy (m + 1)).dualBasis () ⊗ₜ PtY.φQ W x₀ y₀ hQ hu :=
  drrAssemble_apply' _ (lam0Basis W)
    ((pairingNYBasis W x₀ y₀ hQ hy (m + 1)).dualBasis.tensorProduct (φQYBasis W x₀ y₀ hQ hu))
    (ωωBasis W) (vNY W x₀ y₀ hQ hy hu m) (mumC2 hΔ) _ _ _ _ (genBasis_apply _ _ _)
    (lam0Basis_apply (W := W) _) (by rw [Basis.tensorProduct_apply, φQYBasis_apply])
    (ωωBasis_apply _) W.Δ (c2Section W) (vNY_gen W x₀ y₀ hQ hy hu m) (mumC2_section hΔ)

end DRR

/-! ### The universal curve with a section `Q = (x₀, 1)` -/

/-- **The universal Weierstrass curve with a smooth section `Q = (x₀, 1)`**:
`a₃ = −1 − a₁x₀` (so `u = 2y₀ + a₁x₀ + a₃ = 1`) and `a₆ = −(x₀³ + a₂x₀² + a₄x₀)`. -/
def WQY : WeierstrassCurve RQ where
  a₁ := MvPolynomial.X 0
  a₂ := MvPolynomial.X 1
  a₃ := -1 - MvPolynomial.X 0 * MvPolynomial.X 3
  a₄ := MvPolynomial.X 2
  a₆ := -(MvPolynomial.X 3 ^ 3 + MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 +
    MvPolynomial.X 2 * MvPolynomial.X 3)

lemma WQY_point : (1 : RQ) ^ 2 + WQY.a₁ * MvPolynomial.X 3 * 1 + WQY.a₃ * 1 =
    MvPolynomial.X 3 ^ 3 + WQY.a₂ * MvPolynomial.X 3 ^ 2 + WQY.a₄ * MvPolynomial.X 3 + WQY.a₆ := by
  simp only [WQY]; ring

lemma WQY_smooth : IsUnit (2 * (1 : RQ) + WQY.a₁ * MvPolynomial.X 3 + WQY.a₃) := by
  simp only [WQY]; ring_nf; exact isUnit_one

lemma WQY_Δ_ne_zero : WQY.Δ ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval ![(0 : ℤ), 0, -1, 0]) h
  simp [WQY, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] at this

lemma WQY_Δ_mem : WQY.Δ ∈ nonZeroDivisors RQ := mem_nonZeroDivisors_of_ne_zero WQY_Δ_ne_zero

/-- **DRR for `𝒪(n·O − Q)`, all `n ∈ ℤ`, `Q = (x₀, 1)` on the universal curve over
`ℤ[a₁, a₂, a₄, x₀]`** (`n ≥ 0` and `n = −(m+1)`). -/
theorem universalWeierstrass_drr_twistQY (n m : ℕ) :
    (∃ Φ : ⨂[RQ]^12 (lamPY WQY (MvPolynomial.X 3) 1 WQY_point isUnit_one n) ≃ₗ[RQ]
        (c2Line WQY ⊗[RQ] ωωLine WQY) ⊗[RQ] ⨂[RQ]^6 (pairPY WQY (MvPolynomial.X 3) 1 WQY_point isUnit_one n),
      Φ (WQY.Δ • PiTensorProduct.tprod RQ fun _ => lamPYGen WQY (MvPolynomial.X 3) 1 WQY_point isUnit_one n) =
        (c2Section WQY ⊗ₜ ωωGen WQY) ⊗ₜ PiTensorProduct.tprod RQ fun _ =>
          pairingPYBasis WQY (MvPolynomial.X 3) 1 WQY_point isUnit_one n () ⊗ₜ
            PtY.φQ WQY (MvPolynomial.X 3) 1 WQY_point WQY_smooth) ∧
    (∃ Φ : ⨂[RQ]^12 (lamNY WQY (MvPolynomial.X 3) 1 WQY_point isUnit_one (m + 1)) ≃ₗ[RQ]
        (c2Line WQY ⊗[RQ] ωωLine WQY) ⊗[RQ] ⨂[RQ]^6 (pairNY WQY (MvPolynomial.X 3) 1 WQY_point isUnit_one m),
      Φ (WQY.Δ • PiTensorProduct.tprod RQ fun _ =>
          lamNYGen WQY (MvPolynomial.X 3) 1 WQY_point isUnit_one (m + 1) (by omega)) =
        (c2Section WQY ⊗ₜ ωωGen WQY) ⊗ₜ PiTensorProduct.tprod RQ fun _ =>
          (pairingNYBasis WQY (MvPolynomial.X 3) 1 WQY_point isUnit_one (m + 1)).dualBasis () ⊗ₜ
            PtY.φQ WQY (MvPolynomial.X 3) 1 WQY_point WQY_smooth) :=
  ⟨⟨drrPY WQY _ _ WQY_point isUnit_one WQY_smooth WQY_Δ_mem n,
      drrPY_section (hΔ := WQY_Δ_mem) (hu := WQY_smooth) n⟩,
    ⟨drrNY WQY _ _ WQY_point isUnit_one WQY_smooth WQY_Δ_mem m,
      drrNY_section (hΔ := WQY_Δ_mem) (hu := WQY_smooth) m⟩⟩

end ArithCoh.UniversalWeierstrass
