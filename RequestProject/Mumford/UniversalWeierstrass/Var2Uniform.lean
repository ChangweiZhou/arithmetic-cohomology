import RequestProject.Mumford.UniversalWeierstrass.DRRNeg
import RequestProject.Mumford.UniversalWeierstrass.TwistQ
import RequestProject.Mumford.UniversalWeierstrass.DRRPoint
import RequestProject.Infrastructure.Var2Step
import RequestProject.Infrastructure.DualStep

/-!
# A uniform VAR2, by restriction sequences and induction on the divisor

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §35 and the committed receipt.

For `L = 𝒪(D)` let `v_L : λ(L)^{⊗2} ≃ λ(𝒪)^{⊗2} ⊗ ⟨L, L ⊗ ω⁻¹⟩` be VAR2 (norm convention). For a
restriction sequence `0 → L(−S) → L → L|_S → 0` along a section `S`, put `F = L|_S`. Then
`Infrastructure/Var2Step.lean` turns `v_{L(−S)}` into `v_L` (`var2Up`), and `v_L` into
`v_{L(−S)}` (`var2Down`). Its two inputs are:
* `r : λ(L) ≃ λ(L(−S)) ⊗ F`, the determinant of the sequence;
* `q : ⟨L, L ⊗ ω⁻¹⟩ ≃ ⟨L(−S), L(−S) ⊗ ω⁻¹⟩ ⊗ F^{⊗2}`, the pairing step.

Every VAR2 below is produced by these two operations alone, starting from `L = 𝒪`, where VAR2 is
the identity.

| step | `r` | `q` |
|---|---|---|
| `𝒪(n·O) → 𝒪((n+1)·O)` | `restrictStep` | `qP`: from `N_{(n+1)O} ≅ T^{⊗ n(n+1)}` |
| `𝒪(−m·O) → 𝒪(−(m+1)·O)` | `restrictNeg`, `restrictNegZero` | `qM`: the dual (`dualStep`) of `qN` |
| `𝒪(n·O) → 𝒪(n·O − Q)` | `rQP`, `rQN` (`TwistQ.lean`) | `qQP`, `qQN`: the adjunction trivialization `φQ` of `⟨𝒪(Q), M⟩` |

Results:
* `vP n`, `vM m`, `vQP n`, `vQN m`: VAR2 for `𝒪(n·O)`, `𝒪(−(m+1)·O)`, `𝒪(n·O − Q)` and
  `𝒪(−(m+1)·O − Q)`, by induction.
* Their generator theorems (`vP_gen`, …).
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

/-- `det₀ ⊗ det₀`. -/
abbrev μ0 : lam W 0 ⊗[k] lam W 0 := lamGen0 W ⊗ₜ lamGen0 W

/-! ### The positive chain `𝒪 → 𝒪(O) → 𝒪(2·O) → ⋯` -/

/-- `N_{nO}(𝒪(n·O) ⊗ ω⁻¹) ≃ T^{⊗ n(n+1)}`. -/
def pN : (n : ℕ) → pairingN W n ≃ₗ[k] ⨂[k]^(tri n + tri n) (TO W)
  | 0 => lineEquiv (pairingBasis W 0) (tPowBasis W (tri 0 + tri 0))
  | m + 1 => pairingNormal W m

lemma pN_gen (n : ℕ) : pN W n (pairingGen W n) = PiTensorProduct.tprod k (fun _ => qGen W 0) := by
  cases n with
  | zero =>
    rw [pN, ← pairingBasis_apply' (W := W) 0 (), lineEquiv_apply, tPowBasis_apply]
  | succ m => exact pairingNormal_gen W m

lemma tri_two_succ (n : ℕ) : tri (n + 1) + tri (n + 1) = (tri n + tri n) + ((n + 1) + (n + 1)) := by
  simp only [tri]; ring

/-- **The pairing step at `O`**, `N_{(n+1)O}(M_{n+1}) ≃ N_{nO}(M_n) ⊗ (L|_O)^{⊗2}`, with
`L = 𝒪((n+1)·O)`. It regroups the normal forms `N_{nO}(M_n) ≅ T^{⊗ n(n+1)}` (`pairingNormal`) and
`L|_O ≅ T^{⊗(n+1)}` (`mulIso`). -/
def qP (n : ℕ) : pairingN W (n + 1) ≃ₗ[k] pairingN W n ⊗[k] (QN W n ⊗[k] QN W n) :=
  regroupLine (pN W (n + 1)) (tri_two_succ n) (pN W n) (splitPow (mulIso W n) (mulIso W n))

lemma qP_gen (n : ℕ) :
    qP W n (pairingGen W (n + 1)) = pairingGen W n ⊗ₜ (qGen W n ⊗ₜ qGen W n) :=
  regroupLine_apply _ _ _ _ (qGen W 0) _ _ _ (pN_gen W (n + 1)) (pN_gen W n)
    (by rw [splitPow_apply, mulIso_gen])

/-- VAR2 for `𝒪`: the identity, `⟨𝒪, ω⁻¹⟩ = N_∅ = k`. -/
def vP0 : lam W 0 ⊗[k] lam W 0 ≃ₗ[k] (lam W 0 ⊗[k] lam W 0) ⊗[k] pairingN W 0 :=
  (TensorProduct.rid k _).symm.trans
    (TensorProduct.congr (LinearEquiv.refl k _) (lineEquiv (Basis.singleton Unit k) (pairingBasis W 0)))

/-- **VAR2 for `𝒪(n·O)`, `n ≥ 0`, by induction along `0 → 𝒪(n·O) → 𝒪((n+1)·O) → L|_O → 0`.** -/
def vP : (n : ℕ) → lam W n ⊗[k] lam W n ≃ₗ[k] (lam W 0 ⊗[k] lam W 0) ⊗[k] pairingN W n
  | 0 => vP0 W
  | n + 1 => var2Up (restrictStep W n) (qP W n) (vP n)

lemma restrictStep_gen (n : ℕ) : restrictStep W n (lamGenN W (n + 1)) =
    (if n = 0 then (-1 : k) else 1) • (lamGenN W n ⊗ₜ qGen W n) := by
  cases n with
  | zero => exact restrictIsoZero_lamGen W
  | succ m => rw [if_neg (by omega), one_smul]; exact restrictIso_lamGen W m

lemma vP_succ (n : ℕ) : vP W (n + 1) = var2Up (restrictStep W n) (qP W n) (vP W n) := rfl

lemma sign_sq (n : ℕ) : ((if n = 0 then (-1 : k) else 1) * if n = 0 then (-1 : k) else 1) = 1 := by
  split_ifs <;> norm_num

theorem vP_gen (n : ℕ) : vP W n (lamGenN W n ⊗ₜ lamGenN W n) = μ0 W ⊗ₜ pairingGen W n := by
  induction n with
  | zero =>
    show vP0 W (lamGen0 W ⊗ₜ lamGen0 W) = _
    rewrite [vP0, LinearEquiv.trans_apply, TensorProduct.rid_symm_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, show (1 : k) = Basis.singleton Unit k () by simp, lineEquiv_apply,
      pairingBasis_apply']
    rfl
  | succ n ih =>
    exact var2Up_apply_one (restrictStep W n) (qP W n) (vP W n) (lamGenN W (n + 1)) (lamGenN W n)
      (qGen W n) (if n = 0 then (-1 : k) else 1) (sign_sq n) (pairingGen W (n + 1)) (pairingGen W n)
      (μ0 W) (restrictStep_gen W n) (qP_gen W n) ih

/-! ### The negative chain `𝒪 → 𝒪(−O) → 𝒪(−2·O) → ⋯` -/

/-- `N_j = N_{jO}(𝒪(−j·O) ⊗ ω⁻¹)`. -/
abbrev NN (j : ℕ) := pairingG W (-(j : ℤ)) j

/-- `j(j−1)`. -/
def tN : ℕ → ℕ
  | 0 => 0
  | m + 1 => tri m + tri m

lemma tN_succ (j : ℕ) : tN (j + 1) = tN j + (j + j) := by
  cases j with
  | zero => rfl
  | succ m => simp only [tN, tri]; ring

/-- `N_j ≃ S^{⊗ j(j−1)}`. -/
def pNN : (j : ℕ) → NN W j ≃ₗ[k] ⨂[k]^(tN j) (SO W)
  | 0 => lineEquiv (pairingBasisG W _ 0) (linePowBasis (fqBasis W (-1)) (tN 0))
  | m + 1 => pairingNormalNeg W m

lemma pNN_gen (j : ℕ) : pNN W j (pairingGenG W _ j) = PiTensorProduct.tprod k (fun _ => fqGen W (-1)) := by
  cases j with
  | zero =>
    rw [pNN, ← pairingBasisG_apply W _ 0 (), lineEquiv_apply, linePowBasis_apply, fqBasis_apply]
  | succ m => exact pairingNormalNeg_gen W m

/-- **The norm step at `O` in negative degree**: `N_{j+1} ≃ N_j ⊗ (𝒪(−j·O)|_O)^{⊗2}`. -/
def qN (j : ℕ) : NN W (j + 1) ≃ₗ[k] NN W j ⊗[k] (FQ W (-(j : ℤ)) ⊗[k] FQ W (-(j : ℤ))) :=
  regroupLine (pNN W (j + 1)) (tN_succ j) (pNN W j) (splitPow (mulS W j) (mulS W j))

lemma qN_gen (j : ℕ) : qN W j (pairingGenG W _ (j + 1)) =
    pairingGenG W _ j ⊗ₜ (fqGen W (-(j : ℤ)) ⊗ₜ fqGen W (-(j : ℤ))) :=
  regroupLine_apply _ _ _ _ (fqGen W (-1)) _ _ _ (pNN_gen W (j + 1)) (pNN_gen W j)
    (by rw [splitPow_apply, mulS_gen])

lemma qN_basis (j : ℕ) : qN W j (pairingBasisG W _ (j + 1) default) =
    pairingBasisG W _ j default ⊗ₜ
      ((fqBasis W (-(j : ℤ))).tensorProduct (fqBasis W (-(j : ℤ))) default) := by
  rw [pairingBasisG_apply, pairingBasisG_apply, Basis.tensorProduct_apply, fqBasis_apply]
  exact qN_gen W j

/-- **The pairing step at `O` in negative degree** (`L = 𝒪(−(m+1)·O)`):
`⟨L, L ⊗ ω⁻¹⟩ ≃ ⟨L(−O), L(−O) ⊗ ω⁻¹⟩ ⊗ (L|_O)^{⊗2}`, the dual of `qN`. -/
def qM (m : ℕ) : pairNeg W m ≃ₗ[k] pairNeg W (m + 1) ⊗[k]
    (FQ W (-((m + 1 : ℕ) : ℤ)) ⊗[k] FQ W (-((m + 1 : ℕ) : ℤ))) :=
  dualStep (pairingBasisG W _ (m + 1 + 1)) (pairingBasisG W _ (m + 1))
    ((fqBasis W _).tensorProduct (fqBasis W _)) (qN W (m + 1)) (qN_basis W (m + 1))

lemma qM_gen (m : ℕ) : qM W m (pairNegBasis W m ()) =
    pairNegBasis W (m + 1) () ⊗ₜ ((fqBasis W _).tensorProduct (fqBasis W _) default) :=
  dualStep_gen' (pairingBasisG W _ (m + 1 + 1)) (pairingBasisG W _ (m + 1))
    ((fqBasis W _).tensorProduct (fqBasis W _)) (qN W (m + 1)) (qN_basis W (m + 1))

/-- The pairing step from `𝒪` to `𝒪(−O)`: `⟨𝒪, ω⁻¹⟩ = N_∅ ≃ N_O(𝒪(−O) ⊗ ω⁻¹)^∨ ⊗ (𝒪|_O)^{⊗2}`,
all three lines being canonically trivial (`N_∅`, the norm of `M|_O ≅ 𝒪|_O`, and `𝒪|_O ∋ [1]`). -/
def qM0 : pairingN W 0 ≃ₗ[k] pairNeg W 0 ⊗[k] (FQ W 0 ⊗[k] FQ W 0) :=
  lineEquiv (pairingBasis W 0) ((pairNegBasis W 0).tensorProduct
    ((fqBasis W 0).tensorProduct (fqBasis W 0)))

lemma qM0_gen : qM0 W (pairingBasis W 0 default) = pairNegBasis W 0 () ⊗ₜ
    ((fqBasis W 0).tensorProduct (fqBasis W 0) default) := by
  rw [qM0, lineEquiv_apply, Basis.tensorProduct_apply]
  rfl

/-- **VAR2 for `𝒪(−(m+1)·O)`, by induction along `0 → L(−O) → L → L|_O → 0`.** -/
def vM : (m : ℕ) → lamNeg W (m + 1) ⊗[k] lamNeg W (m + 1) ≃ₗ[k]
    (lam W 0 ⊗[k] lam W 0) ⊗[k] pairNeg W m
  | 0 => var2Down (restrictNegZero W) (qM0 W) (vP W 0) (fqBasis W 0)
  | m + 1 => var2Down (restrictNeg W (m + 1) (by omega)) (qM W m) (vM m) (fqBasis W _)

lemma fqBasis_tensor (w : ℤ) : (fqBasis W w).tensorProduct (fqBasis W w) default =
    fqBasis W w default ⊗ₜ fqBasis W w default := Basis.tensorProduct_apply _ _ _ _

theorem vM_gen (m : ℕ) :
    vM W m (lamNegGen W (by omega : 1 ≤ m + 1) ⊗ₜ lamNegGen W (by omega : 1 ≤ m + 1)) =
      μ0 W ⊗ₜ pairNegBasis W m () := by
  induction m with
  | zero =>
    refine var2Down_apply' (restrictNegZero W) (qM0 W) (vP W 0) (fqBasis W 0) (lamGen0 W) _ 1
      (by ring) (pairingBasis W 0 default) _ (μ0 W) _ ?_ (qM0_gen W) (fqBasis_tensor W 0) ?_
    · rw [restrictNegZero_ref, fqBasis_apply, one_smul]
    · rw [pairingBasis_apply']; exact vP_gen W 0
  | succ m ih =>
    exact var2Down_apply' (restrictNeg W (m + 1) (by omega)) (qM W m) (vM W m) (fqBasis W _) _ _
      ((-1 : k) ^ (m + 1 + 1)) (by rw [← mul_pow]; norm_num) _ _ (μ0 W) _
      (by rw [restrictNeg_lamNegGen, fqBasis_apply]) (qM_gen W m) (fqBasis_tensor W _) ih

end ArithCoh.UniversalWeierstrass
