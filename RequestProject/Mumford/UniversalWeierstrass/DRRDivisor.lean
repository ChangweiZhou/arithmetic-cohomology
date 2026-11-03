import RequestProject.Mumford.UniversalWeierstrass.DRR
import RequestProject.Mumford.UniversalWeierstrass.DeligneSymbols

/-!
# DRR for `L = 𝒪(D)`, `D` the divisor of a rational section, via the general pairing

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §26 and the committed receipt.

**Which `L`.** `L = 𝒪(n·O)`, `n ≥ 0`, presented as `𝒪(D)` by a rational section `l = (f/f₂)·1_n`
of degree `n` (`RSec`, `l.w = n + l.w₂`), with `D = div l = V(f) − V(f₂)`. Every such `D` is
covered. For every `n ≥ 0` there are such sections, for example `l = zmon (n+2) / x`.

**The second slot** `M = L ⊗ ω⁻¹`.
* On `D₊Y` it is `Mn W n = 𝒪(n·O) ⊗ ω⁻¹` with the local generator `m0 = e_n ⊗ θ^∨` (`PairingN.lean`).
* On `D₊Z` it is `ω_Z⁻¹ = Hom(ω_Z, O)` (`ωZinv`). The global `η` is `(−η_Z, η_Y)`
  (`omega_trivialization`), so `L ⊗ ω⁻¹` has the frame `1_n ⊗ η^∨ = −η_Z^∨` there (`τM`).
* A rational section `m = (g/g₂)·(1_n ⊗ η^∨)` that is regular near `O` is given by
  `g`, `g₂` monic polar of orders `v = n + v₂`, `v₂`, together with its value `g_Y ∈ 𝒪(n·O)` on
  `D₊Y`. The two are glued by `resZ g = g_Y · resZ g₂` in the overlap ring (`hglue`).

**Comparison `⟨𝒪(n·O), M⟩ ≃ ⟨𝒪(D), M⟩`** (`cmpN l`).
* `N_{nO}(g_Y ⊗ θ^∨) = lc(g_Y)^n · N_{nO}(m0)` (`pairingOf_nODiv_lc`), and `lc(g_Y) = 1`
  (`lc_glue`).
* `cmpN_symbol`: Deligne's relation `⟨l, m⟩ = χ(div m) ⟨1_n, m⟩`, with `χ = l / 1_n = f/f₂`, for
  every such test section `m`. Here `⟨1_n, m⟩ = N_{nO}(m)` and `⟨l, m⟩ = dSym`. It holds for all
  `m` by rational Weil reciprocity; the tame sign at `O` is `(−1)^n`. `cmpN_symbol_zmon` gives
  explicit test sections for every `n ≥ 2`.
* `cmpN_trans`: `cmpN l' = cmpN l ≫ dTrans l l'`.

**DRR** (`drrIsoD`):
  `λ(𝒪(D))^{⊗12} ≃ (𝒪(Δ) ⊗ ⟨ω, ω⟩) ⊗ ⟨𝒪(D), 𝒪(D) ⊗ ω⁻¹⟩^{⊗6}`,
  `drrIsoD_section`: `Δ • det^{⊗12} ↦ (c₂-section ⊗ ⟨η, η⟩) ⊗ ⟨l, 1_n ⊗ η^∨⟩^{⊗6}`.
  `drrIsoD_trans`: changing the section `l` composes with `dTrans`, so the canonical sections
  correspond.

`λ(𝒪(D))` is `λ(𝒪(n·O))`: `𝒪(D) = 𝒪(n·O)` as a bundle, and `l` is its rational section. The new
content is on the pairing side.
-/

noncomputable section

open Module TensorProduct PiTensorProduct

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] {W : WeierstrassCurve k}

/-! ### `N_{nO}` of a section of `𝒪(n·O) ⊗ ω⁻¹` -/

lemma pairingOf_nODiv_zero (x y : Mn W 0) :
    pairingOf (nODiv W 0) x = pairingOf (nODiv W 0) y := by
  refine LinearMap.ext fun ω => AlternatingMap.ext fun v => ?_
  simp only [pairingOf, normOf_apply]
  congr 1
  funext i
  exact i.elim0

/-- The quotient map `O_{(m+1)O} ⊗ M → O_O ⊗ M`. -/
def toFibre (m : ℕ) :
    ((YRing W ⧸ IO W ^ (m + 1)) ⊗[YRing W] Mn W (m + 1)) →ₗ[YRing W] fibreO W (m + 1) :=
  LinearMap.rTensor _ (Ideal.Quotient.factorₐ (YRing W)
    (Ideal.pow_le_pow_right (by omega : 1 ≤ m + 1))).toLinearMap

lemma toFibre_tmul (m : ℕ) (u : YRing W) (x : Mn W (m + 1)) :
    toFibre m (Ideal.Quotient.mk _ u ⊗ₜ[YRing W] x) =
      Ideal.Quotient.mk _ u ⊗ₜ[YRing W] x := rfl

/-- **`N_{nO}(h ⊗ θ^∨) = lc_n(h)^n · N_{nO}(e_n ⊗ θ^∨)`** for every section `h` of `𝒪(n·O)` on
`D₊Y`. -/
theorem pairingOf_nODiv_lc (n : ℕ) (h : MtwY W n) :
    pairingOf (nODiv W n) (h ⊗ₜ[YRing W] θdual W) = lc W n (h : OvRing W) ^ n • pairingGen W n := by
  cases n with
  | zero =>
    rw [pow_zero, one_smul, pairingGen]
    exact pairingOf_nODiv_zero _ _
  | succ m =>
    obtain ⟨b, hb⟩ := (restrict_generator W (le_refl (m + 1))).2
      ((1 : YRing W ⧸ IO W ^ (m + 1)) ⊗ₜ[YRing W] (h ⊗ₜ[YRing W] θdual W))
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [mulBy_apply] at hb
    -- the value of `u` at `O`
    have hO : zeroSectionHom W u = lc W ((m + 1 : ℕ) : ℤ) (h : OvRing W) := by
      have h1 := congrArg (toFibre m) hb
      have hl : toFibre m (Ideal.Quotient.mk (IO W ^ (m + 1)) u •
          ((1 : YRing W ⧸ IO W ^ (m + 1)) ⊗ₜ[YRing W] m0 W (m + 1))) =
          zeroSectionHom W u • fibreGen W (m + 1) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, toFibre_tmul,
          ← one_tmul_smul_m0, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
          mul_one]
        rfl
      have hr : toFibre m ((1 : YRing W ⧸ IO W ^ (m + 1)) ⊗ₜ[YRing W] (h ⊗ₜ[YRing W] θdual W)) =
          lc W ((m + 1 : ℕ) : ℤ) (h : OvRing W) • fibreGen W (m + 1) := by
        rw [show (1 : YRing W ⧸ IO W ^ (m + 1)) = Ideal.Quotient.mk _ 1 from (map_one _).symm,
          toFibre_tmul, map_one, fibre_tmul, ωinvTriv_θdual, map_one, one_mul]
      rw [hl, hr] at h1
      obtain ⟨c, -, hc⟩ := fibreO_generator W (by omega : 1 ≤ m + 1)
        (zeroSectionHom W u • fibreGen W (m + 1))
      exact (hc _ rfl).trans (hc _ h1).symm
    rw [pairingOf, ← hb, normOf_smul (nODiv W (m + 1)).basis]
    refine Eq.trans (congrArg (fun c => c • normOf (k := k) (B := YRing W ⧸ IO W ^ (m + 1)) (m + 1)
      ((1 : YRing W ⧸ IO W ^ (m + 1)) ⊗ₜ[YRing W] m0 W (m + 1))) (norm_nODiv W (m + 1) u : _)) ?_
    rw [hO]
    rfl

/-- **The gluing forces `lc_n(g_Y) = 1`**: if `resZ g = g_Y · resZ g₂` with `g`, `g₂` monic polar of
orders `n + v₂`, `v₂`. -/
lemma lc_glue {n v₂ : ℕ} {g g₂ : ZRing W} (hg : MonicPolar g (n + v₂)) (hg₂ : MonicPolar g₂ v₂)
    (gY : MtwY W n) (hglue : resZ W g = (gY : OvRing W) * resZ W g₂) :
    lc W n (gY : OvRing W) = 1 := by
  have hF : (gY : OvRing W) ∈ Fil W n := mem_MtwY.mp gY.2
  have h := lc_mul hF hg₂.mem
  rw [← hglue, show (n : ℤ) + (v₂ : ℤ) = ((n + v₂ : ℕ) : ℤ) by push_cast; ring, hg.lc_one,
    hg₂.lc_one, mul_one] at h
  exact h.symm

/-! ### The second slot on `D₊Z` -/

variable (W) in
/-- `ω⁻¹ = Hom(ω, O)` on `D₊Z`, which is `(𝒪(n·O) ⊗ ω⁻¹)|_{D₊Z}` (`𝒪(n·O)|_{D₊Z} = O` via `1_n`). -/
def ωZinv := Module.Dual (ZRing W) (ωZ (W := W))

instance : AddCommGroup (ωZinv W) := inferInstanceAs (AddCommGroup (Module.Dual _ _))
instance : Module (ZRing W) (ωZinv W) := inferInstanceAs (Module (ZRing W) (Module.Dual _ _))

variable (W) in
/-- The dual basis `η_Z^∨` of `ω⁻¹` on `D₊Z`. -/
def ηZd : Basis (Fin 1) (ZRing W) (ωZinv W) := (genBasis (ebZ W) (fbZ W)).dualBasis

variable (W) in
/-- The frame `1_n ⊗ η^∨ = −η_Z^∨` of `ω⁻¹` on `D₊Z`; `η = (−η_Z, η_Y)` (`omega_trivialization`). -/
def τM : ZRing W ≃ₗ[ZRing W] ωZinv W :=
  ((LinearEquiv.funUnique (Fin 1) (ZRing W) (ZRing W)).symm.trans
    (ηZd W).equivFun.symm).trans (LinearEquiv.neg (ZRing W))

lemma τM_one : τM W 1 = -(ηZd W 0) := by
  simp [τM, Basis.equivFun_symm_apply]

/-! ### The comparison `⟨𝒪(n·O), M⟩ ≃ ⟨𝒪(D), M⟩` -/

/-- `(−1)^n` as a unit. -/
def sgnN (n : ℕ) : kˣ := (-1) ^ n

lemma neg_one_pow_shift (n a b : ℕ) : ((-1 : k)) ^ ((n + 2 * a) * (n + 2 * b)) = (-1) ^ n := by
  have e : (n + 2 * a) * (n + 2 * b) = n * n + 2 * (n * b + a * n + 2 * a * b) := by ring
  rw [e, pow_add, pow_mul (-1 : k) 2, neg_one_sq, one_pow, mul_one]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, (h.mul_right n).neg_one_pow]
  · rw [h.neg_one_pow, (h.mul h).neg_one_pow]

/-- **The comparison** `⟨𝒪(n·O), M⟩ ≃ ⟨𝒪(div l), M⟩` for a rational section `l` of `𝒪(n·O)`. On
generators `N_{nO}(e_n ⊗ θ^∨) ↦ (−1)^n ⟨l, 1_n ⊗ η^∨⟩`; `cmpN_symbol` shows it is Deligne's
relation for every test section. -/
def cmpN (l : RSec W) (n : ℕ) : pairingN W n ≃ₗ[k] dLine (ωZinv W) l :=
  ((pairingBasis W n).equiv (dBasis l (τM W)) (Equiv.refl Unit)).trans
    (LinearEquiv.smulOfUnit (sgnN n))

lemma cmpN_gen (l : RSec W) (n : ℕ) :
    cmpN l n (pairingGen W n) = ((-1 : k) ^ n) • dGen l (τM W) := by
  rw [cmpN, LinearEquiv.trans_apply, ← pairingBasis_apply' n (), Basis.equiv_apply,
    Equiv.refl_apply, dBasis_apply]
  refine (rfl : _ = ((sgnN n : kˣ) : k) • dGen l (τM W)).trans ?_
  rw [sgnN, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- **Deligne's relation `⟨l, m⟩ = χ(div m) ⟨1_n, m⟩`** for `χ = l/1_n = f/f₂` and every
rational section `m = (g/g₂)(1_n ⊗ η^∨)` of `𝒪(n·O) ⊗ ω⁻¹` regular near `O`, with value `g_Y` on
`D₊Y`. Here `χ(div m) = [Nm_{V(g)}(f) Nm_{V(g₂)}(f₂)] / [Nm_{V(g)}(f₂) Nm_{V(g₂)}(f)]`; the statement
is cross-multiplied. -/
theorem cmpN_symbol (l : RSec W) {n : ℕ} (hn : l.w = n + l.w₂) {g g₂ : ZRing W} {v₂ : ℕ}
    (hg : MonicPolar g (n + v₂)) (hg₂ : MonicPolar g₂ v₂) (gY : MtwY W n)
    (hglue : resZ W g = (gY : OvRing W) * resZ W g₂) (hu : IsUnit (Nm l.f g₂ * Nm l.f₂ g)) :
    (Nm g l.f * Nm g₂ l.f₂) • cmpN l n (pairingOf (nODiv W n) (gY ⊗ₜ[YRing W] θdual W)) =
      (Nm g l.f₂ * Nm g₂ l.f) • dSym l (τM W) g g₂ hu := by
  rw [pairingOf_nODiv_lc, lc_glue hg hg₂ gY hglue, one_pow, one_smul, cmpN_gen, dSym, smul_smul,
    smul_smul]
  congr 1
  symm
  apply cross_unit1
  rw [hu.unit_spec]
  have hWR := wrr l.hf hg l.hf₂ hg₂
  have hs : ((-1 : k)) ^ ((l.w + l.w₂) * (n + v₂ + v₂)) = (-1) ^ n := by
    rw [hn, show n + l.w₂ + l.w₂ = n + 2 * l.w₂ by ring, show n + v₂ + v₂ = n + 2 * v₂ by ring]
    exact neg_one_pow_shift n _ _
  rw [hs] at hWR
  linear_combination hWR

/-- The monomial `zmon n` (weight `n ≠ 1`, `n ≥ 2`) has a monic polar part of order `n`. -/
lemma monicPolar_zmon {n : ℕ} (hn : 2 ≤ n) : MonicPolar (zmon W n) n :=
  ⟨zmon_Fil W (by omega), lc_zmon W (by omega), hn⟩

/-- **Explicit test sections**: for `n ≥ 2`, `m = (e_n y / y)(1_n ⊗ η^∨)`, i.e. `g = zmon n · y`,
`g₂ = y`, `g_Y = e_n`. -/
theorem cmpN_symbol_zmon (l : RSec W) {n : ℕ} (hn : l.w = n + l.w₂) (h2 : 2 ≤ n)
    (hu : IsUnit (Nm l.f (zmon W 3) * Nm l.f₂ (zmon W n * zmon W 3))) :
    (Nm (zmon W n * zmon W 3) l.f * Nm (zmon W 3) l.f₂) • cmpN l n (pairingGen W n) =
      (Nm (zmon W n * zmon W 3) l.f₂ * Nm (zmon W 3) l.f) •
        dSym l (τM W) (zmon W n * zmon W 3) (zmon W 3) hu := by
  have h := cmpN_symbol l hn ((monicPolar_zmon h2).mul (monicPolar_zmon (by norm_num)))
    (monicPolar_zmon (W := W) (by norm_num : 2 ≤ 3)) (eN W n)
    (by rw [map_mul, resZ_zmon W (by omega)]; rfl) hu
  rwa [show pairingOf (nODiv W n) (eN W n ⊗ₜ[YRing W] θdual W) = pairingGen W n from rfl] at h

/-- **Changing the section** composes the comparison with `dTrans`. -/
theorem cmpN_trans (l l' : RSec W) (n : ℕ) :
    cmpN l' n = (cmpN l n).trans (dTrans l l' (τM W)) :=
  LinearEquiv.toLinearMap_injective <| (pairingBasis W n).ext fun u => by
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, pairingBasis_apply', cmpN_gen,
      map_smul, dTrans_gen]

/-! ### DRR for `L = 𝒪(D)` -/

section DRR

variable (hΔ : W.Δ ∈ nonZeroDivisors k)

lemma congr_refl_tmul {A B C : Type*} [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
    [AddCommMonoid C] [Module k C] (e : B ≃ₗ[k] C) (a : A) (b : B) :
    TensorProduct.congr (LinearEquiv.refl k A) e (a ⊗ₜ b) = a ⊗ₜ e b := by
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply]

lemma congr_refl_trans {A B C D : Type*} [AddCommMonoid A] [Module k A] [AddCommMonoid B]
    [Module k B] [AddCommMonoid C] [Module k C] [AddCommMonoid D] [Module k D] (P : B ≃ₗ[k] C)
    (Q : C ≃ₗ[k] D) :
    TensorProduct.congr (LinearEquiv.refl k A) (P.trans Q) =
      (TensorProduct.congr (LinearEquiv.refl k A) P).trans
        (TensorProduct.congr (LinearEquiv.refl k A) Q) := by
  rw [← TensorProduct.congr_trans, LinearEquiv.refl_trans]

lemma apply_congr_tprod {X A P Q : Type*} [AddCommMonoid X] [Module k X] [AddCommMonoid A]
    [Module k A] [AddCommMonoid P] [Module k P] [AddCommMonoid Q] [Module k Q]
    (Φ : X ≃ₗ[k] A ⊗[k] ⨂[k]^6 P) (C : P ≃ₗ[k] Q) (x : X) (a : A) (p : P)
    (hΦ : Φ x = a ⊗ₜ PiTensorProduct.tprod k fun _ => p) :
    (Φ.trans (TensorProduct.congr (LinearEquiv.refl k A) (PiTensorProduct.congr fun _ => C))) x =
      a ⊗ₜ PiTensorProduct.tprod k fun _ => C p := by
  rw [LinearEquiv.trans_apply, hΦ, congr_refl_tmul, PiTensorProduct.congr_tprod]

lemma trans_congr_trans {X A B C D : Type*} [AddCommMonoid X] [Module k X] [AddCommMonoid A]
    [Module k A] [AddCommMonoid B] [Module k B] [AddCommMonoid C] [Module k C] [AddCommMonoid D]
    [Module k D] (Φ : X ≃ₗ[k] A ⊗[k] B) (P : B ≃ₗ[k] C) (Q : C ≃ₗ[k] D) :
    Φ.trans (TensorProduct.congr (LinearEquiv.refl k A) (P.trans Q)) =
      (Φ.trans (TensorProduct.congr (LinearEquiv.refl k A) P)).trans
        (TensorProduct.congr (LinearEquiv.refl k A) Q) := by
  rw [congr_refl_trans, LinearEquiv.trans_assoc]

/-- **DRR for `L = 𝒪(D)`, `D = div l`**, with the pairing in the general (divisor `D`) model:
`λ(𝒪(D))^{⊗12} ≃ (𝒪(Δ) ⊗ ⟨ω, ω⟩) ⊗ ⟨𝒪(D), 𝒪(D) ⊗ ω⁻¹⟩^{⊗6}`. -/
def drrIsoD (l : RSec W) (n : ℕ) :
    ⨂[k]^12 (lam W n) ≃ₗ[k] (c2Line W ⊗[k] ωωLine W) ⊗[k] ⨂[k]^6 (dLine (ωZinv W) l) :=
  (drrIso hΔ n).trans
    (TensorProduct.congr (LinearEquiv.refl k _) (PiTensorProduct.congr fun _ => cmpN l n))

lemma tprod_neg_one_pow (n : ℕ) {N : Type*} [AddCommMonoid N] [Module k N] (x : N) :
    (PiTensorProduct.tprod k fun _ : Fin 6 => ((-1 : k) ^ n) • x) =
      PiTensorProduct.tprod k fun _ : Fin 6 => x := by
  rw [show (fun _ : Fin 6 => ((-1 : k) ^ n) • x) =
      fun i => (fun _ : Fin 6 => ((-1 : k) ^ n)) i • (fun _ : Fin 6 => x) i from rfl,
    MultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    show n * 6 = 2 * (3 * n) by ring, pow_mul, neg_one_sq, one_pow, one_smul]

/-- **DRR for `L = 𝒪(D)` with the canonical sections**:
`Δ • det(L)^{⊗12} ↦ (c₂-section ⊗ ⟨η, η⟩) ⊗ ⟨l, 1_n ⊗ η^∨⟩^{⊗6}`. -/
theorem drrIsoD_section (l : RSec W) (n : ℕ) :
    drrIsoD hΔ l n (W.Δ • PiTensorProduct.tprod k fun _ => lamGenN W n) =
      (c2Section W ⊗ₜ ωωGen W) ⊗ₜ PiTensorProduct.tprod k fun _ => dGen l (τM W) := by
  refine (apply_congr_tprod (drrIso hΔ n) (cmpN l n) _ _ _ (drrIso_section hΔ n)).trans ?_
  rw [cmpN_gen, tprod_neg_one_pow]

lemma piCongr_trans {N₁ N₂ N₃ : Type*} [AddCommMonoid N₁] [Module k N₁] [AddCommMonoid N₂]
    [Module k N₂] [AddCommMonoid N₃] [Module k N₃] (e₁ : N₁ ≃ₗ[k] N₂) (e₂ : N₂ ≃ₗ[k] N₃) :
    (PiTensorProduct.congr fun _ : Fin 6 => e₁.trans e₂) =
      (PiTensorProduct.congr fun _ => e₁).trans (PiTensorProduct.congr fun _ => e₂) :=
  LinearEquiv.toLinearMap_injective <| PiTensorProduct.ext <| MultilinearMap.ext fun x => by
    simp [PiTensorProduct.congr_tprod]

/-- **Independence of the section**: for another rational section `l'` of the same bundle, the DRR
isomorphism changes by `dTrans l l'` on the pairing factor. -/
theorem drrIsoD_trans (l l' : RSec W) (n : ℕ) :
    drrIsoD hΔ l' n = (drrIsoD hΔ l n).trans (TensorProduct.congr (LinearEquiv.refl k _)
      (PiTensorProduct.congr fun _ => dTrans l l' (τM W))) := by
  have h1 : (PiTensorProduct.congr fun _ : Fin 6 => cmpN l' n) =
      (PiTensorProduct.congr fun _ => cmpN l n).trans
        (PiTensorProduct.congr fun _ => dTrans l l' (τM W)) := by
    exact (congrArg (fun e => PiTensorProduct.congr fun _ : Fin 6 => e) (cmpN_trans l l' n)).trans
      (piCongr_trans _ _)
  exact (congrArg (fun P => (drrIso hΔ n).trans
    (TensorProduct.congr (LinearEquiv.refl k (c2Line W ⊗[k] ωωLine W)) P)) h1).trans
    (trans_congr_trans _ _ _)

end DRR

/-- **DRR for `L = 𝒪(D)` on the universal Weierstrass family over `ℤ[a₁, …, a₆]`**, `D = div l`
for any rational section `l = (f/f₂)·1_n` of `𝒪(n·O)` with divisor away from `O`. -/
theorem universalWeierstrass_drr_divisor (l : RSec Wuniv) (n : ℕ) :
    ∃ Φ : ⨂[RUniv]^12 (lam Wuniv n) ≃ₗ[RUniv]
        (c2Line Wuniv ⊗[RUniv] ωωLine Wuniv) ⊗[RUniv] ⨂[RUniv]^6 (dLine (ωZinv Wuniv) l),
      Φ (Wuniv.Δ • PiTensorProduct.tprod RUniv fun _ => lamGenN Wuniv n) =
        (c2Section Wuniv ⊗ₜ ωωGen Wuniv) ⊗ₜ
          PiTensorProduct.tprod RUniv fun _ => dGen l (τM Wuniv) :=
  ⟨drrIsoD Wuniv_Δ_mem l n, drrIsoD_section Wuniv_Δ_mem l n⟩

end ArithCoh.UniversalWeierstrass
