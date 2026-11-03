import RequestProject.Mumford.UniversalWeierstrass.DRRDivisor

/-!
# Symbols without disjointness: effective divisors, divisors through `O`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §29 and the committed receipt.

**Why not a moving lemma.** Over the universal base `ℤ[a₁, …, a₆]` the units are `±1`. So a
symbol `⟨l, m⟩` with `div l ∩ div m = ∅` needs a norm (a resultant) equal to `±1`, and such pairs
are rare. Instead of moving sections we remove the need for disjointness. In the norm convention,
`⟨𝒪(D), m⟩ = N_D(m)` is an element of `N_D(M)` for **every** section `m`, when `D` is effective.
Weil reciprocity in its non-disjoint form (§23) then gives Deligne's relations for all `m`.

**Effective divisors `D = V(f)`.**
* `effTrans hf hf' τ : N_{V(f)}(M) ≃ N_{V(f')}(M)`, for `f`, `f'` monic polar of the same order.
* `effTrans_symbol`: `Nm_{V(g)}(f') · effTrans(N_{V(f)}(m)) = Nm_{V(g)}(f) · N_{V(f')}(m)` for
  **every** `m = g · τ 1` with `g` monic polar, with no unit hypothesis. This is
  `⟨χ l, m⟩ = χ(div m) ⟨l, m⟩` for `χ = f'/f`, cross-multiplied.
* `effTrans_trans`, `effTrans_refl`: the cocycle condition.

**Rational sections reduce to effective ones.** `dTrans_eq_conj`: the identification `dTrans`
of §24 is conjugation by the effective transports of numerator and denominator,
`φ ↦ effTrans(f, f') ∘ φ ∘ effTrans(f₂', f₂)`. So it is pinned down by `effTrans_symbol`, with no
disjointness.

**A first-slot divisor through `O`: `n·O` against `V(f)`.**
* `effCmp hf : ⟨𝒪(n·O), M⟩ = N_{nO}(M) ≃ N_{V(f)}(M)`, for `f` monic polar of order `n` and
  `M = 𝒪(n·O) ⊗ ω⁻¹`.
* `effCmp_symbol`: `N_{V(f)}(m) = Nm_{V(h)}(f) · effCmp(N_{nO}(m))` for **every** global section
  `m = h · (1_n ⊗ η^∨)` with `h` monic polar of order `n` (`g_Y = resZ h` on `D₊Y`). This is
  `⟨f·1_n, m⟩ = f(div m) ⟨1_n, m⟩`, with no disjointness. The sign `(−1)^n` is the tame symbol
  at `O`.
-/

noncomputable section

open Module TensorProduct

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 4000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] {W : WeierstrassCurve k}
variable {M : Type*} [AddCommGroup M] [Module (ZRing W) M]

/-! ### Effective divisors -/

/-- **The identification `⟨𝒪(V(f)), M⟩ ≃ ⟨𝒪(V(f')), M⟩`** (norm convention). -/
def effTrans {f f' : ZRing W} {w w' : ℕ} (hf : MonicPolar f w) (hf' : MonicPolar f' w')
    (τ : ZRing W ≃ₗ[ZRing W] M) :
    pairing (zeroDivisor hf) M ≃ₗ[k] pairing (zeroDivisor hf') M :=
  (pBasis _ τ).equiv (pBasis _ τ) (Equiv.refl Unit)

lemma effTrans_frame {f f' : ZRing W} {w w' : ℕ} (hf : MonicPolar f w) (hf' : MonicPolar f' w')
    (τ : ZRing W ≃ₗ[ZRing W] M) :
    effTrans hf hf' τ (pairingOf (zeroDivisor hf) (τ 1)) = pairingOf (zeroDivisor hf') (τ 1) := by
  rw [← pBasis_apply _ τ (), effTrans, Basis.equiv_apply, pBasis_apply]

/-- **Deligne's relation for effective divisors, for every `m`**: no disjointness. -/
theorem effTrans_symbol {f f' : ZRing W} {w : ℕ} (hf : MonicPolar f w) (hf' : MonicPolar f' w)
    (τ : ZRing W ≃ₗ[ZRing W] M) {g : ZRing W} {v : ℕ} (hg : MonicPolar g v) :
    Nm g f' • effTrans hf hf' τ (pairingOf (zeroDivisor hf) (τ g)) =
      Nm g f • pairingOf (zeroDivisor hf') (τ g) := by
  rw [pairingOf_zd hf τ g, pairingOf_zd hf' τ g, map_smul, effTrans_frame, smul_smul, smul_smul,
    wr hf hg, wr hf' hg]
  congr 1
  ring

theorem effTrans_trans {f f' f'' : ZRing W} {w w' w'' : ℕ} (hf : MonicPolar f w)
    (hf' : MonicPolar f' w') (hf'' : MonicPolar f'' w'') (τ : ZRing W ≃ₗ[ZRing W] M) :
    (effTrans hf hf' τ).trans (effTrans hf' hf'' τ) = effTrans hf hf'' τ :=
  LinearEquiv.toLinearMap_injective <| (pBasis _ τ).ext fun u => by
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, pBasis_apply, effTrans_frame]

theorem effTrans_refl {f : ZRing W} {w : ℕ} (hf : MonicPolar f w) (τ : ZRing W ≃ₗ[ZRing W] M) :
    effTrans hf hf τ = LinearEquiv.refl k _ :=
  LinearEquiv.toLinearMap_injective <| (pBasis _ τ).ext fun u => by
    simp only [LinearEquiv.coe_coe, pBasis_apply, effTrans_frame, LinearEquiv.refl_apply]

/-! ### Rational sections reduce to effective ones -/

/-- **`dTrans` is conjugation by the effective transports**: it is determined by
`effTrans_symbol`, which needs no disjointness. -/
theorem dTrans_eq_conj (l l' : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) (φ : dLine M l) :
    dTrans l l' τ φ =
      (effTrans l.hf l'.hf τ).toLinearMap ∘ₗ φ ∘ₗ (effTrans l'.hf₂ l.hf₂ τ).toLinearMap := by
  have hφ := hom_eq_smul_homGen (pBasis (zeroDivisor l.hf₂) τ) (pBasis (zeroDivisor l.hf) τ) φ
  rw [show homGen (pBasis (zeroDivisor l.hf₂) τ) (pBasis (zeroDivisor l.hf) τ) = dGen l τ
    from rfl] at hφ
  rw [hφ, map_smul, dTrans_gen]
  refine (pBasis (zeroDivisor l'.hf₂) τ).ext fun u => ?_
  simp only [LinearMap.smul_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    pBasis_apply, effTrans_frame, dGen_frame, map_smul]

/-! ### `n·O` against `V(f)` -/

/-- **The comparison `⟨𝒪(n·O), M⟩ ≃ ⟨𝒪(V(f)), M⟩`** for `f` monic polar of order `n` and
`M = 𝒪(n·O) ⊗ ω⁻¹` (frames `e_n ⊗ θ^∨` on `D₊Y`, `1_n ⊗ η^∨ = τM 1` on `D₊Z`). -/
def effCmp {f : ZRing W} {n : ℕ} (hf : MonicPolar f n) :
    pairingN W n ≃ₗ[k] pairing (zeroDivisor hf) (ωZinv W) :=
  ((pairingBasis W n).equiv (pBasis _ (τM W)) (Equiv.refl Unit)).trans
    (LinearEquiv.smulOfUnit (sgnN n))

lemma effCmp_gen {f : ZRing W} {n : ℕ} (hf : MonicPolar f n) :
    effCmp hf (pairingGen W n) = ((-1 : k) ^ n) • pairingOf (zeroDivisor hf) (τM W 1) := by
  rw [effCmp, LinearEquiv.trans_apply, ← pairingBasis_apply' n (), Basis.equiv_apply,
    Equiv.refl_apply, pBasis_apply]
  refine (rfl : _ = ((sgnN n : kˣ) : k) • pairingOf (zeroDivisor hf) (τM W 1)).trans ?_
  rw [sgnN, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- **Deligne's relation through `O`, for every global section, with no disjointness**:
`N_{V(f)}(m) = Nm_{V(h)}(f) · effCmp(N_{nO}(m))` for `m = h · (1_n ⊗ η^∨)`, `h` monic polar of
order `n`, whose value on `D₊Y` is `g_Y = resZ h`. -/
theorem effCmp_symbol {f : ZRing W} {n : ℕ} (hf : MonicPolar f n) {h : ZRing W}
    (hh : MonicPolar h n) (gY : MtwY W n) (hglue : resZ W h = (gY : OvRing W)) :
    pairingOf (zeroDivisor hf) (τM W h) =
      Nm h f • effCmp hf (pairingOf (nODiv W n) (gY ⊗ₜ[YRing W] θdual W)) := by
  have hlc : lc W n (gY : OvRing W) = 1 := by rw [← hglue]; exact hh.lc_one
  rw [pairingOf_nODiv_lc, hlc, one_pow, one_smul, effCmp_gen, pairingOf_zd hf (τM W) h, smul_smul,
    wr hf hh]
  congr 1
  rcases Nat.even_or_odd n with he | ho
  · rw [(he.mul_right n).neg_one_pow, he.neg_one_pow]; ring
  · rw [(ho.mul ho).neg_one_pow, ho.neg_one_pow]; ring

end ArithCoh.UniversalWeierstrass
