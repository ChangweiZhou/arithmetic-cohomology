import RequestProject.Mumford.UniversalWeierstrass.WeilReciprocity
import RequestProject.Mumford.UniversalWeierstrass.DRRIso
import RequestProject.Infrastructure.HomLine

/-!
# The Deligne pairing with an arbitrary first slot, from Deligne symbols

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §24 and the committed receipt.

**Rational sections.** For `f`, `f₂ ∈ O(D₊Z)` with monic polar parts of orders `w`, `w₂` at `O`
(`MonicPolar`), the formal quotient `l = (f/f₂) · 1_a` is a rational section of `𝒪(a·O)`,
`a = w − w₂`, whose divisor `div l = V(f) − V(f₂)` does not meet `O` (`RSec`). Every bundle
`𝒪(a·O)`, `a ∈ ℤ`, has such sections. Two of them, of the same bundle, differ by the rational
function `χ = l'/l` of degree zero at `O`, normalised there: `χ(O) = 1`, because all leading
coefficients are one.

**The pairing line.** For the second slot we only need the bundle `M` near `div l ⊂ D₊Z`: an
`O(D₊Z)`-module `M` with a frame `τ : O(D₊Z) ≃ M` (for example `1_b` for `𝒪(b·O)`, or `η` for
`ω`). In the norm convention

  `⟨𝒪(div l), M⟩ := N_{V(f)}(M) ⊗ N_{V(f₂)}(M)^{−1} = Hom(N_{V(f₂)}(M), N_{V(f)}(M))` (`dLine`).

`pairing_rankOne`: each `N_{V(f)}(M)` is free of rank one on `N_{V(f)}(τ 1)`. So `dLine l M` is
free of rank one on `dGen l τ : N_{V(f₂)}(τ 1) ↦ N_{V(f)}(τ 1)`.

**Deligne symbols.** For the rational section `m = (g/g₂) · τ 1` of `M`, with `div m` disjoint from
the poles of `l` (`IsUnit (Nm f g₂ · Nm f₂ g)`), the symbol `⟨l, m⟩ = N_{div l}(m)` is `dSym`.
`dSym_spec` and `dSym_unique`: it is the unique element sending `N_{V(f₂)}(m)` to `N_{V(f)}(m)`.
Here `Nm a b = Nm_{V(a)/S}(b)`.

**Independence of the sections (Weil reciprocity).** For two rational sections `l`, `l'` of the
same bundle, `dTrans l l'` is the identification `⟨𝒪(div l), M⟩ ≃ ⟨𝒪(div l'), M⟩`.
`dTrans_symbol`: it is Deligne's relation `⟨χ l, m⟩ = χ(div m) ⟨l, m⟩` for **every** admissible
`m`, with `χ(div m) = Nm_{V(g)}(χ)/Nm_{V(g₂)}(χ)`. That the relation does not depend on `m` is
Weil reciprocity (`weil_reciprocity`). `dTrans_trans`, `dTrans_refl`: cocycle condition.

**Bilinearity.** First slot: `normMulEquiv` with `normMulEquiv_pairingOf`,
`N_{V(ff')}(m) ↦ N_{V(f)}(m) ⊗ N_{V(f')}(m)` for every `m` (this is `norm_mul_divisor`), and
`dMul_symbol`: `⟨l l', m⟩ ↦ ⟨l, m⟩ ⊗ ⟨l', m⟩`. Second slot: `normTensorEquiv` with
`normTensorEquiv_pairingOf`, `N_D(m₁ ⊗ m₂) ↦ N_D(m₁) ⊗ N_D(m₂)`, and `dTensor_symbol`.

**Symmetry.** `dSymm l m : ⟨𝒪(div l), 𝒪(b·O)⟩ ≃ ⟨𝒪(div m), 𝒪(a·O)⟩`, and `dSymm_symbol`:
`⟨l, m⟩ ↦ ⟨m, l⟩` for disjoint `l`, `m` (rational Weil reciprocity). On the frame symbols
`⟨l, 1_b⟩ ↦ (−1)^{ab} ⟨m, 1_a⟩`: the tame symbol at `O`. `dSymm_symm`: it is an involution.

**`⟨ω, ω⟩`.** `ω|_{D₊Z}` has the frame `η_Z`. For a rational section `l` of `ω` of degree zero
(`w = w₂`), `ωωAgree l : ⟨𝒪(div l), ω⟩ ≃ ⟨ω, ω⟩_η = N_∅(ω|_∅)` (`ωωLine`, `DRRIso.lean`).
`ωωAgree_symbol`: `⟨l, m⟩ ↦ χ(div m) · ⟨η, m⟩`, with `⟨η, m⟩ = ⟨η, η⟩ = ωωGen` for every `m`
(`pairingOf_empty`).
-/

noncomputable section

open Module TensorProduct

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

/-! ### Norm lines of a rank-one module -/

section RankOne

variable {k : Type*} [CommRing k] [Nontrivial k] {R : Type*} [CommRing R] [Algebra k R]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- **`N_D(M)` is free of rank one on `N_D(τ 1)`** for a frame `τ : R ≃ M`. -/
theorem pairing_rankOne (D : FiniteDivisor (k := k) R) (τ : R ≃ₗ[R] M) (φ : pairing D M) :
    ∃! c : k, φ = c • pairingOf D (τ 1) := by
  refine normOf_generator D.basis _ ?_ φ
  have h : ⇑(mulBy (k := k) (B := R ⧸ D.J) ((1 : R ⧸ D.J) ⊗ₜ[R] τ 1)) =
      ⇑((TensorProduct.rid R (R ⧸ D.J)).symm.trans
        (TensorProduct.congr (LinearEquiv.refl R (R ⧸ D.J)) τ)) := by
    funext b
    rw [mulBy_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp
  rw [h]
  exact LinearEquiv.bijective _

/-- The basis `N_D(τ 1)` of `N_D(M)`. -/
def pBasis (D : FiniteDivisor (k := k) R) (τ : R ≃ₗ[R] M) : Basis Unit k (pairing D M) :=
  basisOfUnique (pairingOf D (τ 1)) (pairing_rankOne D τ)

lemma pBasis_apply (D : FiniteDivisor (k := k) R) (τ : R ≃ₗ[R] M) (u : Unit) :
    pBasis D τ u = pairingOf D (τ 1) := basisOfUnique_apply _ _ u

lemma tau_eq_smul (τ : R ≃ₗ[R] M) (g : R) : τ g = g • τ 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

lemma pairingOf_tau (D : FiniteDivisor (k := k) R) (τ : R ≃ₗ[R] M) (g : R) :
    pairingOf D (τ g) = Algebra.norm k (Ideal.Quotient.mk D.J g) • pairingOf D (τ 1) := by
  rw [tau_eq_smul τ g, pairingOf_smul]

lemma pairingOf_tau' (D : FiniteDivisor (k := k) R) {N : Type*} [AddCommGroup N] [Module R N]
    (σ : R ≃ₗ[R] N) (g : R) :
    pairingOf D (σ g) = Algebra.norm k (Ideal.Quotient.mk D.J g) • pBasis D σ () := by
  rw [pBasis_apply]; exact pairingOf_tau D σ g

/-- **Second-slot bilinearity of the norm**: `N_D(M₁ ⊗ M₂) ≃ N_D(M₁) ⊗ N_D(M₂)`. -/
def normTensorEquiv (D : FiniteDivisor (k := k) R) {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (τ₁ : R ≃ₗ[R] M₁) (τ₂ : R ≃ₗ[R] M₂) :
    pairing D (M₁ ⊗[R] M₂) ≃ₗ[k] pairing D M₁ ⊗[k] pairing D M₂ :=
  (pBasis D ((TensorProduct.lid R R).symm.trans (TensorProduct.congr τ₁ τ₂))).equiv
    ((pBasis D τ₁).tensorProduct (pBasis D τ₂)) (Equiv.prodUnique Unit Unit).symm

/-- **`N_D(m₁ ⊗ m₂) ↦ N_D(m₁) ⊗ N_D(m₂)` for all `m₁`, `m₂`.** In particular the isomorphism does
not depend on the frames. -/
theorem normTensorEquiv_pairingOf (D : FiniteDivisor (k := k) R) {M₁ M₂ : Type*} [AddCommGroup M₁]
    [Module R M₁] [AddCommGroup M₂] [Module R M₂] (τ₁ : R ≃ₗ[R] M₁) (τ₂ : R ≃ₗ[R] M₂)
    (m₁ : M₁) (m₂ : M₂) :
    normTensorEquiv D τ₁ τ₂ (pairingOf D (m₁ ⊗ₜ[R] m₂)) = pairingOf D m₁ ⊗ₜ pairingOf D m₂ := by
  set τ := (TensorProduct.lid R R).symm.trans (TensorProduct.congr τ₁ τ₂)
  obtain ⟨g₁, rfl⟩ := τ₁.surjective m₁
  obtain ⟨g₂, rfl⟩ := τ₂.surjective m₂
  have hτ : τ₁ g₁ ⊗ₜ[R] τ₂ g₂ = τ (g₁ * g₂) := by
    rw [tau_eq_smul τ, tau_eq_smul τ₁, tau_eq_smul τ₂, TensorProduct.smul_tmul_smul]
    simp [τ]
  rw [hτ, pairingOf_tau' D τ, pairingOf_tau' D τ₁, pairingOf_tau' D τ₂, map_smul, normTensorEquiv, Basis.equiv_apply,
    Basis.tensorProduct_apply, TensorProduct.smul_tmul_smul, map_mul, map_mul]

end RankOne

variable {k : Type*} [CommRing k] [Nontrivial k] {W : WeierstrassCurve k}

/-- `Nm a b = Nm_{V(a)/S}(b)`, the norm of `b` along the zero divisor of `a`. -/
abbrev Nm (a b : ZRing W) : k := Algebra.norm k (Ideal.Quotient.mk (Ideal.span {a}) b)

lemma Nm_mul_right (a b c : ZRing W) : Nm a (b * c) = Nm a b * Nm a c := by
  simp only [Nm, map_mul]

lemma Nm_one (a : ZRing W) : Nm a 1 = (1 : k) := by simp only [Nm, map_one]

/-- The norm along `V(f f')` is the product (`norm_mul_divisor`). -/
lemma Nm_mul_left {f f' : ZRing W} {w w' : ℕ} (hf : MonicPolar f w) (hf' : MonicPolar f' w')
    (g : ZRing W) : Nm (f * f') g = Nm f g * Nm f' g := norm_mul_divisor hf hf' g

/-- Rational Weil reciprocity in the notation `Nm`. -/
lemma wrr {f g f₂ g₂ : ZRing W} {w v w₂ v₂ : ℕ} (hf : MonicPolar f w) (hg : MonicPolar g v)
    (hf₂ : MonicPolar f₂ w₂) (hg₂ : MonicPolar g₂ v₂) :
    Nm f g * Nm f₂ g₂ * Nm g f₂ * Nm g₂ f =
      (-1) ^ ((w + w₂) * (v + v₂)) * (Nm g f * Nm g₂ f₂ * Nm f g₂ * Nm f₂ g) :=
  weil_reciprocity_rational hf hg hf₂ hg₂

/-- Weil reciprocity in the notation `Nm`. -/
lemma wr {f g : ZRing W} {w v : ℕ} (hf : MonicPolar f w) (hg : MonicPolar g v) :
    Nm f g = (-1) ^ (w * v) * Nm g f := weil_reciprocity hf hg

/-- `x u⁻¹ = y u'⁻¹`, cross-multiplied. -/
lemma cross_units {a b P P' : k} (u u' : kˣ) (h : a * P * u' = b * P' * u) :
    a * (↑u⁻¹ * P) = b * (↑u'⁻¹ * P') := by
  apply (u * u').isUnit.mul_left_cancel
  calc ((u * u' : kˣ) : k) * (a * (↑u⁻¹ * P)) = (a * P * u') * (↑u * ↑u⁻¹) := by push_cast; ring
    _ = a * P * u' := by rw [Units.mul_inv, mul_one]
    _ = b * P' * u := h
    _ = (b * P' * u) * (↑u' * ↑u'⁻¹) := by rw [Units.mul_inv, mul_one]
    _ = ((u * u' : kˣ) : k) * (b * (↑u'⁻¹ * P')) := by push_cast; ring

/-- `x u⁻¹ = y`, cross-multiplied. -/
lemma cross_unit1 {a b P : k} (u : kˣ) (h : a * P = b * u) : a * (↑u⁻¹ * P) = b := by
  calc a * (↑u⁻¹ * P) = (a * P) * ↑u⁻¹ := by ring
    _ = b * (↑u * ↑u⁻¹) := by rw [h]; ring
    _ = b := by rw [Units.mul_inv, mul_one]

/-! ### Rational sections with divisor away from `O` -/

variable (W) in
/-- **A rational section `l = (f/f₂) · 1` of `𝒪((w − w₂)·O)`** with `div l = V(f) − V(f₂)`. -/
structure RSec where
  /-- The numerator. -/
  f : ZRing W
  /-- The denominator. -/
  f₂ : ZRing W
  /-- The pole order of `f` at `O`. -/
  w : ℕ
  /-- The pole order of `f₂` at `O`. -/
  w₂ : ℕ
  hf : MonicPolar f w
  hf₂ : MonicPolar f₂ w₂

namespace RSec

/-- The degree `a` of the bundle `𝒪(a·O)` of which `l` is a rational section. -/
def deg (l : RSec W) : ℤ := (l.w : ℤ) - l.w₂

/-- The product of rational sections, a rational section of the tensor product. -/
def mul (l l' : RSec W) : RSec W :=
  ⟨l.f * l'.f, l.f₂ * l'.f₂, l.w + l'.w, l.w₂ + l'.w₂, l.hf.mul l'.hf, l.hf₂.mul l'.hf₂⟩

lemma deg_mul (l l' : RSec W) : (l.mul l').deg = l.deg + l'.deg := by
  simp only [deg, mul]; push_cast; ring

end RSec

variable {M : Type*} [AddCommGroup M] [Module (ZRing W) M] {f f' : ZRing W} {w w' : ℕ}

lemma pairingOf_zd (hf : MonicPolar f w) (τ : ZRing W ≃ₗ[ZRing W] M) (g : ZRing W) :
    pairingOf (zeroDivisor hf) (τ g) = Nm f g • pairingOf (zeroDivisor hf) (τ 1) :=
  pairingOf_tau _ τ g

variable (M) in
/-- **`⟨𝒪(div l), M⟩ = N_{V(f)}(M) ⊗ N_{V(f₂)}(M)^{−1}`**, as `Hom(N_{V(f₂)}(M), N_{V(f)}(M))`. -/
abbrev dLine (l : RSec W) := pairing (zeroDivisor l.hf₂) M →ₗ[k] pairing (zeroDivisor l.hf) M

/-- The frame symbol `⟨l, τ 1⟩ : N_{V(f₂)}(τ 1) ↦ N_{V(f)}(τ 1)`. -/
def dGen (l : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) : dLine M l :=
  homGen (pBasis (zeroDivisor l.hf₂) τ) (pBasis (zeroDivisor l.hf) τ)

/-- `⟨𝒪(div l), M⟩` is free of rank one on `dGen l τ`. -/
def dBasis (l : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) : Basis Unit k (dLine M l) :=
  homBasis (pBasis (zeroDivisor l.hf₂) τ) (pBasis (zeroDivisor l.hf) τ)

lemma dBasis_apply (l : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) (u : Unit) :
    dBasis l τ u = dGen l τ := homBasis_apply _ _ u

lemma dGen_frame (l : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) :
    dGen l τ (pairingOf (zeroDivisor l.hf₂) (τ 1)) = pairingOf (zeroDivisor l.hf) (τ 1) := by
  rw [← pBasis_apply _ τ (), dGen, homGen_basis, pBasis_apply]

lemma dGen_apply (l : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) (g : ZRing W) :
    dGen l τ (pairingOf (zeroDivisor l.hf₂) (τ g)) =
      Nm l.f₂ g • pairingOf (zeroDivisor l.hf) (τ 1) := by
  rw [pairingOf_zd l.hf₂ τ g, map_smul, dGen_frame]

lemma smul_dGen_inj (l : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) {c c' : k}
    (h : c • dGen l τ = c' • dGen l τ) : c = c' := by
  rw [← dBasis_apply l τ ()] at h
  exact smul_basis_inj _ h

/-! ### Deligne symbols -/

/-- **The Deligne symbol `⟨l, m⟩ = N_{div l}(m)`** for the rational section `m = (g/g₂) · τ 1`,
when `div m` misses the poles of `l` and `m` is invertible near `div l`:
`⟨l, m⟩ = m(div l) · ⟨l, τ 1⟩`, `m(div l) = Nm f g · Nm f₂ g₂ / (Nm f g₂ · Nm f₂ g)`. -/
def dSym (l : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) (g g₂ : ZRing W)
    (hu : IsUnit (Nm l.f g₂ * Nm l.f₂ g)) : dLine M l :=
  ((↑hu.unit⁻¹ : k) * (Nm l.f g * Nm l.f₂ g₂)) • dGen l τ

/-- **The symbol is `N_{V(f)}(m) ⊗ N_{V(f₂)}(m)^{−1}`**: it sends `N_{V(f₂)}(m)` to `N_{V(f)}(m)`
for `m = (g/g₂) τ 1` (cross-multiplied by `Nm_{V(f)}(g₂)` and `Nm_{V(f₂)}(g₂)`). -/
theorem dSym_spec (l : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) (g g₂ : ZRing W)
    (hu : IsUnit (Nm l.f g₂ * Nm l.f₂ g)) :
    Nm l.f g₂ • dSym l τ g g₂ hu (pairingOf (zeroDivisor l.hf₂) (τ g)) =
      Nm l.f₂ g₂ • pairingOf (zeroDivisor l.hf) (τ g) := by
  rw [dSym, LinearMap.smul_apply, dGen_apply, pairingOf_zd l.hf τ g, smul_smul, smul_smul,
    smul_smul]
  congr 1
  have h := hu.unit_spec
  calc Nm l.f g₂ * ((↑hu.unit⁻¹ : k) * (Nm l.f g * Nm l.f₂ g₂)) * Nm l.f₂ g
      = (Nm l.f g * Nm l.f₂ g₂) * ((hu.unit : k) * ↑hu.unit⁻¹) := by rw [h]; ring
    _ = Nm l.f₂ g₂ * Nm l.f g := by rw [Units.mul_inv]; ring

/-- **Uniqueness**: an element with the property of `dSym_spec` is the symbol. -/
theorem dSym_unique (l : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) (g g₂ : ZRing W)
    (hu : IsUnit (Nm l.f g₂ * Nm l.f₂ g)) (φ : dLine M l)
    (hφ : Nm l.f g₂ • φ (pairingOf (zeroDivisor l.hf₂) (τ g)) =
      Nm l.f₂ g₂ • pairingOf (zeroDivisor l.hf) (τ g)) : φ = dSym l τ g g₂ hu := by
  set B := pBasis (zeroDivisor l.hf) τ
  have hφ' := hom_eq_smul_homGen (pBasis (zeroDivisor l.hf₂) τ) B φ
  set c := B.repr (φ (pBasis (zeroDivisor l.hf₂) τ ())) ()
  rw [show homGen (pBasis (zeroDivisor l.hf₂) τ) B = dGen l τ from rfl] at hφ'
  rw [hφ', dSym]
  congr 1
  have h1 := hφ
  rw [hφ', LinearMap.smul_apply, dGen_apply, pairingOf_zd l.hf τ g, smul_smul, smul_smul,
    smul_smul, ← pBasis_apply _ τ ()] at h1
  have h2 := smul_basis_inj B h1
  have h := hu.unit_spec
  calc c = c * ((hu.unit : k) * ↑hu.unit⁻¹) := by rw [Units.mul_inv, mul_one]
    _ = ↑hu.unit⁻¹ * (Nm l.f g₂ * (c * Nm l.f₂ g)) := by rw [h]; ring
    _ = ↑hu.unit⁻¹ * (Nm l.f g * Nm l.f₂ g₂) := by
      rw [show Nm l.f g₂ * (c * Nm l.f₂ g) = Nm l.f g₂ * c * Nm l.f₂ g by ring, h2]; ring

/-! ### Independence of the first-slot section -/

/-- **The identification `⟨𝒪(div l), M⟩ ≃ ⟨𝒪(div l'), M⟩`** for two rational sections of the same
bundle. -/
def dTrans (l l' : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) : dLine M l ≃ₗ[k] dLine M l' :=
  (dBasis l τ).equiv (dBasis l' τ) (Equiv.refl Unit)

lemma dTrans_gen (l l' : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) :
    dTrans l l' τ (dGen l τ) = dGen l' τ := by
  rw [← dBasis_apply l τ (), dTrans, Basis.equiv_apply, Equiv.refl_apply, dBasis_apply]

/-- Cocycle condition. -/
theorem dTrans_trans (l l' l'' : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) :
    (dTrans l l' τ).trans (dTrans l' l'' τ) = dTrans l l'' τ :=
  LinearEquiv.toLinearMap_injective <| (dBasis l τ).ext fun u => by
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, dBasis_apply, dTrans_gen]

theorem dTrans_refl (l : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) :
    dTrans l l τ = LinearEquiv.refl k _ :=
  LinearEquiv.toLinearMap_injective <| (dBasis l τ).ext fun u => by
    simp only [LinearEquiv.coe_coe, dBasis_apply, dTrans_gen, LinearEquiv.refl_apply]

/-- `Nm_{V(f)}(c) = c^w` for a constant `c`. -/
lemma norm_zd_algebraMap (hf : MonicPolar f w) (c : k) :
    Algebra.norm k (Ideal.Quotient.mk (zeroDivisor hf).J (algebraMap k (ZRing W) c)) = c ^ w := by
  have := Algebra.norm_algebraMap_of_basis (zeroDivisor hf).basis c
  rw [Fintype.card_fin] at this
  exact this

/-- Rescaling the frame by a constant `c` rescales the frame symbol by `c^{deg l}`. -/
lemma dGen_frame_change (l : RSec W) (τ τ' : ZRing W ≃ₗ[ZRing W] M) (c : k)
    (hc : τ' 1 = algebraMap k (ZRing W) c • τ 1) :
    c ^ l.w₂ • dGen l τ' = c ^ l.w • dGen l τ := by
  apply (pBasis (zeroDivisor l.hf₂) τ').ext
  intro u
  simp only [LinearMap.smul_apply, pBasis_apply, dGen_frame]
  rw [hc, pairingOf_smul, pairingOf_smul, map_smul, dGen_frame, smul_smul, smul_smul,
    norm_zd_algebraMap, norm_zd_algebraMap, mul_comm]

/-- **The identification does not depend on the frame** (up to constants): frames differing by a
unit `c` of the base give the same `dTrans`. -/
theorem dTrans_frame (l l' : RSec W) (hdeg : l.deg = l'.deg) (τ τ' : ZRing W ≃ₗ[ZRing W] M)
    (c : kˣ) (hc : τ' 1 = algebraMap k (ZRing W) c • τ 1) : dTrans l l' τ' = dTrans l l' τ := by
  have hS : l.w + l'.w₂ = l'.w + l.w₂ := by simp only [RSec.deg] at hdeg; omega
  apply LinearEquiv.toLinearMap_injective
  apply (dBasis l τ).ext
  intro u
  simp only [LinearEquiv.coe_coe, dBasis_apply, dTrans_gen]
  have h1 := dGen_frame_change l τ τ' c hc
  have h2 := dGen_frame_change l' τ τ' c hc
  have hcu : IsUnit ((c : k) ^ l.w * (c : k) ^ l'.w₂) := (c.isUnit.pow _).mul (c.isUnit.pow _)
  rw [← smul_left_cancel_iff hcu.unit, Units.smul_def, Units.smul_def, IsUnit.unit_spec]
  calc ((c : k) ^ l.w * (c : k) ^ l'.w₂) • dTrans l l' τ' (dGen l τ)
      = (c : k) ^ l'.w₂ • dTrans l l' τ' ((c : k) ^ l.w • dGen l τ) := by
        rw [map_smul, smul_smul, mul_comm]
    _ = (c : k) ^ l'.w₂ • dTrans l l' τ' ((c : k) ^ l.w₂ • dGen l τ') := by rw [h1]
    _ = (c : k) ^ l.w₂ • ((c : k) ^ l'.w₂ • dGen l' τ') := by
        rw [map_smul, dTrans_gen, smul_smul, smul_smul, mul_comm]
    _ = ((c : k) ^ l.w * (c : k) ^ l'.w₂) • dGen l' τ := by
        rw [h2, smul_smul, ← pow_add, ← pow_add, add_comm l.w₂, ← hS, pow_add]

/-- The sign identity behind `dTrans_symbol`. -/
lemma sign_trans {w w₂ w' w₂' v v₂ : ℕ} (hS : w + w₂' = w' + w₂) :
    ((-1 : k) ^ (w * v) * (-1) ^ (w₂ * v₂) * (-1) ^ (w' * v₂) * (-1) ^ (w₂' * v)) =
      (-1) ^ (w' * v) * (-1) ^ (w₂' * v₂) * (-1) ^ (w * v₂) * (-1) ^ (w₂ * v) := by
  simp only [← pow_add]
  congr 1
  have h1 : (w + w₂') * v = (w' + w₂) * v := by rw [hS]
  have h2 : (w₂ + w') * v₂ = (w₂' + w) * v₂ := by
    rw [show w₂ + w' = w' + w₂ by ring, ← hS]; ring_nf
  nlinarith [h1, h2]

/-- **Deligne's relation `⟨χ l, m⟩ = χ(div m) ⟨l, m⟩` for every admissible `m`.**
Here `l' = χ l`, so `χ = (f' f₂)/(f f₂')`, and `m = (g/g₂) τ 1` with `div m = V(g) − V(g₂)` away
from `O`; `χ(div m) = [Nm_{V(g)}(f' f₂) Nm_{V(g₂)}(f f₂')] / [Nm_{V(g)}(f f₂') Nm_{V(g₂)}(f' f₂)]`.
(The parts of `div m` at `O` contribute `χ(O) = 1`.) The statement is cross-multiplied. It holds
for all `m` because of Weil reciprocity. -/
theorem dTrans_symbol (l l' : RSec W) (hdeg : l.deg = l'.deg) (τ : ZRing W ≃ₗ[ZRing W] M)
    {g g₂ : ZRing W} {v v₂ : ℕ} (hg : MonicPolar g v) (hg₂ : MonicPolar g₂ v₂)
    (hu : IsUnit (Nm l.f g₂ * Nm l.f₂ g)) (hu' : IsUnit (Nm l'.f g₂ * Nm l'.f₂ g)) :
    (Nm g (l'.f * l.f₂) * Nm g₂ (l.f * l'.f₂)) • dTrans l l' τ (dSym l τ g g₂ hu) =
      (Nm g (l.f * l'.f₂) * Nm g₂ (l'.f * l.f₂)) • dSym l' τ g g₂ hu' := by
  have hS : l.w + l'.w₂ = l'.w + l.w₂ := by simp only [RSec.deg] at hdeg; omega
  rw [dSym, dSym, map_smul, dTrans_gen, smul_smul, smul_smul]
  congr 1
  apply cross_units
  rw [hu.unit_spec, hu'.unit_spec]
  simp only [Nm_mul_right]
  rw [wr l.hf hg, wr l.hf₂ hg₂, wr l'.hf hg₂, wr l'.hf₂ hg, wr l'.hf hg, wr l'.hf₂ hg₂,
    wr l.hf hg₂, wr l.hf₂ hg]
  linear_combination (Nm g l'.f * Nm g l.f₂ * Nm g₂ l.f * Nm g₂ l'.f₂ * Nm g l.f * Nm g₂ l.f₂ *
    Nm g₂ l'.f * Nm g l'.f₂) * sign_trans (k := k) (v := v) (v₂ := v₂) hS

/-! ### Bilinearity -/

/-- **First-slot bilinearity of the norm**: `N_{V(ff')}(M) ≃ N_{V(f)}(M) ⊗ N_{V(f')}(M)`. -/
def normMulEquiv (hf : MonicPolar f w) (hf' : MonicPolar f' w') (τ : ZRing W ≃ₗ[ZRing W] M) :
    pairing (zeroDivisor (hf.mul hf')) M ≃ₗ[k]
      pairing (zeroDivisor hf) M ⊗[k] pairing (zeroDivisor hf') M :=
  (pBasis _ τ).equiv ((pBasis _ τ).tensorProduct (pBasis _ τ)) (Equiv.prodUnique Unit Unit).symm

/-- **`N_{V(ff')}(m) ↦ N_{V(f)}(m) ⊗ N_{V(f')}(m)` for every `m`**, so the isomorphism does not
depend on the frame. This is `norm_mul_divisor`. -/
theorem normMulEquiv_pairingOf (hf : MonicPolar f w) (hf' : MonicPolar f' w')
    (τ : ZRing W ≃ₗ[ZRing W] M) (m : M) :
    normMulEquiv hf hf' τ (pairingOf (zeroDivisor (hf.mul hf')) m) =
      pairingOf (zeroDivisor hf) m ⊗ₜ pairingOf (zeroDivisor hf') m := by
  obtain ⟨g, rfl⟩ := τ.surjective m
  rw [pairingOf_tau' _ τ, pairingOf_tau' _ τ, pairingOf_tau' _ τ, map_smul, normMulEquiv,
    Basis.equiv_apply, Basis.tensorProduct_apply, TensorProduct.smul_tmul_smul]
  congr 1
  exact norm_mul_divisor hf hf' g

/-- **`⟨𝒪(div l + div l'), M⟩ ≃ ⟨𝒪(div l), M⟩ ⊗ ⟨𝒪(div l'), M⟩`.** -/
def dMul (l l' : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) :
    dLine M (l.mul l') ≃ₗ[k] dLine M l ⊗[k] dLine M l' :=
  (dBasis (l.mul l') τ).equiv ((dBasis l τ).tensorProduct (dBasis l' τ))
    (Equiv.prodUnique Unit Unit).symm

lemma dMul_gen (l l' : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) :
    dMul l l' τ (dGen (l.mul l') τ) = dGen l τ ⊗ₜ dGen l' τ := by
  rw [← dBasis_apply (l.mul l') τ (), dMul, Basis.equiv_apply, Basis.tensorProduct_apply,
    dBasis_apply, dBasis_apply]

/-- **First-slot bilinearity on symbols**: `⟨l l', m⟩ ↦ ⟨l, m⟩ ⊗ ⟨l', m⟩`. -/
theorem dMul_symbol (l l' : RSec W) (τ : ZRing W ≃ₗ[ZRing W] M) (g g₂ : ZRing W)
    (hu : IsUnit (Nm (l.mul l').f g₂ * Nm (l.mul l').f₂ g))
    (hu₁ : IsUnit (Nm l.f g₂ * Nm l.f₂ g)) (hu₂ : IsUnit (Nm l'.f g₂ * Nm l'.f₂ g)) :
    dMul l l' τ (dSym (l.mul l') τ g g₂ hu) = dSym l τ g g₂ hu₁ ⊗ₜ dSym l' τ g g₂ hu₂ := by
  rw [dSym, dSym, dSym, map_smul, dMul_gen, TensorProduct.smul_tmul_smul]
  congr 1
  have e1 : ∀ x, Nm (l.mul l').f x = Nm l.f x * Nm l'.f x := Nm_mul_left l.hf l'.hf
  have e2 : ∀ x, Nm (l.mul l').f₂ x = Nm l.f₂ x * Nm l'.f₂ x := Nm_mul_left l.hf₂ l'.hf₂
  have hU : hu.unit = hu₁.unit * hu₂.unit := Units.ext (by
    rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec, e1, e2]; ring)
  rw [hU, mul_inv, Units.val_mul, e1, e2]
  ring

/-- The frame `τ₁ ⊗ τ₂` of `M₁ ⊗ M₂`. -/
def tauTensor {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (ZRing W) M₁] [AddCommGroup M₂]
    [Module (ZRing W) M₂] (τ₁ : ZRing W ≃ₗ[ZRing W] M₁) (τ₂ : ZRing W ≃ₗ[ZRing W] M₂) :
    ZRing W ≃ₗ[ZRing W] M₁ ⊗[ZRing W] M₂ :=
  (TensorProduct.lid (ZRing W) (ZRing W)).symm.trans (TensorProduct.congr τ₁ τ₂)

lemma tauTensor_mul {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (ZRing W) M₁] [AddCommGroup M₂]
    [Module (ZRing W) M₂] (τ₁ : ZRing W ≃ₗ[ZRing W] M₁) (τ₂ : ZRing W ≃ₗ[ZRing W] M₂)
    (g h : ZRing W) : tauTensor τ₁ τ₂ (g * h) = τ₁ g ⊗ₜ τ₂ h := by
  rw [tau_eq_smul (tauTensor τ₁ τ₂), tau_eq_smul τ₁, tau_eq_smul τ₂, TensorProduct.smul_tmul_smul]
  simp [tauTensor]

/-- **`⟨𝒪(div l), M₁ ⊗ M₂⟩ ≃ ⟨𝒪(div l), M₁⟩ ⊗ ⟨𝒪(div l), M₂⟩`.** -/
def dTensor {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (ZRing W) M₁] [AddCommGroup M₂]
    [Module (ZRing W) M₂] (l : RSec W) (τ₁ : ZRing W ≃ₗ[ZRing W] M₁)
    (τ₂ : ZRing W ≃ₗ[ZRing W] M₂) :
    dLine (M₁ ⊗[ZRing W] M₂) l ≃ₗ[k] dLine M₁ l ⊗[k] dLine M₂ l :=
  (dBasis l (tauTensor τ₁ τ₂)).equiv ((dBasis l τ₁).tensorProduct (dBasis l τ₂))
    (Equiv.prodUnique Unit Unit).symm

/-- **Second-slot bilinearity on symbols**: `⟨l, m₁ ⊗ m₂⟩ ↦ ⟨l, m₁⟩ ⊗ ⟨l, m₂⟩` for
`m₁ = (g/g₂) τ₁ 1`, `m₂ = (h/h₂) τ₂ 1`, so `m₁ ⊗ m₂ = (gh/g₂h₂) (τ₁ ⊗ τ₂) 1` (`tauTensor_mul`). -/
theorem dTensor_symbol {M₁ M₂ : Type*} [AddCommGroup M₁] [Module (ZRing W) M₁] [AddCommGroup M₂]
    [Module (ZRing W) M₂] (l : RSec W) (τ₁ : ZRing W ≃ₗ[ZRing W] M₁)
    (τ₂ : ZRing W ≃ₗ[ZRing W] M₂) (g g₂ h h₂ : ZRing W)
    (hu : IsUnit (Nm l.f (g₂ * h₂) * Nm l.f₂ (g * h)))
    (hu₁ : IsUnit (Nm l.f g₂ * Nm l.f₂ g)) (hu₂ : IsUnit (Nm l.f h₂ * Nm l.f₂ h)) :
    dTensor l τ₁ τ₂ (dSym l (tauTensor τ₁ τ₂) (g * h) (g₂ * h₂) hu) =
      dSym l τ₁ g g₂ hu₁ ⊗ₜ dSym l τ₂ h h₂ hu₂ := by
  rw [dSym, dSym, dSym, map_smul, ← dBasis_apply l (tauTensor τ₁ τ₂) (), dTensor, Basis.equiv_apply,
    Basis.tensorProduct_apply, dBasis_apply, dBasis_apply, TensorProduct.smul_tmul_smul]
  congr 1
  have hU : hu.unit = hu₁.unit * hu₂.unit := Units.ext (by
    rw [Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec, Nm_mul_right,
      Nm_mul_right]; ring)
  rw [hU, mul_inv, Units.val_mul, Nm_mul_right, Nm_mul_right]
  ring

/-! ### Symmetry -/

/-- The frame `1` of `𝒪(b·O)` on `D₊Z`. -/
abbrev τ₀ : ZRing W ≃ₗ[ZRing W] ZRing W := LinearEquiv.refl _ _

/-- The tame symbol at `O`: `(−1)^{(w + w₂)(v + v₂)} = (−1)^{deg l · deg m}`. -/
def symSign (l m : RSec W) : kˣ := (-1) ^ ((l.w + l.w₂) * (m.w + m.w₂))

lemma symSign_mul_symSign (l m : RSec W) : (symSign l m : k) * symSign m l = 1 := by
  rw [symSign, symSign, mul_comm (m.w + m.w₂), ← Units.val_mul, ← pow_add, ← two_mul, pow_mul]
  simp

/-- **Symmetry `⟨𝒪(div l), 𝒪(b·O)⟩ ≃ ⟨𝒪(div m), 𝒪(a·O)⟩`** for rational sections `l` of
`𝒪(a·O)` and `m` of `𝒪(b·O)`. On the frame symbols `⟨l, 1_b⟩ ↦ (−1)^{ab} ⟨m, 1_a⟩`. -/
def dSymm (l m : RSec W) : dLine (ZRing W) l ≃ₗ[k] dLine (ZRing W) m :=
  ((dBasis l τ₀).equiv (dBasis m τ₀) (Equiv.refl Unit)).trans
    (LinearEquiv.smulOfUnit (symSign l m))

lemma dSymm_gen (l m : RSec W) : dSymm l m (dGen l τ₀) = (symSign l m : k) • dGen m τ₀ := by
  rw [dSymm, LinearEquiv.trans_apply, ← dBasis_apply l τ₀ (), Basis.equiv_apply,
    Equiv.refl_apply, dBasis_apply]
  rfl

/-- **Symmetry on symbols: `⟨l, m⟩ ↦ ⟨m, l⟩`** for disjoint `div l`, `div m`. This is rational
Weil reciprocity (`weil_reciprocity_rational`). -/
theorem dSymm_symbol (l m : RSec W) (hu : IsUnit (Nm l.f m.f₂ * Nm l.f₂ m.f))
    (hu' : IsUnit (Nm m.f l.f₂ * Nm m.f₂ l.f)) :
    dSymm l m (dSym l τ₀ m.f m.f₂ hu) = dSym m τ₀ l.f l.f₂ hu' := by
  rw [dSym, dSym, map_smul, dSymm_gen, smul_smul]
  congr 1
  rw [mul_comm _ (symSign l m : k), ← one_mul ((↑hu'.unit⁻¹ : k) * _)]
  apply cross_units
  rw [hu.unit_spec, hu'.unit_spec]
  have hWR := wrr l.hf m.hf l.hf₂ m.hf₂
  have hε : (symSign l m : k) * (-1) ^ ((l.w + l.w₂) * (m.w + m.w₂)) = 1 := by
    rw [symSign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← pow_add, ← two_mul,
      pow_mul]
    simp
  linear_combination (symSign l m : k) * hWR +
    (Nm m.f l.f * Nm m.f₂ l.f₂ * Nm l.f m.f₂ * Nm l.f₂ m.f) * hε

/-- **Symmetry is an involution.** -/
theorem dSymm_symm (l m : RSec W) : (dSymm l m).trans (dSymm m l) = LinearEquiv.refl k _ :=
  LinearEquiv.toLinearMap_injective <| (dBasis l τ₀).ext fun u => by
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, dBasis_apply, dSymm_gen, map_smul,
      smul_smul, LinearEquiv.refl_apply]
    rw [mul_comm, symSign_mul_symSign, one_smul]

/-! ### `⟨ω, ω⟩` -/

/-- `ω` on `D₊Z`. -/
abbrev ωZ := cotangentDetLine (PZ W)

variable (W) in
/-- The frame `η_Z` of `ω` on `D₊Z`. -/
def τω : ZRing W ≃ₗ[ZRing W] ωZ (W := W) :=
  (LinearEquiv.funUnique (Fin 1) (ZRing W) (ZRing W)).symm.trans
    (genBasis (ebZ W) (fbZ W)).equivFun.symm

lemma τω_one : τω W 1 = ηZ W := by
  simp [τω, Basis.equivFun_symm_apply, ← ηZ_basis]

/-- **`⟨ω, ω⟩` from a rational section `l` of `ω` agrees with the `η`-based `⟨ω, ω⟩`.** -/
def ωωAgree (l : RSec W) : dLine (ωZ (W := W)) l ≃ₗ[k] ωωLine W :=
  (dBasis l (τω W)).equiv (ωωBasis W) (Equiv.refl Unit)

lemma ωωAgree_gen (l : RSec W) : ωωAgree l (dGen l (τω W)) = ωωGen W := by
  rw [← dBasis_apply l (τω W) (), ωωAgree, Basis.equiv_apply, Equiv.refl_apply]
  exact basisOfUnique_apply _ _ _

/-- `⟨η, m⟩ = ⟨η, η⟩` for every `m`: `div η = ∅`. -/
lemma ωω_eta (m : ωZ (W := W)) :
    pairingOf (emptyDivisor (k := k) (R := ZRing W)) m = ωωGen W :=
  pairingOf_empty m (ηZ W)

/-- **Agreement on symbols**: for a rational section `l = χ η` of `ω` (`χ = f/f₂` of degree zero,
`w = w₂`) and `m = (g/g₂) η`, `⟨l, m⟩ ↦ χ(div m) ⟨η, m⟩ = χ(div m) ⟨η, η⟩`, with
`χ(div m) = [Nm_{V(g)}(f) Nm_{V(g₂)}(f₂)] / [Nm_{V(g)}(f₂) Nm_{V(g₂)}(f)]` (cross-multiplied).
This is Deligne's relation for `l = χ η`, and uses rational Weil reciprocity. -/
theorem ωωAgree_symbol (l : RSec W) (h0 : l.w = l.w₂) {g g₂ : ZRing W} {v v₂ : ℕ}
    (hg : MonicPolar g v) (hg₂ : MonicPolar g₂ v₂) (hu : IsUnit (Nm l.f g₂ * Nm l.f₂ g)) :
    (Nm g l.f₂ * Nm g₂ l.f) • ωωAgree l (dSym l (τω W) g g₂ hu) =
      (Nm g l.f * Nm g₂ l.f₂) • pairingOf (emptyDivisor (k := k) (R := ZRing W))
        ((τω W) g) := by
  rw [ωω_eta, dSym, map_smul, ωωAgree_gen, smul_smul]
  congr 1
  apply cross_unit1
  rw [hu.unit_spec]
  have hWR := wrr l.hf hg l.hf₂ hg₂
  have hs : ((-1 : k)) ^ ((l.w + l.w₂) * (v + v₂)) = 1 := by
    rw [h0, ← two_mul, mul_assoc, pow_mul]; simp
  rw [hs, one_mul] at hWR
  linear_combination hWR

end ArithCoh.UniversalWeierstrass
