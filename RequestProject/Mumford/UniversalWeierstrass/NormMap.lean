import RequestProject.Mumford.UniversalWeierstrass.Deligne

/-!
# Functoriality of the norm line in the module

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §36 and the committed receipt.

A `B`-linear map `φ : L' → L` induces `normMap φ : N_{B/k}(L') → N_{B/k}(L)`, by pulling back top
forms along `φ`. `normMap_normOf`: `N(m) ↦ N(φ m)`. This involves no choice. For the Deligne
pairing, `pairingMap φ : ⟨𝒪(D), M'⟩ → ⟨𝒪(D), M⟩` and `pairingMap_pairingOf`.
-/

noncomputable section

namespace ArithCoh.UniversalWeierstrass

open Module TensorProduct

variable {k : Type*} [CommRing k] {B : Type*} [CommRing B] [Algebra k B]
  {L L' : Type*} [AddCommGroup L] [Module B L] [Module k L] [IsScalarTower k B L]
  [AddCommGroup L'] [Module B L'] [Module k L'] [IsScalarTower k B L']

/-- **The norm line is functorial**: `N(L') → N(L)` along `φ : L' → L`. -/
def normMap (n : ℕ) (φ : L' →ₗ[B] L) : normLine k B L' n →ₗ[k] normLine k B L n where
  toFun N :=
    { toFun := fun ω => N (ω.compLinearMap (φ.restrictScalars k))
      map_add' := fun ω ω' => by rw [AlternatingMap.add_compLinearMap, map_add]
      map_smul' := fun c ω => by
        rw [show (c • ω).compLinearMap (φ.restrictScalars k) =
          c • ω.compLinearMap (φ.restrictScalars k) from rfl, map_smul]; rfl }
  map_add' N N' := rfl
  map_smul' c N := rfl

theorem normMap_normOf (n : ℕ) (φ : L' →ₗ[B] L) (m : L') :
    normMap (k := k) n φ (normOf (k := k) (B := B) n m) = normOf (k := k) (B := B) n (φ m) := by
  refine LinearMap.ext fun ω => AlternatingMap.ext fun v => ?_
  simp [normMap, normOf_apply]

variable {R : Type*} [CommRing R] [Algebra k R] {M M' : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M']

/-- `⟨𝒪(D), M'⟩ → ⟨𝒪(D), M⟩` along `φ : M' → M`. -/
def pairingMap (D : FiniteDivisor (k := k) R) (φ : M' →ₗ[R] M) : pairing D M' →ₗ[k] pairing D M :=
  normMap D.d (LinearMap.baseChange (R ⧸ D.J) φ)

theorem pairingMap_pairingOf (D : FiniteDivisor (k := k) R) (φ : M' →ₗ[R] M) (m : M') :
    pairingMap D φ (pairingOf D m) = pairingOf D (φ m) := by
  rw [pairingMap, pairingOf, normMap_normOf, LinearMap.baseChange_tmul]; rfl

end ArithCoh.UniversalWeierstrass
