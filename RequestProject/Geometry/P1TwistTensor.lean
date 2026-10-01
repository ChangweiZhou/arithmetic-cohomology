module

public import RequestProject.Geometry.P1TwistSections

/-!
# Multiplication pairings `O(n) × O(m) → O(n+m)` (partial T5/T6)

Mathlib (at the pinned commit) has **no** monoidal structure (tensor product) and no internal
`Hom` / dual on the category `X.Modules` of sheaves of `𝒪_X`-modules, so the isomorphisms
`O(n) ⊗ O(m) ≅ O(n+m)` and `O(n)∨ ≅ O(-n)` cannot even be *stated* in `X.Modules`.

What we can do honestly with the actual sheaves is construct the multiplication of sections

  `Γ(W, O(n)) × Γ(W, O(m)) → Γ(W, O(n+m))`,

for every open `W`, prove that it is `Γ(W, 𝒪)`-bilinear and compatible with restriction (so it is
a morphism of sheaves out of the presheaf tensor product), and prove that in the local frames
`e₀, e₁` it is exactly the multiplication `𝒪 × 𝒪 → 𝒪` (i.e. the universal tensor map
`𝒪 ⊗ 𝒪 ≅ 𝒪`).  For `m = -n` it is the evaluation pairing `O(n) × O(-n) → O(0) ≅ 𝒪`,
which pairs the frames `e₀ ⊗ e₀' ↦ 1`, `e₁ ⊗ e₁' ↦ 1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom LaurentPolynomial

namespace ArithCoh.Geom

universe u

variable {X : Scheme.{u}} {U V : X.Opens}

/-- Product of sections of two glued line bundles: `(a, b) · (a', b') = (a a', b b')`. -/
def twoChartMul {u v : Γ(X, U ⊓ V)} {W : X.Opens} (s : TwoChartSec U V u W)
    (t : TwoChartSec U V v W) : TwoChartSec U V (u * v) W :=
  ⟨(s.1.1 * t.1.1, s.1.2 * t.1.2), by
    show resO _ (s.1.1 * t.1.1) = resO _ (u * v) * resO _ (s.1.2 * t.1.2)
    have hs := s.compat
    have ht := t.compat
    rw [map_mul, map_mul, map_mul, hs, ht]
    ring⟩

@[simp] lemma twoChartMul_fst {u v : Γ(X, U ⊓ V)} {W : X.Opens} (s : TwoChartSec U V u W)
    (t : TwoChartSec U V v W) : (twoChartMul s t).1.1 = s.1.1 * t.1.1 := rfl

@[simp] lemma twoChartMul_snd {u v : Γ(X, U ⊓ V)} {W : X.Opens} (s : TwoChartSec U V u W)
    (t : TwoChartSec U V v W) : (twoChartMul s t).1.2 = s.1.2 * t.1.2 := rfl

/-- The product of sections as a `Γ(W, 𝒪)`-bilinear map. -/
def twoChartMulₗ (u v : Γ(X, U ⊓ V)) (W : X.Opens) :
    TwoChartSec U V u W →ₗ[Γ(X, W)] TwoChartSec U V v W →ₗ[Γ(X, W)]
      TwoChartSec U V (u * v) W :=
  LinearMap.mk₂ _ twoChartMul
    (fun s s' t => by ext <;> simp [add_mul])
    (fun r s t => by ext <;> simp [mul_assoc])
    (fun s t t' => by ext <;> simp [mul_add])
    (fun r s t => by ext <;> simp [mul_left_comm])

@[simp] lemma twoChartMulₗ_apply (u v : Γ(X, U ⊓ V)) (W : X.Opens) (s : TwoChartSec U V u W)
    (t : TwoChartSec U V v W) : twoChartMulₗ u v W s t = twoChartMul s t := rfl

/-- The product of sections commutes with the restriction maps of the sheaves. -/
lemma twoChartMul_res {u v : Γ(X, U ⊓ V)} {W W' : X.Opens} (h : W' ≤ W)
    (s : TwoChartSec U V u W) (t : TwoChartSec U V v W) :
    twoChartRes h (twoChartMul s t) = twoChartMul (twoChartRes h s) (twoChartRes h t) := by
  ext <;> simp

/-- Identify the section groups of two glued sheaves with equal transition functions. -/
def twoChartCast {u u' : Γ(X, U ⊓ V)} (h : u = u') (W : X.Opens) :
    TwoChartSec U V u W ≃ₗ[Γ(X, W)] TwoChartSec U V u' W where
  toFun s := ⟨s.1, h ▸ s.2⟩
  invFun s := ⟨s.1, h ▸ s.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma twoChartCast_val {u u' : Γ(X, U ⊓ V)} (h : u = u') (W : X.Opens)
    (s : TwoChartSec U V u W) : (twoChartCast h W s).1 = s.1 := rfl

section frames

variable (u v : Γ(X, U ⊓ V)ˣ)

/-- **Local tensor law, chart `U`**: in the frames `e_U` the product of sections is the product of
functions (`𝒪 ⊗ 𝒪 ≅ 𝒪`). -/
lemma twoChartSecLeft_mul {W : X.Opens} (hW : W ≤ U) (s : TwoChartSec U V (u : Γ(X, U ⊓ V)) W)
    (t : TwoChartSec U V (v : Γ(X, U ⊓ V)) W) :
    twoChartSecLeft (u * v) hW (twoChartMul s t) =
      twoChartSecLeft u hW s * twoChartSecLeft v hW t := by
  simp only [twoChartSecLeft_apply, twoChartMul_fst, map_mul]

/-- **Local tensor law, chart `V`**. -/
lemma twoChartSecRight_mul {W : X.Opens} (hW : W ≤ V) (s : TwoChartSec U V (u : Γ(X, U ⊓ V)) W)
    (t : TwoChartSec U V (v : Γ(X, U ⊓ V)) W) :
    twoChartSecRight (u * v) hW (twoChartMul s t) =
      twoChartSecRight u hW s * twoChartSecRight v hW t := by
  simp only [twoChartSecRight_apply, twoChartMul_snd, map_mul]

end frames

end ArithCoh.Geom

namespace ArithCoh.P1Geom

variable (R : Type u) [CommRing R]

lemma twistUnit_add (n m : ℤ) : twistUnit R (n + m) = twistUnit R n * twistUnit R m := by
  rw [twistUnit, twistUnit, twistUnit, zpow_add]

lemma twistUnit_add_val (n m : ℤ) :
    (twistUnit R (n + m) : Γ(P1Proj R, U₀ R ⊓ U₁ R)) =
      (twistUnit R n : Γ(P1Proj R, U₀ R ⊓ U₁ R)) * (twistUnit R m : Γ(P1Proj R, U₀ R ⊓ U₁ R)) := by
  rw [twistUnit_add, Units.val_mul]

/-- **Multiplication pairing** `Γ(W, O(n)) × Γ(W, O(m)) → Γ(W, O(n+m))` of the actual twisting
sheaves, `Γ(W, 𝒪)`-bilinear. -/
def twistMul (n m : ℤ) (W : (P1Proj R).Opens) :
    TwoChartSec (U₀ R) (U₁ R) (twistUnit R n : Γ(P1Proj R, U₀ R ⊓ U₁ R)) W →ₗ[Γ(P1Proj R, W)]
      TwoChartSec (U₀ R) (U₁ R) (twistUnit R m : Γ(P1Proj R, U₀ R ⊓ U₁ R)) W →ₗ[Γ(P1Proj R, W)]
        TwoChartSec (U₀ R) (U₁ R) (twistUnit R (n + m) : Γ(P1Proj R, U₀ R ⊓ U₁ R)) W :=
  (twoChartMulₗ _ _ W).compr₂ (twoChartCast (twistUnit_add_val R n m).symm W).toLinearMap

@[simp] lemma twistMul_fst (n m : ℤ) (W : (P1Proj R).Opens) (s t) :
    (twistMul R n m W s t).1.1 = s.1.1 * t.1.1 := rfl

@[simp] lemma twistMul_snd (n m : ℤ) (W : (P1Proj R).Opens) (s t) :
    (twistMul R n m W s t).1.2 = s.1.2 * t.1.2 := rfl

/-- The pairing is a morphism of presheaves: it commutes with restriction. -/
theorem twistMul_res (n m : ℤ) {W W' : (P1Proj R).Opens} (h : W' ≤ W) (s t) :
    twoChartRes h (twistMul R n m W s t) =
      twistMul R n m W' (twoChartRes h s) (twoChartRes h t) := by
  ext <;> simp [twistMul]

/-- **(T5, chart `U₀`)** In the frames `e₀`, the pairing `O(n) × O(m) → O(n+m)` is the product
in `R[x]`. -/
theorem twistMul_sec₀ (n m : ℤ) (s : Γ(P1Twist R n, U₀ R)) (t : Γ(P1Twist R m, U₀ R)) :
    twistSec₀ R (n + m) (twistMul R n m (U₀ R) s t) = twistSec₀ R n s * twistSec₀ R m t := by
  change secEquiv₀ R (twoChartSecLeft (twistUnit R (n + m)) (le_refl (U₀ R)) (twistMul R n m (U₀ R) s t)) =
    secEquiv₀ R (twoChartSecLeft (twistUnit R n) (le_refl (U₀ R)) s) * secEquiv₀ R (twoChartSecLeft (twistUnit R m) (le_refl (U₀ R)) t)
  rw [← map_mul]
  simp only [twoChartSecLeft_apply, twistMul_fst, map_mul]

/-- **(T5, chart `U₁`)** In the frames `e₁`, the pairing is the product in `R[y]`. -/
theorem twistMul_sec₁ (n m : ℤ) (s : Γ(P1Twist R n, U₁ R)) (t : Γ(P1Twist R m, U₁ R)) :
    twistSec₁ R (n + m) (twistMul R n m (U₁ R) s t) = twistSec₁ R n s * twistSec₁ R m t := by
  change secEquiv₁ R (twoChartSecRight (twistUnit R (n + m)) (le_refl (U₁ R)) (twistMul R n m (U₁ R) s t)) =
    secEquiv₁ R (twoChartSecRight (twistUnit R n) (le_refl (U₁ R)) s) * secEquiv₁ R (twoChartSecRight (twistUnit R m) (le_refl (U₁ R)) t)
  rw [← map_mul]
  simp only [twoChartSecRight_apply, twistMul_snd, map_mul]

/-- **(T5, overlap)** On `U₀ ⊓ U₁` (frame `e₀`), the pairing is the product in `R[x,x⁻¹]`. -/
theorem twistMul_sec₀₁ (n m : ℤ) (s : Γ(P1Twist R n, U₀ R ⊓ U₁ R))
    (t : Γ(P1Twist R m, U₀ R ⊓ U₁ R)) :
    twistSec₀₁ R (n + m) (twistMul R n m (U₀ R ⊓ U₁ R) s t) =
      twistSec₀₁ R n s * twistSec₀₁ R m t := by
  change secEquiv₀₁ R (twoChartSecLeft (twistUnit R (n + m)) (inf_le_left : U₀ R ⊓ U₁ R ≤ U₀ R) (twistMul R n m (U₀ R ⊓ U₁ R) s t)) =
    secEquiv₀₁ R (twoChartSecLeft (twistUnit R n) (inf_le_left : U₀ R ⊓ U₁ R ≤ U₀ R) s) * secEquiv₀₁ R (twoChartSecLeft (twistUnit R m) (inf_le_left : U₀ R ⊓ U₁ R ≤ U₀ R) t)
  rw [← map_mul]
  simp only [twoChartSecLeft_apply, twistMul_fst, map_mul]

lemma twistUnit_neg_val (n : ℤ) :
    (twistUnit R (n + -n) : Γ(P1Proj R, U₀ R ⊓ U₁ R)) = twistUnit R 0 := by
  rw [add_neg_cancel]

/-- **(T6) Evaluation pairing** `Γ(W, O(n)) × Γ(W, O(-n)) → Γ(W, O(0))` (and `O(0) ≅ 𝒪` by T4). -/
def twistDualPairing (n : ℤ) (W : (P1Proj R).Opens) :
    TwoChartSec (U₀ R) (U₁ R) (twistUnit R n : Γ(P1Proj R, U₀ R ⊓ U₁ R)) W →ₗ[Γ(P1Proj R, W)]
      TwoChartSec (U₀ R) (U₁ R) (twistUnit R (-n) : Γ(P1Proj R, U₀ R ⊓ U₁ R)) W →ₗ[Γ(P1Proj R, W)]
        TwoChartSec (U₀ R) (U₁ R) (twistUnit R 0 : Γ(P1Proj R, U₀ R ⊓ U₁ R)) W :=
  (twistMul R n (-n) W).compr₂ (twoChartCast (twistUnit_neg_val R n) W).toLinearMap

/-- **(T6, perfectness in the frames)** On `U₀`, the evaluation pairing is the product of
coordinates; in particular it identifies `O(-n)|_{U₀}` with the dual of `O(n)|_{U₀}`
(`e₀ ⊗ e₀' ↦ 1`). -/
theorem twistDualPairing_sec₀ (n : ℤ) (s : Γ(P1Twist R n, U₀ R)) (t : Γ(P1Twist R (-n), U₀ R)) :
    twistSec₀ R 0 (twistDualPairing R n (U₀ R) s t) = twistSec₀ R n s * twistSec₀ R (-n) t := by
  rw [← twistMul_sec₀]
  rfl

/-- **(T6, chart `U₁`)**. -/
theorem twistDualPairing_sec₁ (n : ℤ) (s : Γ(P1Twist R n, U₁ R)) (t : Γ(P1Twist R (-n), U₁ R)) :
    twistSec₁ R 0 (twistDualPairing R n (U₁ R) s t) = twistSec₁ R n s * twistSec₁ R (-n) t := by
  rw [← twistMul_sec₁]
  rfl

/-- The pairing with a fixed section `s` of `O(n)` over `W ⊆ U₀` whose coordinate is `1`
(the frame `e₀`) is a linear **isomorphism** `Γ(W, O(m)) ≃ Γ(W, O(n+m))`: the local
invertibility underlying `O(n) ⊗ O(m) ≅ O(n+m)`. -/
theorem twistMul_frame_bijective₀ (n m : ℤ) {W : (P1Proj R).Opens} (hW : W ≤ U₀ R)
    (s : TwoChartSec (U₀ R) (U₁ R) (twistUnit R n : Γ(P1Proj R, U₀ R ⊓ U₁ R)) W)
    (hs : twoChartSecLeft (twistUnit R n) hW s = 1) :
    Function.Bijective (twistMul R n m W s) := by
  have key : ∀ t, twoChartSecLeft (twistUnit R (n + m)) hW (twistMul R n m W s t) =
      twoChartSecLeft (twistUnit R m) hW t := by
    intro t
    have := twoChartSecLeft_mul (twistUnit R n) (twistUnit R m) hW s t
    rw [hs, one_mul] at this
    rw [← this]
    rfl
  have hf : (twistMul R n m W s) =
      ((twoChartSecLeft (twistUnit R m) hW).trans
        (twoChartSecLeft (twistUnit R (n + m)) hW).symm).toLinearMap := by
    refine LinearMap.ext fun t => ?_
    apply (twoChartSecLeft (twistUnit R (n + m)) hW).injective
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    exact key t
  rw [hf]
  exact LinearEquiv.bijective _

end ArithCoh.P1Geom
