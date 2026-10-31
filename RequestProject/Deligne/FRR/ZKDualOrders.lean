import RequestProject.Deligne.FRR.ZKDualCount

/-! # Row Z15 `hdual` (R4), steps (c), (d): `κ` and `I₀ᵛ ∩ x⁻²I₁ᵛ` by orders at places (worker wF1)

Pure algebra. A type `Q` of places (FRR: `RR.Prime C`), orders `ord : Fˣ → Q →₀ ℤ` (FRR:
`actualRRFiniteOrdDivisor`), two charts `Uᵢ ⊆ Q` (horizontal primes meeting `Vᵢ`) with Dedekind chart rings `Bᵢ`
and bijections `πᵢ : Uᵢ ≃ HeightOneSpectrum Bᵢ` along which `ord` is Mathlib's order (`zdOrd`).
* `zd_count_of_places`: a fractional ideal `I` of `B` cut out by `−δ ≤ ord` on `U` has `count_v I = −δ(π⁻¹ v)`;
* `zd_mem_traceDual_places`: `z ∈ traceDual I ↔ ∀ u ∈ U, δ u − κ u ≤ ord_u z` with `κ u = −count_{π u}(Bᵛ)`;
* `zdKappa0`, `zdKappa1` (chart exponents of `B₀ᵛ`, `x⁻²B₁ᵛ`), **`zdKappa`** `: Q →₀ ℤ` (their minimum on
  `U₀ ∩ U₁`, `0` off `U₀ ∪ U₁`; no compatibility on the overlap is needed);
* **`zd_dual_places_iff`**: if every horizontal place lies in `U₀ ∪ U₁` and `Iᵢ = {z : ∀ u ∈ Uᵢ, −d u ≤ ord_u z}`,
  then for `z ≠ 0`: `z ∈ zdTrDual0 x I₀ ⊓ zdTrDual1 x I₁ ↔ ∀ q horizontal, 0 ≤ (κ − d) q + ord_q z`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial IsDedekindDomain FractionalIdeal Submodule
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.FRR

section Chart
variable {B F : Type*} [CommRing B] [IsDedekindDomain B] [Field F] [Algebra B F] [IsFractionRing B F]
  {U : Type*} (π : U ≃ HeightOneSpectrum B) (ord : U → F → ℤ)
  (hord : ∀ u (z : F), z ≠ 0 → ord u z = zdOrd (π u) z)

include hord in
/-- **The order of a fractional ideal cut out by orders at places.** -/
theorem zd_count_of_places (δ : U → ℤ) (hδ : (Function.support δ).Finite) (I : FractionalIdeal B⁰ F)
    (hI : ∀ z : F, z ≠ 0 → (z ∈ I ↔ ∀ u, -δ u ≤ ord u z)) (v : HeightOneSpectrum B) :
    count F v I = -δ (π.symm v) := by
  have hfin : (Function.support fun v => -δ (π.symm v)).Finite := by
    refine (hδ.image π).subset fun w hw => ⟨π.symm w, by simpa using hw, by simp⟩
  let n : HeightOneSpectrum B →₀ ℤ := Finsupp.ofSupportFinite _ hfin
  refine zd_count_of_mem_iff n I (fun z => ?_) v
  by_cases hz : z = 0
  · simp only [hz, true_or, iff_true]; exact zero_mem _
  · rw [hI z hz]
    simp only [hz, false_or, n, Finsupp.ofSupportFinite_coe]
    constructor
    · intro h w; have := h (π.symm w); rwa [hord _ _ hz, π.apply_symm_apply] at this
    · intro h u; have := h (π u); rwa [π.symm_apply_apply, ← hord _ _ hz] at this

include hord in
/-- Membership in a dual by orders at places, for any exponent `c` of the dual. -/
theorem zd_mem_dual_places (c : HeightOneSpectrum B → ℤ) (δ : U → ℤ) (hδ : (Function.support δ).Finite)
    (I : FractionalIdeal B⁰ F) (hI : ∀ z : F, z ≠ 0 → (z ∈ I ↔ ∀ u, -δ u ≤ ord u z)) (z : F) (hz : z ≠ 0) :
    (∀ v : HeightOneSpectrum B, c v - count F v I ≤ zdOrd v z) ↔ ∀ u, δ u + c (π u) ≤ ord u z := by
  simp only [zd_count_of_places π ord hord δ hδ I hI]
  constructor
  · intro h u; have := h (π u); rw [π.symm_apply_apply, hord u z hz] at *; linarith
  · intro h v; have := h (π.symm v); rw [π.apply_symm_apply, hord _ z hz, π.apply_symm_apply] at this
    linarith

theorem zd_support_count_finite (J : FractionalIdeal B⁰ F) :
    (Function.support fun u => count F (π u) J).Finite := by
  have h : {v : HeightOneSpectrum B | count F v J ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp (finite_factors J)
  exact (h.preimage π.injective.injOn).subset fun u hu => hu

end Chart

section Charts
universe u
variable {k E F : Type u} [Field k] [Field E] [Algebra k E] [Field F] [Algebra E F] [Algebra k F]
  [IsScalarTower k E F] [FiniteDimensional E F] [Algebra.IsSeparable E F] (x : Eˣ)
  [Algebra k[X] E] [Algebra k[X] F] [IsScalarTower k[X] E F] [IsFractionRing k[X] E]
  {B : Type*} [CommRing B] [Algebra k[X] B] [Algebra B F] [IsScalarTower k[X] B F]
  [IsDedekindDomain B] [IsFractionRing B F] [IsIntegralClosure B k[X] F]
  {U : Type*} (π : U ≃ HeightOneSpectrum B) (ord : U → F → ℤ)
  (hord : ∀ u (z : F), z ≠ 0 → ord u z = zdOrd (π u) z)
  (δ : U → ℤ) (hδ : (Function.support δ).Finite) (M : Submodule k F) {I : FractionalIdeal B⁰ F} (hI0 : I ≠ 0)
  (hMI : (M : Set F) = (I : Submodule B F)) (hI : ∀ z : F, z ≠ 0 → (z ∈ I ↔ ∀ u, -δ u ≤ ord u z))

include hord hδ hI0 hMI hI in
/-- **Chart 0 at places**: `z ∈ Iᵛ ↔ ∀ u, δ u + count_{π u}(Bᵛ) ≤ ord_u z`. -/
theorem zd_trDual0_places (hφ : ∀ p, algebraMap k[X] E p = zdφ0 k x p) (z : F) (hz : z ≠ 0) :
    z ∈ zdTrDual0 x M ↔ ∀ u, δ u + count F (π u) (dual k[X] E (1 : FractionalIdeal B⁰ F)) ≤ ord u z := by
  rw [zd_trDual0_mem_iff x hφ M hI0 hMI hz]
  exact zd_mem_dual_places π ord hord _ δ hδ I hI z hz

include hord hδ hI0 hMI hI in
/-- **Chart 1 at places**: `z ∈ x⁻²Iᵛ ↔ ∀ u, δ u + count_{π u}(Bᵛ) − ord_u(x²) ≤ ord_u z`. -/
theorem zd_trDual1_places (hφ : ∀ p, algebraMap k[X] E p = zdφ1 k x p) (z : F) (hz : z ≠ 0) :
    z ∈ zdTrDual1 x M ↔ ∀ u, δ u + (count F (π u) (dual k[X] E (1 : FractionalIdeal B⁰ F)) -
      ord u (algebraMap E F ((x ^ (2 : ℤ) : Eˣ) : E))) ≤ ord u z := by
  have hx2 : algebraMap E F ((x ^ (2 : ℤ) : Eˣ) : E) ≠ 0 := (_root_.map_ne_zero _).mpr (Units.ne_zero _)
  rw [zd_trDual1_mem_iff x hφ M hI0 hMI hz]
  have h := zd_mem_dual_places π ord hord (fun v => count F v (dual k[X] E (1 : FractionalIdeal B⁰ F)) -
    zdOrd v (algebraMap E F ((x ^ (2 : ℤ) : Eˣ) : E))) δ hδ I hI z hz
  rw [h]
  simp only [hord _ _ hx2]

end Charts

section Kappa
variable {Q F : Type*} (U₀ U₁ : Set Q) (κ₀ : U₀ → ℤ) (κ₁ : U₁ → ℤ)

open Classical in
/-- `κ` on all places: `κ₀` on `U₀ ∖ U₁`, `κ₁` on `U₁ ∖ U₀`, `min κ₀ κ₁` on `U₀ ∩ U₁`, `0` elsewhere. -/
def zdKappaFun (q : Q) : ℤ :=
  if h0 : q ∈ U₀ then (if h1 : q ∈ U₁ then min (κ₀ ⟨q, h0⟩) (κ₁ ⟨q, h1⟩) else κ₀ ⟨q, h0⟩)
  else if h1 : q ∈ U₁ then κ₁ ⟨q, h1⟩ else 0

theorem zdKappaFun_support_finite (h₀ : (Function.support κ₀).Finite) (h₁ : (Function.support κ₁).Finite) :
    (Function.support (zdKappaFun U₀ U₁ κ₀ κ₁)).Finite := by
  refine ((h₀.image Subtype.val).union (h₁.image Subtype.val)).subset fun q hq => ?_
  simp only [Function.mem_support, zdKappaFun] at hq
  split_ifs at hq with h0 h1 h1
  · by_cases ha : κ₀ ⟨q, h0⟩ = 0
    · exact Or.inr ⟨⟨q, h1⟩, fun hb => hq (by rw [ha, hb, min_self]), rfl⟩
    · exact Or.inl ⟨⟨q, h0⟩, ha, rfl⟩
  · exact Or.inl ⟨⟨q, h0⟩, hq, rfl⟩
  · exact Or.inr ⟨⟨q, h1⟩, hq, rfl⟩
  · exact (hq rfl).elim

/-- **`κ`** as a finite divisor on the places. -/
def zdKappa (h₀ : (Function.support κ₀).Finite) (h₁ : (Function.support κ₁).Finite) : Q →₀ ℤ :=
  Finsupp.ofSupportFinite _ (zdKappaFun_support_finite U₀ U₁ κ₀ κ₁ h₀ h₁)

/-- **The dual lattice `H⁰` by orders**: from the chartwise descriptions, `z ∈ I₀ᵛ ∩ x⁻²I₁ᵛ ↔ (κ − d) + ord z ≥ 0`
at every horizontal place (`U₀ ∪ U₁` covers the horizontal places). -/
theorem zd_dual_places_iff (h₀ : (Function.support κ₀).Finite) (h₁ : (Function.support κ₁).Finite)
    (hor : Q → Prop) (hcov : ∀ q, hor q → q ∈ U₀ ∨ q ∈ U₁) (hU₀ : ∀ q ∈ U₀, hor q) (hU₁ : ∀ q ∈ U₁, hor q)
    (d : Q →₀ ℤ) (ord : Q → ℤ) (P₀ P₁ : Prop)
    (e₀ : P₀ ↔ ∀ u : U₀, d u - κ₀ u ≤ ord u) (e₁ : P₁ ↔ ∀ u : U₁, d u - κ₁ u ≤ ord u) :
    P₀ ∧ P₁ ↔ ∀ q, hor q → 0 ≤ (zdKappa U₀ U₁ κ₀ κ₁ h₀ h₁ - d) q + ord q := by
  rw [e₀, e₁]
  simp only [zdKappa, Finsupp.coe_sub, Pi.sub_apply, Finsupp.ofSupportFinite_coe, zdKappaFun]
  constructor
  · rintro ⟨a, b⟩ q hq
    split_ifs with h0 h1 h1
    · have : d q - κ₀ ⟨q, h0⟩ ≤ ord q := a ⟨q, h0⟩
      have : d q - κ₁ ⟨q, h1⟩ ≤ ord q := b ⟨q, h1⟩
      omega
    · have : d q - κ₀ ⟨q, h0⟩ ≤ ord q := a ⟨q, h0⟩
      omega
    · have : d q - κ₁ ⟨q, h1⟩ ≤ ord q := b ⟨q, h1⟩
      omega
    · exact ((hcov q hq).elim h0 h1).elim
  · intro h
    refine ⟨fun ⟨q, hq⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩
    · show d q - κ₀ ⟨q, hq⟩ ≤ ord q
      have := h q (hU₀ _ hq)
      rw [dif_pos hq] at this
      split_ifs at this with h1 <;> omega
    · show d q - κ₁ ⟨q, hq⟩ ≤ ord q
      have := h q (hU₁ _ hq)
      split_ifs at this with h0 <;> omega

end Kappa

end ArithCoh.Deligne.FRR
