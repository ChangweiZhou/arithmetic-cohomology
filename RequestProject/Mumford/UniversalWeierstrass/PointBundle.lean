import RequestProject.Mumford.UniversalWeierstrass.LambdaN

/-!
# The line bundle `𝒪(O − Q)` for a section `Q = (x₀, 0)`: `H⁰`, `H¹` and `λ`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §28 and the committed receipt.

**The section.** An affine point `Q = (x₀, y₀)` of `E_W` over the base (`hQ` is the Weierstrass
equation) gives `evQ : O(D₊Z) → k`, `x ↦ x₀`, `y ↦ y₀`. Its ideal is `mQ = ker evQ`. When
`y₀ = 0`, `Q` does not meet `D₊Y`: on the overlap `y` is a unit, but `y(Q) = 0`
(`mQ_overlap : mQ · O(D₊Y ∩ D₊Z) = (1)`, `not_mem_UY`).

**The bundle** `L = 𝒪(O − Q) ⊂ 𝒪(O)`:
* on `D₊Z` it is `mQ`, the sections of `𝒪(O)|_{D₊Z} = O` vanishing at `Q`;
* on `D₊Y` it is `𝒪(O) = Fil 1`, because `Q ∉ D₊Y`.

These agree on the overlap (`mQ_overlap`). `L` has degree `0` (`χ = 0`) and `H⁰ = 0`, while
`H⁰(𝒪) = k` and `χ(𝒪(n·O)) = n`. So its cohomology is not that of any `𝒪(n·O)`. Bundle
isomorphisms are not defined in this chart model, so only the cohomology is compared.

**Results.**
* `H0Q_trivial`: `H⁰(𝒪(O − Q)) = 0`; `range_dQ_eq_top`: `H¹(𝒪(O − Q)) = 0`.
* `lamQ`, free of rank one on the canonical `lamQGen = det(∅) ⊗ det(∅)^∨` (`lamQBasis`).
* `evQ_H0_one`: `H⁰(𝒪(O)) = k · 1 → O(O)|_Q`, `1 ↦ 1`. This is the restriction map of
  `0 → 𝒪(O − Q) → 𝒪(O) → k_Q → 0`, an isomorphism; both `H¹` vanish.
* `WQ`: a base where such a `Q` exists and is a smooth point of every fibre. It is
  `ℤ[a₁, a₂, a₄, x₀]` with `a₃ = 1 − a₁x₀`, `a₆ = −(x₀³ + a₂x₀² + a₄x₀)` and `Q = (x₀, 0)`.

`m_Q` is an invertible ideal, so `𝒪(O − Q)` is a line bundle, exactly when `Q` is a smooth point;
see `PointInvertible.lean`. The cohomology here is computed for the module in general.

For `P = −Q = (x₀, −a₁x₀ − a₃)`, `div(x − x₀) = Q + P − 2O`, so `𝒪(P − O) ≅ 𝒪(O − Q)`. This
identification is not formalized here.
-/

open Polynomial Module

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure (DetLine gen genBasis)

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### The point -/

section Point

variable (x₀ y₀ : k)
  (hQ : y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)

include hQ in
lemma zPoly_eval_Q : (zPoly W).eval₂ (Polynomial.evalRingHom y₀) x₀ = 0 := by
  simp only [zPoly, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, coe_evalRingHom, eval_C,
    eval_sub, eval_mul, eval_X, eval_pow]
  linear_combination -hQ

/-- **Evaluation at `Q`**, `O(D₊Z) → k`. -/
def evQ : ZRing W →+* k := AdjoinRoot.lift (Polynomial.evalRingHom y₀) x₀ (zPoly_eval_Q W x₀ y₀ hQ)

lemma evQ_x : evQ W x₀ y₀ hQ (AdjoinRoot.root (zPoly W)) = x₀ := AdjoinRoot.lift_root _

lemma evQ_y : evQ W x₀ y₀ hQ (AdjoinRoot.of (zPoly W) X) = y₀ := by
  rw [evQ, AdjoinRoot.lift_of]; simp

lemma evQ_algebraMap (c : k) : evQ W x₀ y₀ hQ (algebraMap k (ZRing W) c) = c := by
  rw [show algebraMap k (ZRing W) c = AdjoinRoot.of (zPoly W) (C c) from rfl, evQ,
    AdjoinRoot.lift_of]; simp

/-- The ideal `m_Q` of `Q` in `O(D₊Z)`. -/
abbrev mQ : Ideal (ZRing W) := RingHom.ker (evQ W x₀ y₀ hQ)

end Point

/-! ### `Q = (x₀, 0)` does not meet `D₊Y` -/

section Bundle

variable (x₀ : k) (hQ : (0 : k) ^ 2 + W.a₁ * x₀ * 0 + W.a₃ * 0 = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)

lemma isUnit_resZ_y : IsUnit (resZ W (AdjoinRoot.of (zPoly W) X)) := by
  rw [resZ_of, zBase_X]
  refine ⟨⟨ovY W 1, ovY W (-1), ?_, ?_⟩, rfl⟩ <;> rw [← ovY_add] <;> simp [ovY_zero]

lemma y_mem_mQ : AdjoinRoot.of (zPoly W) X ∈ mQ W x₀ 0 hQ := by
  rw [RingHom.mem_ker, evQ_y]

/-- **`m_Q` becomes the unit ideal on the overlap**: `Q ∩ (D₊Y ∩ D₊Z) = ∅`. -/
theorem mQ_overlap : Ideal.map (resZ W) (mQ W x₀ 0 hQ) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (y_mem_mQ W x₀ hQ)) (isUnit_resZ_y W)

/-- **`Q ∉ D₊Y`**: no point of the overlap evaluates `y` to `0`; there is no `k`-algebra map
`O(D₊Y ∩ D₊Z) → k'` to a nontrivial ring with `y ↦ 0`. -/
theorem not_mem_UY {k' : Type*} [CommRing k'] [Nontrivial k'] (φ : OvRing W →+* k') :
    φ (resZ W (AdjoinRoot.of (zPoly W) X)) ≠ 0 :=
  fun h => not_isUnit_zero (h ▸ (isUnit_resZ_y W).map φ)

/-- **The Čech differential of `𝒪(O − Q)`**: `m_Q × 𝒪(O)(D₊Y) → O(D₊Y ∩ D₊Z)`. -/
def dQ : ((mQ W x₀ 0 hQ).restrictScalars k × Fil W 1) →ₗ[k] OvRing W :=
  (resZ W).toLinearMap ∘ₗ ((mQ W x₀ 0 hQ).restrictScalars k).subtype ∘ₗ LinearMap.fst k _ _ -
    (Fil W 1).subtype ∘ₗ LinearMap.snd k _ _

@[simp] lemma dQ_apply (f : (mQ W x₀ 0 hQ).restrictScalars k) (h : Fil W 1) :
    dQ W x₀ hQ (f, h) = resZ W (f : ZRing W) - (h : OvRing W) := rfl

/-- `H⁰(𝒪(O − Q))`. -/
abbrev H0Q := LinearMap.ker (dQ W x₀ hQ)

/-- `H¹(𝒪(O − Q))`. -/
abbrev H1Q := OvRing W ⧸ LinearMap.range (dQ W x₀ hQ)

/-- A function on `D₊Z` with pole order `≤ 1` at `O` is constant. -/
lemma eq_const_of_Fil_one {f : ZRing W} (hf : resZ W f ∈ Fil W 1) :
    f = algebraMap k (ZRing W) ((zBasis W).repr f (0, 0)) := by
  conv_lhs => rw [← (zBasis W).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single ((0 : ℕ), (0 : Fin 3))]
  · rw [zBasis_apply]; simp [Algebra.algebraMap_eq_smul_one]
  · intro p _ hp
    have h := mem_Fil.mp hf (jZ p) (by
      obtain ⟨n, i⟩ := p
      simp only [jZ, wt]
      by_contra hc
      apply hp
      have hi := i.isLt
      have : n = 0 ∧ (i : ℕ) = 0 := by omega
      obtain ⟨rfl, h2⟩ := this
      have : i = 0 := Fin.ext h2
      subst this; rfl)
    rw [repr_resZ W f, Finsupp.mapDomain_apply jZ_injective] at h
    rw [h, zero_smul]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, zero_smul]

lemma algebraMap_mem_Fil_one (c : k) : algebraMap k (OvRing W) c ∈ Fil W 1 := by
  have h1 : (1 : OvRing W) = ovBasis W (0, 0) := by rw [ovBasis_apply, ovY_zero]; simp
  rw [Algebra.algebraMap_eq_smul_one, h1]
  exact Submodule.smul_mem _ _ (basis_mem_Fil _ (by simp [wt]))

/-- **`H⁰(𝒪(O − Q)) = 0`.** -/
theorem H0Q_trivial (a : H0Q W x₀ hQ) : a = 0 := by
  obtain ⟨⟨⟨f, hfm⟩, h⟩, ha⟩ := a
  rw [LinearMap.mem_ker, dQ_apply, sub_eq_zero] at ha
  have hc := eq_const_of_Fil_one W (f := f) (ha ▸ h.2)
  have hf0 : f = 0 := by
    have hev : evQ W x₀ 0 hQ f = 0 := hfm
    rw [hc, evQ_algebraMap] at hev
    rw [hc, hev, map_zero]
  subst hf0
  have hh : h = 0 := Subtype.ext (by rw [← ha]; simp)
  subst hh
  rfl

instance : Subsingleton (H0Q W x₀ hQ) := ⟨fun a b => by rw [H0Q_trivial W x₀ hQ a, H0Q_trivial W x₀ hQ b]⟩

/-- **`H¹(𝒪(O − Q)) = 0`.** -/
theorem range_dQ_eq_top : LinearMap.range (dQ W x₀ hQ) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨⟨a, h⟩, hv⟩ : v ∈ LinearMap.range (dN W 1) := by
    rw [range_dN_eq_top W (le_refl 1)]; trivial
  rw [dN_apply] at hv
  set c := evQ W x₀ 0 hQ a
  have hfm : a - algebraMap k (ZRing W) c ∈ mQ W x₀ 0 hQ := by
    rw [RingHom.mem_ker, map_sub, evQ_algebraMap, sub_self]
  have hh : (h : OvRing W) - algebraMap k (OvRing W) c ∈ Fil W 1 := by
    refine sub_mem ?_ (algebraMap_mem_Fil_one W c)
    exact (SetLike.ext_iff.mp (Mtw_eq_Fil (W := W) 1) _).mp h.2
  refine ⟨(⟨_, hfm⟩, ⟨_, hh⟩), ?_⟩
  rw [dQ_apply, ← hv]
  simp only [map_sub, AlgHom.commutes]
  ring

instance : Subsingleton (H1Q W x₀ hQ) :=
  Submodule.Quotient.subsingleton_iff.mpr (range_dQ_eq_top W x₀ hQ)

/-! ### `λ(𝒪(O − Q))` -/

/-- **`λ(𝒪(O − Q)) = det H⁰ ⊗ (det H¹)^∨`**. -/
abbrev lamQ := DetLine k (H1Q W x₀ hQ) (H0Q W x₀ hQ)

/-- The empty basis of `H¹ = 0`. -/
def h1QBasis : Basis (Fin (finrank k (H1Q W x₀ hQ))) k (H1Q W x₀ hQ) :=
  (Basis.empty (H1Q W x₀ hQ) : Basis (Fin 0) k _).reindex (finCongr finrank_zero_of_subsingleton.symm)

/-- The empty basis of `H⁰ = 0`. -/
def h0QBasis : Basis (Fin (finrank k (H0Q W x₀ hQ))) k (H0Q W x₀ hQ) :=
  (Basis.empty (H0Q W x₀ hQ) : Basis (Fin 0) k _).reindex (finCongr finrank_zero_of_subsingleton.symm)

/-- The canonical generator of `λ(𝒪(O − Q))`: both cohomology groups vanish. -/
def lamQGen : lamQ W x₀ hQ := gen (h1QBasis W x₀ hQ) (h0QBasis W x₀ hQ)

/-- **`λ(𝒪(O − Q))` is free of rank one** on `lamQGen`. -/
def lamQBasis : Basis (Fin 1) k (lamQ W x₀ hQ) := genBasis (h1QBasis W x₀ hQ) (h0QBasis W x₀ hQ)

/-! ### The restriction sequence `0 → 𝒪(O − Q) → 𝒪(O) → k_Q → 0` on `H⁰` -/

/-- `H⁰(𝒪(O)) → O(O)|_Q = k`, `s ↦ s(Q)`. -/
def evH0 : H0N W 1 →ₗ[k] k where
  toFun a := evQ W x₀ 0 hQ (a : ZRing W × Mtw W 1).1
  map_add' a b := by simp
  map_smul' c a := by
    simp only [Submodule.coe_smul, Prod.smul_fst, RingHom.id_apply, smul_eq_mul]
    rw [Algebra.smul_def, map_mul, evQ_algebraMap]

/-- **`H⁰(𝒪(O)) ≅ k_Q`**: the constants restrict isomorphically to `Q`. With `H⁰(𝒪(O − Q)) = 0`
and `H¹(𝒪(O − Q)) = H¹(𝒪(O)) = 0`, this is the long exact sequence of
`0 → 𝒪(O − Q) → 𝒪(O) → k_Q → 0`. -/
theorem evH0_bijective : Function.Bijective (evH0 W x₀ hQ) := by
  constructor
  · intro a b hab
    have key : ∀ a : H0N W 1, (a : ZRing W × Mtw W 1).1 =
        algebraMap k (ZRing W) (evH0 W x₀ hQ a) := by
      intro a
      obtain ⟨⟨f, h⟩, ha⟩ := a
      rw [mem_H0N] at ha
      have hF : resZ W f ∈ Fil W 1 := by
        rw [ha]; exact (SetLike.ext_iff.mp (Mtw_eq_Fil (W := W) 1) _).mp h.2
      have hc := eq_const_of_Fil_one W hF
      show f = algebraMap k (ZRing W) (evQ W x₀ 0 hQ f)
      conv_rhs => rw [hc, evQ_algebraMap]
      exact hc
    obtain ⟨⟨f, h⟩, ha⟩ := a
    obtain ⟨⟨f', h'⟩, hb⟩ := b
    have e1 := key ⟨(f, h), ha⟩
    have e2 := key ⟨(f', h'), hb⟩
    have hff : f = f' := by rw [show f = _ from e1, show f' = _ from e2, hab]
    subst hff
    rw [mem_H0N] at ha hb
    have : h = h' := Subtype.ext (ha.symm.trans hb)
    subst this; rfl
  · intro c
    have hm : algebraMap k (OvRing W) c ∈ Mtw W 1 := by
      rw [Mtw_eq_Fil]; exact_mod_cast algebraMap_mem_Fil_one W c
    refine ⟨⟨(algebraMap k (ZRing W) c, ⟨_, hm⟩), ?_⟩, ?_⟩
    · rw [mem_H0N]; exact AlgHom.commutes _ c
    · exact evQ_algebraMap W x₀ 0 hQ c

end Bundle

/-! ### A base with such a section -/

/-- `ℤ[a₁, a₂, a₄, x₀]`. -/
abbrev RQ := MvPolynomial (Fin 4) ℤ

/-- **The universal Weierstrass curve with a smooth section `Q = (x₀, 0)`**: `a₃ = 1 − a₁x₀`
(so `∂F/∂y(Q) = a₁x₀ + a₃ = 1`) and `a₆ = −(x₀³ + a₂x₀² + a₄x₀)`. -/
def WQ : WeierstrassCurve RQ where
  a₁ := MvPolynomial.X 0
  a₂ := MvPolynomial.X 1
  a₃ := 1 - MvPolynomial.X 0 * MvPolynomial.X 3
  a₄ := MvPolynomial.X 2
  a₆ := -(MvPolynomial.X 3 ^ 3 + MvPolynomial.X 1 * MvPolynomial.X 3 ^ 2 +
    MvPolynomial.X 2 * MvPolynomial.X 3)

lemma WQ_point : (0 : RQ) ^ 2 + WQ.a₁ * MvPolynomial.X 3 * 0 + WQ.a₃ * 0 =
    MvPolynomial.X 3 ^ 3 + WQ.a₂ * MvPolynomial.X 3 ^ 2 + WQ.a₄ * MvPolynomial.X 3 + WQ.a₆ := by
  simp only [WQ]; ring

/-- **`H⁰ = H¹ = 0` for `𝒪(O − Q)` on the universal pointed curve.** -/
theorem WQ_cohomology :
    (∀ a : H0Q WQ (MvPolynomial.X 3) WQ_point, a = 0) ∧
      LinearMap.range (dQ WQ (MvPolynomial.X 3) WQ_point) = ⊤ :=
  ⟨H0Q_trivial _ _ _, range_dQ_eq_top _ _ _⟩

end ArithCoh.UniversalWeierstrass
