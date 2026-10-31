module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Alternating.Curry
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Complex.Basic

/-!
# Hermitian metrics on determinant lines `λ(V, W) = Λ^{top} V ⊗ Λ^{top} W`

Linear algebra for Faltings' Theorem 1 (p.395): `λ(RΓ(X, O(D))) = Λ^{top} L(D) ⊗ Λ^{top} Ω(D)`
(`H¹(O(D)) ≅ Ω(D)^∨` by Serre duality, so `Λ H¹(O(D))^{⊗ −1} ≅ Λ Ω(D)`).

A hermitian metric on the complex line `Λ^{top} V ⊗ Λ^{top} W` is a positive multiple of
`∧v ⊗ ∧w ↦ |det v| · |det w|` (determinants in fixed bases). We never form the exterior powers:
the norm of `∧v ⊗ ∧w` is the number `a · volAbs v · volAbs w`, for families `v : Fin n → V`,
`w : Fin m → W` (zero unless `n`, `m` are the dimensions, as `∧` of too few or too many vectors
is not an element of the top power, resp. is zero).

* `volAbs v = |det v|` in the basis `Module.finBasis`; `volAbs_eq_basis` (any other basis changes it
  by a positive constant); `volAbs_map` (a linear isomorphism multiplies it by a positive constant).
* **`volAbs_cons`**: for a codimension-one subspace `V' = ker ℓ ↪ V`,
  `|det (f, v')| = K · |det v'| · |ℓ f|` with `K > 0`. This is the determinant isomorphism
  `Λ^{top} V ≅ Λ^{top} V' ⊗ (V / V')` of the exact sequence `0 → V' → V → ℂ → 0`.
* **`lJump_iff`**, **`omegaJump_iff`**: the two jump cases of the insertion isomorphism
  `λ(D) ≅ λ(D − P) ⊗ O(D)[P]` of Theorem 1 (iii). For given fibre weight `κ > 0` (the norm of the
  fibre element of leading coefficient `1`), the insertion isomorphism is an isometry for the
  metrics `a` on `λ(D)` and `b` on `λ(D − P)` **iff** `a = c · b`, for one explicit `c > 0`
  depending only on the linear data and `κ`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Module

namespace ArithCoh.Theta.LambdaLine

section Vol

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- `|det v|` in the fixed basis `Module.finBasis ℂ V`; `0` for families of the wrong length. -/
def volAbs {n : ℕ} (v : Fin n → V) : ℝ :=
  if h : n = finrank ℂ V then ‖(finBasis ℂ V).det (v ∘ Fin.cast h.symm)‖ else 0

theorem volAbs_of_ne {n : ℕ} (v : Fin n → V) (h : n ≠ finrank ℂ V) : volAbs v = 0 :=
  dif_neg h

theorem volAbs_self (v : Fin (finrank ℂ V) → V) : volAbs v = ‖(finBasis ℂ V).det v‖ := by
  rw [volAbs, dif_pos rfl]
  rfl

theorem volAbs_nonneg {n : ℕ} (v : Fin n → V) : 0 ≤ volAbs v := by
  unfold volAbs
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

theorem volAbs_finBasis : volAbs (⇑(finBasis ℂ V)) = 1 := by
  rw [volAbs_self, Basis.det_self, norm_one]

/-- A change of basis multiplies `volAbs` by a positive constant. -/
theorem volAbs_eq_basis (b : Basis (Fin (finrank ℂ V)) ℂ V) (v : Fin (finrank ℂ V) → V) :
    volAbs v = volAbs (⇑b) * ‖b.det v‖ := by
  have h := congrArg (fun F => F v) ((finBasis ℂ V).det.eq_smul_basis_det b)
  simp only [AlternatingMap.smul_apply, smul_eq_mul] at h
  rw [volAbs_self, volAbs_self, h, norm_mul]

theorem volAbs_basis_pos (b : Basis (Fin (finrank ℂ V)) ℂ V) : 0 < volAbs (⇑b) := by
  rw [volAbs_self]
  exact norm_pos_iff.2 ((finBasis ℂ V).isUnit_det b).ne_zero

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- **A linear isomorphism multiplies `volAbs` by a positive constant.** -/
theorem volAbs_map (T : V ≃ₗ[ℂ] W) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (v : Fin n → V), volAbs (T ∘ v) = c * volAbs v := by
  have hr : finrank ℂ V = finrank ℂ W := T.finrank_eq
  set b : Basis (Fin (finrank ℂ W)) ℂ W := ((finBasis ℂ V).reindex (finCongr hr)).map T
  refine ⟨volAbs (⇑b), volAbs_basis_pos b, fun n v => ?_⟩
  by_cases hn : n = finrank ℂ V
  · subst hn
    have hW : volAbs (T ∘ v) = volAbs ((T ∘ v) ∘ Fin.cast hr.symm) := by
      rw [volAbs, dif_pos hr, volAbs_self]
    rw [hW, volAbs_eq_basis b, Basis.det_map, Basis.det_reindex, volAbs_self v]
    congr 3
    funext k
    simp
  · rw [volAbs_of_ne v hn, volAbs_of_ne _ (by rw [← hr]; exact hn), mul_zero]

end Vol

section Cons

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']

omit [FiniteDimensional ℂ V] in
theorem exists_eq_one {ℓ : V →ₗ[ℂ] ℂ} (hℓ : ℓ ≠ 0) : ∃ f₀ : V, ℓ f₀ = 1 := by
  obtain ⟨x, hx⟩ : ∃ x, ℓ x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hℓ (LinearMap.ext h)
  exact ⟨(ℓ x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩

omit [FiniteDimensional ℂ V'] in
theorem finrank_eq_succ_of_ker {i : V' →ₗ[ℂ] V} {ℓ : V →ₗ[ℂ] ℂ} (hi : Function.Injective i)
    (hker : LinearMap.range i = LinearMap.ker ℓ) (hℓ : ℓ ≠ 0) :
    finrank ℂ V = finrank ℂ V' + 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
  have hrange : LinearMap.range ℓ = ⊤ := by
    obtain ⟨f₀, hf₀⟩ := exists_eq_one hℓ
    refine LinearMap.range_eq_top.2 fun c => ⟨c • f₀, ?_⟩
    rw [map_smul, hf₀, smul_eq_mul, mul_one]
  rw [hrange, finrank_top, finrank_self, ← hker, LinearMap.finrank_range_of_inj hi] at hrn
  omega

/-- **The determinant isomorphism of `0 → V' → V → ℂ → 0`**: for `V' = ker ℓ` (embedded by `i`),
`|det (f, v')| = K · |det v'| · |ℓ f|` for one constant `K > 0`. -/
theorem volAbs_cons {i : V' →ₗ[ℂ] V} {ℓ : V →ₗ[ℂ] ℂ} (hi : Function.Injective i)
    (hker : LinearMap.range i = LinearMap.ker ℓ) (hℓ : ℓ ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (v' : Fin n → V') (f : V),
      volAbs (Fin.cons f (i ∘ v') : Fin (n + 1) → V) = K * volAbs v' * ‖ℓ f‖ := by
  classical
  have hdim := finrank_eq_succ_of_ker hi hker hℓ
  obtain ⟨f₀, hf₀⟩ := exists_eq_one hℓ
  set b' := finBasis ℂ V'
  have hspan : ∀ y : V', i y ∈ Submodule.span ℂ (Set.range (i ∘ ⇑b')) := by
    intro y
    rw [Set.range_comp, ← Submodule.map_span, b'.span_eq]
    exact ⟨y, trivial, rfl⟩
  have hspan' : Submodule.span ℂ (Set.range (i ∘ ⇑b')) = LinearMap.ker ℓ := by
    rw [Set.range_comp, ← Submodule.map_span, b'.span_eq, Submodule.map_top, hker]
  have hli : LinearIndependent ℂ (Fin.cons f₀ (i ∘ ⇑b') : Fin (finrank ℂ V' + 1) → V) := by
    rw [linearIndependent_fin_cons]
    refine ⟨b'.linearIndependent.map' i (LinearMap.ker_eq_bot.2 hi), ?_⟩
    rw [hspan']
    intro h
    rw [LinearMap.mem_ker, hf₀] at h
    exact one_ne_zero h
  have hcard : Fintype.card (Fin (finrank ℂ V' + 1)) = finrank ℂ V := by
    rw [Fintype.card_fin, hdim]
  set B₀ := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB₀ : ⇑B₀ = Fin.cons f₀ (i ∘ ⇑b') := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  -- `B₀.det (f, i ∘ v') = ℓ f · det_{b'} v'`
  have hdet : ∀ (v' : Fin (finrank ℂ V') → V') (f : V),
      B₀.det (Fin.cons f (i ∘ v')) = ℓ f * b'.det v' := by
    intro v' f
    have hA := ((B₀.det.curryLeft f).compLinearMap i).eq_smul_basis_det b'
    have hv : B₀.det (Fin.cons f (i ∘ v')) = B₀.det (Fin.cons f (i ∘ ⇑b')) * b'.det v' :=
      congrArg (fun F => F v') hA
    rw [hv]
    congr 1
    -- `f = ℓ f • f₀ + i y`
    have hk : f - ℓ f • f₀ ∈ LinearMap.ker ℓ := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hf₀, smul_eq_mul, mul_one, sub_self]
    rw [← hker] at hk
    obtain ⟨y, hy⟩ := hk
    have hf : f = ℓ f • f₀ + i y := by rw [hy]; abel
    have hlin := (B₀.det.curryLeft).map_add (ℓ f • f₀) (i y)
    have hsm := (B₀.det.curryLeft).map_smul (ℓ f) f₀
    have h1 : B₀.det (Fin.cons (ℓ f • f₀ + i y) (i ∘ ⇑b')) =
        B₀.det (Fin.cons (ℓ f • f₀) (i ∘ ⇑b')) + B₀.det (Fin.cons (i y) (i ∘ ⇑b')) :=
      congrArg (fun F => F (i ∘ ⇑b')) hlin
    have h2 : B₀.det (Fin.cons (ℓ f • f₀) (i ∘ ⇑b')) = ℓ f * B₀.det (Fin.cons f₀ (i ∘ ⇑b')) :=
      congrArg (fun F => F (i ∘ ⇑b')) hsm
    have hzero : B₀.det (Fin.cons (i y) (i ∘ ⇑b')) = 0 := by
      apply AlternatingMap.map_linearDependent
      intro hlin'
      have := (linearIndependent_fin_cons.1 hlin').2
      exact this (hspan y)
    have hone : B₀.det (Fin.cons f₀ (i ∘ ⇑b')) = 1 := by
      rw [← hB₀, Basis.det_self]
    rw [hf, h1, h2, hzero, hone, add_zero, mul_one]
    -- recompute `ℓ (ℓ f • f₀ + i y) = ℓ f`
    have hiy : ℓ (i y) = 0 := by
      have : i y ∈ LinearMap.ker ℓ := hker ▸ ⟨y, rfl⟩
      exact this
    rw [map_add, map_smul, hf₀, hiy, smul_eq_mul, mul_one, add_zero]
  refine ⟨volAbs (⇑B₀), ?_, fun n v' f => ?_⟩
  · have : finrank ℂ V' + 1 = finrank ℂ V := hdim.symm
    have hpos : 0 < volAbs (⇑B₀) := by
      rw [volAbs, dif_pos this]
      refine norm_pos_iff.2 ?_
      have hb := (finBasis ℂ V).isUnit_det (B₀.reindex (finCongr this))
      have hrw : ⇑(B₀.reindex (finCongr this)) = ⇑B₀ ∘ Fin.cast this.symm := by
        funext k; simp [Basis.reindex_apply]
      rw [hrw] at hb
      exact hb.ne_zero
    exact hpos
  · by_cases hn : n = finrank ℂ V'
    · subst hn
      have hdimV : finrank ℂ V' + 1 = finrank ℂ V := hdim.symm
      -- transfer `volAbs` on `V` to the basis `B₀` (indexed by `Fin (finrank V' + 1)`)
      have hgen : ∀ u : Fin (finrank ℂ V' + 1) → V, volAbs u = volAbs (⇑B₀) * ‖B₀.det u‖ := by
        intro u
        set B₁ := B₀.reindex (finCongr hdimV)
        have hu : volAbs u = volAbs (u ∘ Fin.cast hdimV.symm) := by
          rw [volAbs, dif_pos hdimV, volAbs_self]
        have hB : volAbs (⇑B₀) = volAbs (⇑B₁) := by
          rw [volAbs, dif_pos hdimV, volAbs_self]
          congr 2
          funext k; simp [B₁, Basis.reindex_apply]
        rw [hu, hB, volAbs_eq_basis B₁, Basis.det_reindex]
        congr 3
      rw [hgen, hdet, volAbs_self, norm_mul]
      change volAbs ⇑B₀ * (‖ℓ f‖ * ‖(finBasis ℂ V').det v'‖) = _
      ring
    · have hn' : n + 1 ≠ finrank ℂ V := by rw [hdim]; omega
      rw [volAbs_of_ne _ hn', volAbs_of_ne v' hn, mul_zero, zero_mul]

end Cons

section Jumps

variable {V V' W W' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']

/-- **Theorem 1 (iii), the `L`-jump case.** `V' = L(D − P) ↪ V = L(D)` of codimension one (cut out
by the leading coefficient `ℓ` at `P`), `e : Ω(D) ≅ Ω(D − P)`, fibre weight `κ > 0`. The insertion
isomorphism `λ(D) ≅ λ(D − P) ⊗ O(D)[P]`, `∧(f, v') ⊗ ∧w ↦ (∧v' ⊗ ∧(e w)) ⊗ (ℓ f)`, is an isometry
for the metrics `a` on `λ(D)` and `b` on `λ(D − P)` iff `a = c · b`. -/
theorem lJump_iff {i : V' →ₗ[ℂ] V} {ℓ : V →ₗ[ℂ] ℂ} (hi : Function.Injective i)
    (hker : LinearMap.range i = LinearMap.ker ℓ) (hℓ : ℓ ≠ 0) (e : W ≃ₗ[ℂ] W') {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ,
      (∀ (n m : ℕ) (v' : Fin n → V') (f : V) (w : Fin m → W),
        a * volAbs (Fin.cons f (i ∘ v') : Fin (n + 1) → V) * volAbs w =
          b * volAbs v' * volAbs (e ∘ w) * κ * ‖ℓ f‖) ↔ a = c * b := by
  obtain ⟨K, hK, hcons⟩ := volAbs_cons hi hker hℓ
  obtain ⟨Ke, hKe, hmap⟩ := volAbs_map e
  refine ⟨Ke * κ / K, by positivity, fun a b => ⟨fun h => ?_, fun h n m v' f w => ?_⟩⟩
  · obtain ⟨f₀, hf₀⟩ := exists_eq_one hℓ
    have h1 := h _ _ (⇑(finBasis ℂ V')) f₀ (⇑(finBasis ℂ W))
    rw [hcons, hmap, volAbs_finBasis, volAbs_finBasis, hf₀, norm_one] at h1
    field_simp
    linarith
  · rw [hcons, hmap, h]
    field_simp

/-- **Theorem 1 (iii), the `Ω`-jump case.** `i : L(D − P) ≅ L(D)`, `W' = Ω(D) ↪ W = Ω(D − P)` of
codimension one (cut out by the residue-type leading coefficient `r` at `P`), fibre weight `κ`.
The insertion isomorphism is an isometry for `a` on `λ(D)` and `b` on `λ(D − P)`, i.e.
`b · |det v| · |det (ω, w)| · κ = a · |det (i v)| · |det w| · |r ω|`, iff `a = c · b`. -/
theorem omegaJump_iff (i : V' ≃ₗ[ℂ] V) {j : W' →ₗ[ℂ] W} {r : W →ₗ[ℂ] ℂ}
    (hj : Function.Injective j) (hker : LinearMap.range j = LinearMap.ker r) (hr : r ≠ 0) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ,
      (∀ (n m : ℕ) (v : Fin n → V') (w : Fin m → W') (ω : W),
        b * volAbs v * volAbs (Fin.cons ω (j ∘ w) : Fin (m + 1) → W) * κ =
          a * volAbs (i ∘ v) * volAbs w * ‖r ω‖) ↔ a = c * b := by
  obtain ⟨K, hK, hcons⟩ := volAbs_cons hj hker hr
  obtain ⟨Ki, hKi, hmap⟩ := volAbs_map i
  refine ⟨K * κ / Ki, by positivity, fun a b => ⟨fun h => ?_, fun h n m v w ω => ?_⟩⟩
  · obtain ⟨ω₀, hω₀⟩ := exists_eq_one hr
    have h1 := h _ _ (⇑(finBasis ℂ V')) (⇑(finBasis ℂ W')) ω₀
    rw [hcons, hmap, volAbs_finBasis, volAbs_finBasis, hω₀, norm_one] at h1
    field_simp
    linarith
  · rw [hcons, hmap, h]
    field_simp

end Jumps

end ArithCoh.Theta.LambdaLine
