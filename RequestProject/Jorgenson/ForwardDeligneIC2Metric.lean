module

public import RequestProject.Jorgenson.ForwardDeligneBottChernCurve

/-!
# Deligne §10: the metric on `IC²(E)` and its curvature (10.4.1)

Let `f : X → S` be a smooth projective family of curves and `(E, h)` a metrized bundle with a
filtration `F` by subbundles with line quotients `gr₀, …, gr_{r−1}` (`E_{≤k}` = the part
with quotients `gr₀,…,gr_{k−1}`). Deligne (10.3) puts on

  `I_{X/S} c²(E) ≅ ⊗_{i<j} ⟨grᵢ, grⱼ⟩`

the metric `g^F`: the product of the Deligne-pairing metrics corrected by the Bott–Chern
exponent, obtained by repeated use of 10.2 (i)–(ii): at the step
`0 → E_{≤k} → E_{≤k+1} → gr_k → 0`, `‖x‖² = ‖y‖² e^{a_k}` with `a_k = −∫_{X/S} δ²_k`.

**Sign.** The TeX gives `a = +(1/2πi)∫δ²` in (10.2.1) but `a_F = −(1/2πi)∫δ²_F` in 10.3; the
extra `1/2πi` cannot be right either (`δ²` is already a real `(1,1)`-form, (10.1.1)). We fix
the normalization by the requirement (10.4.1) itself, with Deligne's conventions
`c¹(L, ‖·‖) = (1/2πi) d'd'' log‖s‖²` (so that `(1/2πi)d'd'' log|z|² = −δ₀` as in
`poincareLelong_chart` gives `c¹ = (1/2πi)d'd''log‖s‖² + [div s]`, and (5.3.1) gives
`c¹(det g) = c¹(det h) + (1/2πi)d'd''δ¹`, which is (5.2.7)), and `c² = … − (1/2πi)d'd''δ²`
(10.1). These force `a_k = −∫_{X/S} δ²_k`; with `+` (10.4.1) fails by `2·ddc ∫δ²`.

## Model

All objects are differential forms on `S` or on the total space `X ×_S` (any additive groups),
with the operations Deligne uses (`FamilyForms`): `ddc = (1/2πi)d'd''` on `S` and on the
total space, the wedge product of `(1,1)`-forms, and fibre integration `∫_{X/S}` in the two
relevant degrees, satisfying Stokes (`∫_{X/S} ddc η = ddc ∫_{X/S} η`, `X/S` proper without
boundary). A metrized line on `S` is given by the log squared length `φ = log‖s‖²` of a local
frame; its first Chern form is `c¹ = ddc φ` (Deligne's convention `‖·‖_{h+a} = ‖·‖_h e^a`;
see the sign discussion above).

The inputs are exactly Deligne's (each a named field of `FiltrationData`):
* `pair_curvature` — the curvature of the Deligne pairing metric (1.5.1):
  `c¹⟨grᵢ, grⱼ⟩ = ∫_{X/S} c¹(grᵢ) c¹(grⱼ)`;
* `bottChern_step` — (10.1), i.e. (5.2.8) in degree two at each step, with `c²(line) = 0`
  and `c¹(E_{≤k}) = Σ_{i<k} c¹(grᵢ)` (degree-one additivity, `delta1Ext_induced_quotient`):
  `c²(E_{≤k+1}) = c²(E_{≤k}) + c¹(E_{≤k}) c¹(gr_k) − ddc δ²_k`.
The Bott–Chern forms `δ²_k` are, on a chart of a fibre, the concrete
`(1/2πi)Tr(α*α)` of `ForwardDeligneBottChernCurve` (`delta2Coeff_eq`).

## Proved
* `c2_closed` — `c²(E) = Σ_{i<j} c¹(grᵢ)c¹(grⱼ) − ddc δ²_F`, `δ²_F = Σ_k δ²_k`.
* `ic2LogNorm` — the definition of `g^F` (log squared length of `⊗⟨ℓᵢ,ℓⱼ⟩`), and
  `ic2LogNorm_succ` — 10.2(ii) for the last step (with `⟨det E_{≤k}, gr_k⟩ = ⊗_{i<k}⟨grᵢ,gr_k⟩`
  isometrically, the bimultiplicativity of (1.5.1), cf. `delignePairingLog_add_left`);
  `ic2LogNorm_rankOne` — 10.2(i): for a line bundle the canonical trivialization has norm 1.
* `ic2_curvature` — **Lemma 10.4 (10.4.1)**: `c¹(I_{X/S}c²(E), g^F) = ∫_{X/S} c²(E, h)`.
* `ic2_curvature_rankTwo` — the rank-two case spelled out.
* `ic2NormSq` / `ic2NormSq_smul` — the induced norm on the line `IC²(E)` itself.
-/

@[expose] public noncomputable section

open Finset
open scoped Matrix ComplexOrder

namespace ArithCoh.Jorgenson.DeligneIC2

/-- The form calculus of a family of curves `X → S` used in Deligne §10. -/
structure FamilyForms (Fun Ω11S Ω11 Ω22 : Type*) [AddCommGroup Fun] [AddCommGroup Ω11S]
    [AddCommGroup Ω11] [AddCommGroup Ω22] where
  /-- `(1/2πi) d'd''` on functions on `S`. -/
  ddcS : Fun →+ Ω11S
  /-- `(1/2πi) d'd''` from `(1,1)`- to `(2,2)`-forms on the total space. -/
  ddc : Ω11 →+ Ω22
  /-- Wedge product of `(1,1)`-forms on the total space. -/
  wedge : Ω11 →+ Ω11 →+ Ω22
  /-- Fibre integration of `(1,1)`-forms: a function on `S`. -/
  int11 : Ω11 →+ Fun
  /-- Fibre integration of `(2,2)`-forms: a `(1,1)`-form on `S`. -/
  int22 : Ω22 →+ Ω11S
  /-- Stokes: fibre integration commutes with `d'd''` (fibres are closed). -/
  stokes : ∀ η, int22 (ddc η) = ddcS (int11 η)

variable {Fun Ω11S Ω11 Ω22 : Type*} [AddCommGroup Fun] [AddCommGroup Ω11S]
  [AddCommGroup Ω11] [AddCommGroup Ω22]

/-- First Chern form of a metrized line on `S` from the log squared length of a frame. -/
def FamilyForms.c1 (T : FamilyForms Fun Ω11S Ω11 Ω22) (φ : Fun) : Ω11S := T.ddcS φ

/-- A metrized bundle with a filtration with line quotients `gr₀,…,gr_{r−1}`, in Deligne's
data: Chern forms of the quotients (induced metrics), the second Chern forms of the
partial bundles `E_{≤k}`, the step Bott–Chern forms `δ²_k`, and the log squared lengths of
the pairing frames `⟨ℓᵢ, ℓⱼ⟩`. -/
structure FiltrationData (T : FamilyForms Fun Ω11S Ω11 Ω22) (r : ℕ) where
  c1 : ℕ → Ω11
  c2 : ℕ → Ω22
  delta2 : ℕ → Ω11
  pairLog : ℕ → ℕ → Fun
  /-- `E_{≤0} = 0`. -/
  c2_zero : c2 0 = 0
  /-- (10.1) at step `k`: `0 → E_{≤k} → E_{≤k+1} → gr_k → 0`, `c²(gr_k) = 0`,
  `c¹(E_{≤k}) = Σ_{i<k} c¹(grᵢ)`. -/
  bottChern_step : ∀ k < r,
    c2 (k + 1) = c2 k + T.wedge (∑ i ∈ range k, c1 i) (c1 k) - T.ddc (delta2 k)
  /-- Curvature of the Deligne pairing metric (1.5.1): `c¹⟨grᵢ,grⱼ⟩ = ∫ c¹(grᵢ) c¹(grⱼ)`. -/
  pair_curvature : ∀ i j, T.c1 (pairLog i j) = T.int22 (T.wedge (c1 i) (c1 j))

variable {T : FamilyForms Fun Ω11S Ω11 Ω22}

namespace FiltrationData

variable {r : ℕ} (E : FiltrationData T r)

/-- Pairs `i < j < k`, summed: `Σ_{j<k} Σ_{i<j} F i j`. -/
def pairSum {M : Type*} [AddCommMonoid M] (k : ℕ) (F : ℕ → ℕ → M) : M :=
  ∑ j ∈ range k, ∑ i ∈ range j, F i j

theorem pairSum_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (F : ℕ → ℕ → M) :
    pairSum (k + 1) F = pairSum k F + ∑ i ∈ range k, F i k := by
  simp [pairSum, sum_range_succ]

/-- **Iterated (10.1).** `c²(E_{≤k}) = Σ_{i<j<k} c¹(grᵢ)c¹(grⱼ) − ddc(Σ_{l<k} δ²_l)`. -/
theorem c2_closed : ∀ k ≤ r,
    E.c2 k = pairSum k (fun i j => T.wedge (E.c1 i) (E.c1 j)) -
      T.ddc (∑ l ∈ range k, E.delta2 l)
  | 0, _ => by simp [E.c2_zero, pairSum]
  | k + 1, hk => by
    rw [E.bottChern_step k (by omega), c2_closed k (by omega), pairSum_succ, sum_range_succ,
      map_add, map_sum]
    have hw : T.wedge (∑ i ∈ range k, E.c1 i) (E.c1 k) = ∑ i ∈ range k, T.wedge (E.c1 i) (E.c1 k) := by
      rw [map_sum, AddMonoidHom.finset_sum_apply]
    rw [hw]
    abel

/-- **Definition of `g^F` (10.3).** The log squared length, for `g^F`, of the generator
`⊗_{i<j<k}⟨ℓᵢ,ℓⱼ⟩` of `IC²(E_{≤k})`: the pairing metrics corrected by the Bott–Chern
exponent `a_F = −∫_{X/S} δ²_F`. -/
def ic2LogNorm (k : ℕ) : Fun :=
  pairSum k E.pairLog - T.int11 (∑ l ∈ range k, E.delta2 l)

/-- **10.2(ii)** at the last step: `‖x‖² = ‖y‖² e^{a_k}`, `a_k = −∫_{X/S} δ²_k`, where `y` is the generator of
`IC²(E_{≤k}) ⊗ IC²(gr_k) ⊗ ⟨det E_{≤k}, gr_k⟩` and `log‖⟨det E_{≤k}, gr_k⟩‖ =
Σ_{i<k} log‖⟨grᵢ, gr_k⟩‖` (`IC²(gr_k) ≅ ℂ` with norm 1). -/
theorem ic2LogNorm_succ (k : ℕ) :
    E.ic2LogNorm (k + 1) =
      E.ic2LogNorm k + 0 + ∑ i ∈ range k, E.pairLog i k - T.int11 (E.delta2 k) := by
  simp only [ic2LogNorm, pairSum_succ, sum_range_succ, map_add]
  abel

/-- **10.2(i).** For a line bundle (`r = 1`, `δ²₀ = δ(g;0,g) = 0` by (5.2.6)) the canonical
trivialization `IC²(L) ≅ ℂ` has norm `1`. -/
theorem ic2LogNorm_rankOne (h0 : E.delta2 0 = 0) : E.ic2LogNorm 1 = 0 := by
  simp [ic2LogNorm, pairSum, h0]

/-- **Lemma 10.4, (10.4.1).** `c¹(I_{X/S}c²(E), g^F) = ∫_{X/S} c²(E, h)`. -/
theorem ic2_curvature : T.c1 (E.ic2LogNorm r) = T.int22 (E.c2 r) := by
  rw [E.c2_closed r le_rfl, FamilyForms.c1, ic2LogNorm, map_sub, map_sub, T.stokes]
  have h : T.ddcS (pairSum r E.pairLog) =
      T.int22 (pairSum r fun i j => T.wedge (E.c1 i) (E.c1 j)) := by
    simp only [pairSum, map_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [← E.pair_curvature, FamilyForms.c1]
  rw [h]

end FiltrationData

/-- **(10.4.1), rank two.** For `0 → L → E → M → 0` (`r = 2`, `δ²₀ = 0`):
`c¹(IC²(E), g) = c¹⟨L,M⟩ − ddc ∫ δ² = ∫ c²(E,h)`. -/
theorem ic2_curvature_rankTwo (E : FiltrationData T 2) :
    T.c1 (E.pairLog 0 1 - T.int11 (E.delta2 0 + E.delta2 1)) = T.int22 (E.c2 2) := by
  have h := E.ic2_curvature
  simp only [FiltrationData.ic2LogNorm, FiltrationData.pairSum, sum_range_succ, range_zero,
    sum_empty, zero_add] at h
  exact h

/-- The induced norm on the line `IC²(E)` itself: `‖c · x_F‖² = |c|² e^{log‖x_F‖²}` at a
point of `S` where the log squared length of the generator `x_F` is `φ`. -/
def ic2NormSq (φ : ℝ) (c : ℂ) : ℝ := Complex.normSq c * Real.exp φ

theorem ic2NormSq_smul (φ : ℝ) (z c : ℂ) :
    ic2NormSq φ (z * c) = Complex.normSq z * ic2NormSq φ c := by
  simp [ic2NormSq, Complex.normSq_mul, mul_assoc]

/-- 10.2(ii) for norms: if the generators' log lengths differ by the Bott–Chern exponent `a`,
then `‖x‖² = ‖y‖² e^a` for corresponding elements. -/
theorem ic2NormSq_extension (φy a : ℝ) (c : ℂ) :
    ic2NormSq (φy + a) c = ic2NormSq φy c * Real.exp a := by
  simp [ic2NormSq, Real.exp_add, mul_assoc]

/-! ### The concrete exponent on one fibre chart -/

open ArithCoh.Jorgenson.DeligneBottChern in
/-- On one fibre chart, for a rank-two extension in a holomorphic adapted frame with Gram
matrix family `[[A, B], [B̄, D]]` (`A, B, D : ℂ → ℂ`, i.e. `1 × 1` blocks), the exponent of
10.2(ii) is the concrete `−∫ δ²` (`bottChernExponent` is `∫ δ²`), which is `≥ 0`: the `IC²`
norm dominates the pairing norm. -/
theorem ic2_exponent_chart_nonpos (μ : MeasureTheory.Measure ℂ)
    {A : ℂ → Matrix (Fin 1) (Fin 1) ℂ} {B : ℂ → Matrix (Fin 1) (Fin 1) ℂ}
    {D : ℂ → Matrix (Fin 1) (Fin 1) ℂ}
    (hG : ∀ z, (Matrix.fromBlocks (A z) (B z) (B z)ᴴ (D z)).PosDef) (φ : ℝ) (c : ℂ) :
    ic2NormSq φ c ≤ ic2NormSq (φ - bottChernExponent μ A B D) c := by
  rw [sub_eq_add_neg, ic2NormSq_extension]
  have h1 := bottChernExponent_nonpos μ hG
  have h2 : 1 ≤ Real.exp (-bottChernExponent μ A B D) := Real.one_le_exp_iff.mpr (by linarith)
  have h3 : 0 ≤ ic2NormSq φ c := mul_nonneg (Complex.normSq_nonneg _) (Real.exp_pos _).le
  nlinarith

end ArithCoh.Jorgenson.DeligneIC2
