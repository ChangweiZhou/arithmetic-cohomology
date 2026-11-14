module

public import RequestProject.Jorgenson.ForwardDeligneIC2Independence

/-!
# Deligne §10.2: the well-defined metric on `IC²(E)`, exact sequences, functoriality

Continuation of `ForwardDeligneIC2Metric` and `ForwardDeligneIC2Independence` (same abstract
`FamilyForms` / `FiltrationData` model, same sign `a_k = −∫_{X/S} δ²_k`).

## Proved
* `pairSum_add` and `ic2LogNorm_exact` — **10.2(ii) for `g^F`, for a filtration compatible
  with `0 → E' → E → E'' → 0`** (`F` = `F'` on `E'` followed by `F''` on `E''`):
  `log g^F(E) = log g^{F'}(E') + log g^{F''}(E'') + log‖⟨det E', det E''⟩‖ − ∫_{X/S} δ²(h;h',h'')`
  under `IC²(E) ≅ IC²(E') ⊗ IC²(E'') ⊗ ⟨det E', det E''⟩` (the latter pairing identified with
  `⊗_{i,j}⟨gr'ᵢ, gr''ⱼ⟩` isometrically, bimultiplicativity of (1.5.1)).
* `ic2LogNorm_directSum` — orthogonal direct sums (`∫ δ²(h;h',h'') = 0`, cf.
  `bottChernExponent_split`).
* `FiltrationFamily.ic2Metric` and its properties — **Theorem 10.2**: once `u(F,G) = 0`
  (`FiltrationFamily.logNorm_indep`), the metric `g = g^F` on `IC²(E)` is defined independently
  of `F`; `ic2Metric_eq` (independence), `ic2Metric_curvature` (10.4.1 for `g`),
  `ic2Metric_rankOne` (10.2(i)), `ic2Metric_exact` (10.2(ii) for `g`, computed with any
  filtration compatible with the sequence, "independently of the filtration", 9.6/10.5).
* `ic2LogNorm_map` — **functoriality**: compatibility with base change `S' → S` (and with
  isometries), given that pullback commutes with fibre integration and that the pairing
  metric (1.5.1) and the Bott–Chern forms are natural.

## Hypotheses (analytic inputs, precisely named)
* `ExactSeq.bottChern2_transitivity` — for the concatenated filtration,
  `∫ δ²_F ≡ ∫ δ²_{F'} + ∫ δ²(h;h',h'') + ∫ δ²_{F''}` (Bott–Chern transitivity in degree two
  modulo `∂`/`∂̄`-exact forms, which have zero fibre integral); not on the branch.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.DeligneIC2

variable {Fun Ω11S Ω11 Ω22 : Type*} [AddCommGroup Fun] [AddCommGroup Ω11S]
  [AddCommGroup Ω11] [AddCommGroup Ω22] {T : FamilyForms Fun Ω11S Ω11 Ω22}

/-! ### Exact sequences -/

/-- Pairs in a concatenation `r₁ + r₂`: pairs inside the first block, cross pairs, pairs inside
the second block. -/
theorem pairSum_add {M : Type*} [AddCommMonoid M] (D : ℕ → ℕ → M) (r₁ : ℕ) :
    ∀ r₂, FiltrationData.pairSum (r₁ + r₂) D =
      FiltrationData.pairSum r₁ D + (∑ j ∈ range r₂, ∑ i ∈ range r₁, D i (r₁ + j)) +
        FiltrationData.pairSum r₂ (fun i j => D (r₁ + i) (r₁ + j))
  | 0 => by simp [FiltrationData.pairSum]
  | r₂ + 1 => by
    rw [← add_assoc, FiltrationData.pairSum_succ, pairSum_add D r₁ r₂, sum_range_add,
      FiltrationData.pairSum_succ, sum_range_succ]
    simp only [add_assoc, add_left_comm]

/-- A short exact sequence `0 → E' → E → E'' → 0` of metrized bundles (induced and quotient
metrics on `E'`, `E''`), filtrations `F'`, `F''`, and `F` on `E` their concatenation
(`gr_i^F = gr_i^{F'}` for `i < r₁`, `gr_{r₁+j}^F = gr_j^{F''}`), frames chosen accordingly. -/
structure ExactSeq {r₁ r₂ : ℕ} (E' : FiltrationData T r₁) (E'' : FiltrationData T r₂)
    (E : FiltrationData T (r₁ + r₂)) where
  /-- `δ²(h; h', h'')`, the Bott–Chern form of the extension (10.1). -/
  ext : Ω11
  pair_sub : ∀ j < r₁, ∀ i < j, E.pairLog i j = E'.pairLog i j
  pair_quot : ∀ j < r₂, ∀ i < j, E.pairLog (r₁ + i) (r₁ + j) = E''.pairLog i j
  /-- **Hypothesis (Bott–Chern transitivity, degree two).** -/
  bottChern2_transitivity : T.int11 (∑ l ∈ range (r₁ + r₂), E.delta2 l) =
    T.int11 (∑ l ∈ range r₁, E'.delta2 l) + T.int11 ext + T.int11 (∑ l ∈ range r₂, E''.delta2 l)

namespace ExactSeq

variable {r₁ r₂ : ℕ} {E' : FiltrationData T r₁} {E'' : FiltrationData T r₂}
  {E : FiltrationData T (r₁ + r₂)}

/-- `log‖⟨det E', det E''⟩‖` for the frame `⟨∧ℓ'ᵢ, ∧ℓ''ⱼ⟩ = ⊗_{i,j}⟨ℓ'ᵢ, ℓ''ⱼ⟩`. -/
def crossLog (_ : ExactSeq E' E'' E) : Fun :=
  ∑ j ∈ range r₂, ∑ i ∈ range r₁, E.pairLog i (r₁ + j)

/-- **10.2(ii) for `g^F`, `F` compatible with the sequence.** Under
`IC²(E) ≅ IC²(E') ⊗ IC²(E'') ⊗ ⟨det E', det E''⟩`, `‖x‖² = ‖y‖² e^a`, `a = −∫_{X/S} δ²(h;h',h'')`. -/
theorem ic2LogNorm_exact (S : ExactSeq E' E'' E) :
    E.ic2LogNorm (r₁ + r₂) =
      E'.ic2LogNorm r₁ + E''.ic2LogNorm r₂ + S.crossLog - T.int11 S.ext := by
  have h1 : FiltrationData.pairSum r₁ E.pairLog = FiltrationData.pairSum r₁ E'.pairLog := by
    simp only [FiltrationData.pairSum]
    exact sum_congr rfl fun j hj => sum_congr rfl fun i hi =>
      S.pair_sub j (mem_range.mp hj) i (mem_range.mp hi)
  have h2 : FiltrationData.pairSum r₂ (fun i j => E.pairLog (r₁ + i) (r₁ + j)) =
      FiltrationData.pairSum r₂ E''.pairLog := by
    simp only [FiltrationData.pairSum]
    exact sum_congr rfl fun j hj => sum_congr rfl fun i hi =>
      S.pair_quot j (mem_range.mp hj) i (mem_range.mp hi)
  rw [FiltrationData.ic2LogNorm, pairSum_add, h1, h2, S.bottChern2_transitivity, crossLog,
    FiltrationData.ic2LogNorm, FiltrationData.ic2LogNorm]
  abel

/-- Orthogonal direct sum `E = E' ⊕ E''` (`∫ δ²(h;h',h'') = 0`): `IC²(E' ⊕ E'') ≅
IC²(E') ⊗ IC²(E'') ⊗ ⟨det E', det E''⟩` is an isometry. -/
theorem ic2LogNorm_directSum (S : ExactSeq E' E'' E) (hsplit : T.int11 S.ext = 0) :
    E.ic2LogNorm (r₁ + r₂) = E'.ic2LogNorm r₁ + E''.ic2LogNorm r₂ + S.crossLog := by
  rw [S.ic2LogNorm_exact, hsplit, sub_zero]

end ExactSeq

/-! ### The metric on `IC²(E)` (Theorem 10.2) -/

namespace FiltrationFamily

variable {r : ℕ} {ι : Type*} (P : FiltrationFamily T r ι)

/-- **Theorem 10.2 (existence).** The metric on `IC²(E)`: `log ‖e‖²` for the fixed frame `e`,
computed with any filtration `i₀` (independent of it by `ic2Metric_eq`). -/
def ic2Metric (i₀ : ι) : Fun := P.logNorm i₀

theorem ic2Metric_eq (hu : ∀ i j, P.u i j = 0) (i j : ι) : P.ic2Metric i = P.ic2Metric j :=
  sub_eq_zero.mp (hu i j)

/-- (10.4.1) for the metric of Theorem 10.2. -/
theorem ic2Metric_curvature (i₀ : ι) : T.c1 (P.ic2Metric i₀) = T.int22 ((P.fil i₀).c2 r) :=
  P.c1_logNorm i₀

/-- **10.2(i).** For a line bundle (`δ²₀ = 0`) the canonical trivialization (`frameLog = 0`)
has norm `1`. -/
theorem ic2Metric_rankOne (P : FiltrationFamily T 1 ι) (i : ι) (hδ : (P.fil i).delta2 0 = 0)
    (hframe : P.frameLog i = 0) : P.ic2Metric i = 0 := by
  rw [ic2Metric, logNorm, (P.fil i).ic2LogNorm_rankOne hδ, hframe, add_zero]

/-- **10.2(ii) for the metric of Theorem 10.2**, independently of the filtration: if some member
`c` of the family is compatible with `0 → E' → E → E'' → 0`, then the metric (computed with
any filtration `i`) satisfies `‖x‖² = ‖y‖² e^a`, `a = −∫ δ²(h;h',h'')`. -/
theorem ic2Metric_exact {r₁ r₂ : ℕ} (P : FiltrationFamily T (r₁ + r₂) ι)
    (hu : ∀ i j, P.u i j = 0) {E' : FiltrationData T r₁} {E'' : FiltrationData T r₂} (c : ι)
    (S : ExactSeq E' E'' (P.fil c)) (i : ι) :
    P.ic2Metric i = E'.ic2LogNorm r₁ + E''.ic2LogNorm r₂ + S.crossLog - T.int11 S.ext +
      P.frameLog c := by
  rw [P.ic2Metric_eq hu i c, ic2Metric, logNorm, S.ic2LogNorm_exact]

/-- **Theorem 10.2, assembled.** Given a connecting adjacency relation on which `u` vanishes
(10.5–10.6), the metric is independent of the filtration. -/
theorem ic2Metric_wellDefined (Adj : ι → ι → Prop) (hconn : ∀ i j, Relation.EqvGen Adj i j)
    (hAdj : ∀ i j, Adj i j → P.u i j = 0) (i j : ι) : P.ic2Metric i = P.ic2Metric j :=
  P.logNorm_indep Adj hconn hAdj i j

end FiltrationFamily

/-! ### Functoriality -/

/-- **Functoriality (base change `S' → S`, isometries).** If pullback of forms (`ψ` on the
total space, `φ` on the base) commutes with fibre integration, and the pairing metrics and the
Bott–Chern forms of the pulled-back data are the pullbacks, then so is `g^F`. -/
theorem FiltrationData.ic2LogNorm_map {Fun' Ω11S' Ω11' Ω22' : Type*} [AddCommGroup Fun']
    [AddCommGroup Ω11S'] [AddCommGroup Ω11'] [AddCommGroup Ω22']
    {T' : FamilyForms Fun' Ω11S' Ω11' Ω22'} {r : ℕ} (E : FiltrationData T r)
    (E' : FiltrationData T' r) (φ : Fun →+ Fun') (ψ : Ω11 →+ Ω11')
    (hint : ∀ η, T'.int11 (ψ η) = φ (T.int11 η))
    (hp : ∀ i j, E'.pairLog i j = φ (E.pairLog i j)) (hd : ∀ l, E'.delta2 l = ψ (E.delta2 l))
    (k : ℕ) : E'.ic2LogNorm k = φ (E.ic2LogNorm k) := by
  simp only [FiltrationData.ic2LogNorm, FiltrationData.pairSum, map_sub, map_sum, hp, hd,
    ← hint]

end ArithCoh.Jorgenson.DeligneIC2
