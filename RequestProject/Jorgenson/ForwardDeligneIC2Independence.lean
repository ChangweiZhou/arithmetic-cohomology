module

public import RequestProject.Jorgenson.ForwardDeligneIC2Metric
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Deligne §10.3, 10.5–10.6: uniqueness of the `IC²` metric and independence of the filtration

Continuation of `ForwardDeligneIC2Metric` (same abstract `FamilyForms` / `FiltrationData`
model, same sign `a_k = −∫_{X/S} δ²_k`).

## Deligne's argument (TeX §10.3, §10.5, §10.6)

* **10.3 (uniqueness).** Repeated use of 10.2(i)–(ii) along a filtration `F` determines the
  metric: any assignment of log-norms to `IC²(E_{≤k})` obeying (i) and (ii) at each step
  equals `ic2LogNorm` (`eq_ic2LogNorm_of_steps`); the ratio to the product metric on
  `⊗_{i<j}⟨grᵢ,grⱼ⟩` is `exp(a_F)`, `a_F = −∫ δ²_F` (`ic2LogNorm_eq_product_add`).
* **10.5 (existence).** For two filtrations `F, G` of the same metrized bundle, both `g^F`
  and `g^G` have Chern form `∫_{X/S} c²(E,h)` (10.4.1), so `u(F,G) = log(g^F/g^G)` is
  pluriharmonic (`FiltrationFamily.ddcS_u`). It is additive in triples (`u_cocycle`), so one
  may pass through a filtration in general position (`u_via`) and reduce to adjacent ones
  (`u_eq_zero_of_eqvGen`, the formal content of "by 9.6.7 this reduces to adjacent
  filtrations"). For adjacent `F, G` (agreeing outside a two-step quotient `Q`) `u(F,G)` is the
  `u` of the rank-two bundle `Q` (`ic2LogNorm_sub_of_adjacent`, `adjacent_reduction_rankTwo`).
* **2.4.4 (independence of the metric).** If `u` is pluriharmonic in every family, then along a
  path of metrics `h(t)`, the family `h(t₀ + z z̄)` over the line shows `∂_t u = 0`:
  `lap0_radial` (`Δ_z U(t₀ + |z|²)|_{z=0} = 4 U'(t₀)`) and `const_of_radial_harmonic`.
* **10.6 (rank two).** For a well-chosen metric the three contributions to the two norms agree
  (`rankTwo_u_eq_zero`); the Bott–Chern integrand vanishes where the metric is split
  (`bottChernExponent_split`, on the concrete chart model of `ForwardDeligneBottChernCurve`).

## Analytic inputs that are hypotheses here (precisely named)
* `Adjacent.bottChern2_transitivity` / `RankTwoQuotient.bottChern2_transitivity_F/G` —
  transitivity of the degree-two Bott–Chern forms for a three-step filtration, modulo forms
  whose fibre integral vanishes (`∂`- and `∂̄`-exact forms); Bott–Chern / Gillet–Soulé, not on
  the branch.
* `RankTwoSpecialMetric` — Lemma 10.6 and the choice of the special metric of 10.6 (the point
  terms vanish, the Bott–Chern integrands vanish, the swap symmetry equates the pairing
  integrals).
* `const_of_radial_harmonic` takes the pluriharmonicity of `z ↦ U(t₀+|z|²)` as hypothesis: it
  is `FiltrationFamily.ddcS_u` for the family over the line once `ddcS` is identified with the
  honest `(1/2πi)d'd''` (a multiple of the Laplacian); that identification is the bridge.
-/

@[expose] public noncomputable section

open Finset

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.DeligneIC2

variable {Fun Ω11S Ω11 Ω22 : Type*} [AddCommGroup Fun] [AddCommGroup Ω11S]
  [AddCommGroup Ω11] [AddCommGroup Ω22] {T : FamilyForms Fun Ω11S Ω11 Ω22}

/-! ### 10.3: comparison with the product metric, and uniqueness -/

namespace FiltrationData

variable {r : ℕ} (E : FiltrationData T r)

/-- **10.3.** Under `IC²(E_{≤k}) ≅ ⊗_{i<j<k}⟨grᵢ,grⱼ⟩` the metric `g^F` is the product of the
pairing metrics times `exp(a_F)`, `a_F = −∫_{X/S} δ²_F`, `δ²_F = Σ_l δ²_l`. -/
theorem ic2LogNorm_eq_product_add (k : ℕ) :
    E.ic2LogNorm k = pairSum k E.pairLog + -T.int11 (∑ l ∈ range k, E.delta2 l) := by
  simp [ic2LogNorm, sub_eq_add_neg]

/-- **Uniqueness (10.3).** Any assignment `ν k` of log-norms to the generators of
`IC²(E_{≤k})` with `IC²(0) = ℂ` of norm `1` and obeying 10.2(i)–(ii) at each step of `F`
(the `0` is the norm-one trivialization of `IC²(gr_k)`, 10.2(i)) is `g^F`. -/
theorem eq_ic2LogNorm_of_steps (ν : ℕ → Fun) (h0 : ν 0 = 0)
    (hstep : ∀ k < r, ν (k + 1) = ν k + 0 + ∑ i ∈ range k, E.pairLog i k - T.int11 (E.delta2 k)) :
    ∀ k ≤ r, ν k = E.ic2LogNorm k
  | 0, _ => by simp [h0, ic2LogNorm, pairSum]
  | k + 1, hk => by
    rw [hstep k (by omega), eq_ic2LogNorm_of_steps ν h0 hstep k (by omega), E.ic2LogNorm_succ]

/-- The difference of two filtration metrics on the same `IC²` frame data. -/
theorem ic2LogNorm_sub (F G : FiltrationData T r) (k : ℕ) :
    F.ic2LogNorm k - G.ic2LogNorm k =
      pairSum k (fun i j => F.pairLog i j - G.pairLog i j) -
        T.int11 (∑ l ∈ range k, (F.delta2 l - G.delta2 l)) := by
  simp only [ic2LogNorm, pairSum, sum_sub_distrib, map_sub]
  abel

end FiltrationData

/-! ### 10.5: `u(F,G)` is pluriharmonic and a cocycle -/

/-- A family of filtrations `F_i` (`i : ι`) of one metrized bundle `E` of rank `r` on `X/S`.
A fixed frame `e` of `I_{X/S}c²(E)` is `e = c_i · x_{F_i}` with `x_{F_i} = ⊗⟨ℓᵢ,ℓⱼ⟩` the
generator attached to `F_i` and `c_i` holomorphic invertible on `S`;
`frameLog i = log|c_i|²` is therefore pluriharmonic. All `F_i` filter the same metrized
bundle, so `c²(E,h)` is the same. -/
structure FiltrationFamily (T : FamilyForms Fun Ω11S Ω11 Ω22) (r : ℕ) (ι : Type*) where
  fil : ι → FiltrationData T r
  frameLog : ι → Fun
  frameLog_pluriharmonic : ∀ i, T.ddcS (frameLog i) = 0
  same_c2 : ∀ i j, (fil i).c2 r = (fil j).c2 r

namespace FiltrationFamily

variable {r : ℕ} {ι : Type*} (P : FiltrationFamily T r ι)

/-- `log g^{F_i}(e)`, the log squared length of the fixed frame `e` for `g^{F_i}`. -/
def logNorm (i : ι) : Fun := (P.fil i).ic2LogNorm r + P.frameLog i

/-- `u(F_i,F_j) = log(g^{F_i}/g^{F_j})` (10.5). -/
def u (i j : ι) : Fun := P.logNorm i - P.logNorm j

/-- (10.4.1) for the frame `e`: `c¹(IC²(E), g^{F_i}) = ∫_{X/S} c²(E,h)`. -/
theorem c1_logNorm (i : ι) : T.c1 (P.logNorm i) = T.int22 ((P.fil i).c2 r) := by
  rw [logNorm, FamilyForms.c1, map_add, P.frameLog_pluriharmonic, add_zero, ← FamilyForms.c1,
    (P.fil i).ic2_curvature]

/-- **10.5.** `d'd'' log(g^F/g^G) = 0`. -/
theorem ddcS_u (i j : ι) : T.ddcS (P.u i j) = 0 := by
  have hi := P.c1_logNorm i
  have hj := P.c1_logNorm j
  simp only [FamilyForms.c1] at hi hj
  rw [u, map_sub, hi, hj, P.same_c2 i j, sub_self]

theorem u_self (i : ι) : P.u i i = 0 := sub_self _

theorem u_antisymm (i j : ι) : P.u j i = -P.u i j := (neg_sub _ _).symm

/-- `u` is additive in triples of filtrations. -/
theorem u_cocycle (i j k : ι) : P.u i j + P.u j k = P.u i k := by
  simp only [u]; abel

/-- Passing through a third filtration (e.g. one in general position with both). -/
theorem u_via (i j k : ι) : P.u i j = P.u i k + P.u k j := (P.u_cocycle i k j).symm

/-- **Reduction to adjacent filtrations** (9.6.7 in 10.5): if `u` vanishes on adjacent pairs and
any two filtrations are joined by a chain of adjacent ones (every permutation of the graded
pieces is a product of adjacent transpositions), then `u` vanishes identically. -/
theorem u_eq_zero_of_eqvGen (Adj : ι → ι → Prop) (hAdj : ∀ i j, Adj i j → P.u i j = 0)
    {i j : ι} (h : Relation.EqvGen Adj i j) : P.u i j = 0 := by
  induction h with
  | rel a b hab => exact hAdj a b hab
  | refl a => exact P.u_self a
  | symm a b _ ih => rw [P.u_antisymm, ih, neg_zero]
  | trans a b c _ _ ih1 ih2 => rw [← P.u_cocycle a b c, ih1, ih2, add_zero]

/-- **Existence (10.5): `g^F` is independent of `F`.** -/
theorem logNorm_indep (Adj : ι → ι → Prop) (hconn : ∀ i j, Relation.EqvGen Adj i j)
    (hAdj : ∀ i j, Adj i j → P.u i j = 0) (i j : ι) : P.logNorm i = P.logNorm j :=
  sub_eq_zero.mp (P.u_eq_zero_of_eqvGen Adj hAdj (hconn i j))

end FiltrationFamily

/-! ### 10.5: adjacent filtrations reduce to rank two -/

section Adjacent

variable {M : Type*} [AddCommGroup M]

theorem pairSum_eq_zero_of_le (D : ℕ → ℕ → M) (k : ℕ)
    (hD : ∀ i j, i < j → j < k → D i j = 0) : ∀ n ≤ k, FiltrationData.pairSum n D = 0
  | 0, _ => by simp [FiltrationData.pairSum]
  | n + 1, hn => by
    rw [FiltrationData.pairSum_succ, pairSum_eq_zero_of_le D k hD n (by omega), zero_add]
    exact sum_eq_zero fun i hi => hD i n (mem_range.mp hi) (by omega)

/-- The double sum over pairs `i < j < r` of a pair function supported on pairs meeting the
two exceptional indices `k, k+1`, whose contributions `D i k + D i (k+1)` (`i < k`) and
`D k j + D (k+1) j` (`j > k+1`) cancel, is `D k (k+1)`. -/
theorem pairSum_adjacent (D : ℕ → ℕ → M) (k : ℕ)
    (hout : ∀ i j, i ≠ k → i ≠ k + 1 → j ≠ k → j ≠ k + 1 → D i j = 0)
    (hbelow : ∀ i < k, D i k + D i (k + 1) = 0)
    (habove : ∀ j, k + 1 < j → D k j + D (k + 1) j = 0) :
    ∀ m, FiltrationData.pairSum (k + 2 + m) D = D k (k + 1)
  | 0 => by
    have h0 := pairSum_eq_zero_of_le D k (fun i j hij hjk => hout i j (by omega) (by omega)
      (by omega) (by omega)) k le_rfl
    rw [add_zero, show k + 2 = k + 1 + 1 from rfl, FiltrationData.pairSum_succ,
      FiltrationData.pairSum_succ, h0, sum_range_succ, zero_add]
    have hb : ∑ i ∈ range k, D i k + ∑ i ∈ range k, D i (k + 1) = 0 := by
      rw [← sum_add_distrib]; exact sum_eq_zero fun i hi => hbelow i (mem_range.mp hi)
    calc _ = (∑ i ∈ range k, D i k + ∑ i ∈ range k, D i (k + 1)) + D k (k + 1) := by abel
      _ = D k (k + 1) := by rw [hb, zero_add]
  | m + 1 => by
    rw [← add_assoc, FiltrationData.pairSum_succ, pairSum_adjacent D k hout hbelow habove m]
    have hs : ∑ i ∈ range (k + 2 + m), D i (k + 2 + m) =
        D k (k + 2 + m) + D (k + 1) (k + 2 + m) :=
      sum_eq_add_of_mem k (k + 1) (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
        (by omega) fun c _ hc => hout c _ hc.1 hc.2 (by omega) (by omega)
    rw [hs, habove _ (by omega), add_zero]

/-- Two filtrations `F, G` of the same bundle are **adjacent at `k`** if they agree except on the
two-step quotient `Q = E_{≤k+2}/E_{≤k}`, with frames chosen compatibly: `ℓ_k^F ∧ ℓ_{k+1}^F =
ℓ_k^G ∧ ℓ_{k+1}^G` in `det Q`, so that by bimultiplicativity of the pairing (1.5.1)
`⟨grᵢ, gr_k⟩⊗⟨grᵢ, gr_{k+1}⟩ = ⟨grᵢ, det Q⟩` is the same for `F, G` (and likewise on the
other side). -/
structure Adjacent {r : ℕ} (F G : FiltrationData T r) (k : ℕ) : Prop where
  hk : k + 2 ≤ r
  delta2_eq : ∀ l, l ≠ k → l ≠ k + 1 → F.delta2 l = G.delta2 l
  pairLog_eq : ∀ i j, i ≠ k → i ≠ k + 1 → j ≠ k → j ≠ k + 1 → F.pairLog i j = G.pairLog i j
  pairLog_below : ∀ i < k, F.pairLog i k + F.pairLog i (k + 1) = G.pairLog i k + G.pairLog i (k + 1)
  pairLog_above : ∀ j, k + 1 < j →
    F.pairLog k j + F.pairLog (k + 1) j = G.pairLog k j + G.pairLog (k + 1) j

/-- **Adjacent filtrations.** `log(g^F/g^G)` only sees the two-step quotient:
`(⟨ℓ_k,ℓ_{k+1}⟩^F − ∫(δ²_k+δ²_{k+1})^F) − (same for G)`. -/
theorem ic2LogNorm_sub_of_adjacent {r : ℕ} {F G : FiltrationData T r} {k : ℕ}
    (h : Adjacent F G k) :
    F.ic2LogNorm r - G.ic2LogNorm r =
      (F.pairLog k (k + 1) - T.int11 (F.delta2 k + F.delta2 (k + 1))) -
        (G.pairLog k (k + 1) - T.int11 (G.delta2 k + G.delta2 (k + 1))) := by
  rw [FiltrationData.ic2LogNorm_sub]
  obtain ⟨m, rfl⟩ : ∃ m, r = k + 2 + m := ⟨r - (k + 2), by have := h.hk; omega⟩
  rw [pairSum_adjacent (fun i j => F.pairLog i j - G.pairLog i j) k
    (fun i j h1 h2 h3 h4 => sub_eq_zero.mpr (h.pairLog_eq i j h1 h2 h3 h4))
    (fun i hi => by simp only; rw [sub_add_sub_comm, h.pairLog_below i hi, sub_self])
    (fun j hj => by simp only; rw [sub_add_sub_comm, h.pairLog_above j hj, sub_self])]
  have hs : ∑ l ∈ range (k + 2 + m), (F.delta2 l - G.delta2 l) =
      (F.delta2 k - G.delta2 k) + (F.delta2 (k + 1) - G.delta2 (k + 1)) :=
    sum_eq_add_of_mem k (k + 1) (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
      (by omega) fun c _ hc => sub_eq_zero.mpr (h.delta2_eq c hc.1 hc.2)
  rw [hs, map_add, map_sub, map_sub, map_add, map_add]
  abel

/-- The rank-two quotient `Q = E_{≤k+2}/E_{≤k}` of adjacent filtrations, with its two
filtrations `QF` (by `gr_k^F`) and `QG` (by `gr_k^G`) for the quotient metric, `ext` the
Bott–Chern form `δ²(E_{≤k+2}; E_{≤k}, Q)`. -/
structure RankTwoQuotient {r : ℕ} (F G : FiltrationData T r) (k : ℕ) where
  QF : FiltrationData T 2
  QG : FiltrationData T 2
  ext : Ω11
  pairF : QF.pairLog 0 1 = F.pairLog k (k + 1)
  pairG : QG.pairLog 0 1 = G.pairLog k (k + 1)
  /-- **Hypothesis (Bott–Chern transitivity, degree two).** For `E_{≤k} ⊂ E_{≤k+1} ⊂ E_{≤k+2}`,
  `δ²_k + δ²_{k+1} ≡ δ²(E_{≤k+2};E_{≤k},Q) + δ²(Q; gr_k, gr_{k+1})` modulo `∂`/`∂̄`-exact
  forms, which have zero fibre integral. -/
  bottChern2_transitivity_F :
    T.int11 (F.delta2 k + F.delta2 (k + 1)) = T.int11 (ext + (QF.delta2 0 + QF.delta2 1))
  bottChern2_transitivity_G :
    T.int11 (G.delta2 k + G.delta2 (k + 1)) = T.int11 (ext + (QG.delta2 0 + QG.delta2 1))

/-- **Reduction to rank two (10.5).** For adjacent `F, G`, `log(g^F/g^G)` on `E` equals
`log(g^F/g^G)` on the rank-two quotient `Q`. -/
theorem adjacent_reduction_rankTwo {r : ℕ} {F G : FiltrationData T r} {k : ℕ}
    (h : Adjacent F G k) (Q : RankTwoQuotient F G k) :
    F.ic2LogNorm r - G.ic2LogNorm r = Q.QF.ic2LogNorm 2 - Q.QG.ic2LogNorm 2 := by
  rw [ic2LogNorm_sub_of_adjacent h, Q.bottChern2_transitivity_F, Q.bottChern2_transitivity_G]
  simp only [FiltrationData.ic2LogNorm, FiltrationData.pairSum, sum_range_succ, range_zero,
    sum_empty, zero_add, Q.pairF, Q.pairG, map_add]
  abel

end Adjacent

/-! ### 10.6: rank two -/

/-- **Hypothesis package for 10.6.** `E ⊃ L, M` in general position, `QF, QG` the filtrations by
`L` and by `M`. For the special metric of 10.6 (invariant under `ℓ ↔ m` on `U`, split on `V`,
`‖ℓ‖ = 1` or `‖m‖ = 1` locally, both `1` on `D`):
* `frame_eq` — Lemma 10.6: `⟨ℓ,m⟩` and `⟨m,ℓ⟩` are the same element of `IC²(E)` up to sign, so
  the frames' log lengths are measured on one element (the transition `±1` has `log|±1|² = 0`);
* `pair_split_F/G` — the pairing norm (1.5.1) is integral term plus point terms;
* `point_terms_vanish_F/G`, `bottChern_vanish_F/G` — the point terms and the Bott–Chern
  integrands vanish;
* `swap_symmetric` — the swap symmetry equates the two pairing integrals. -/
structure RankTwoSpecialMetric (QF QG : FiltrationData T 2) where
  intF : Fun
  intG : Fun
  ptF : Fun
  ptG : Fun
  pair_split_F : QF.pairLog 0 1 = intF + ptF
  pair_split_G : QG.pairLog 0 1 = intG + ptG
  point_terms_vanish_F : ptF = 0
  point_terms_vanish_G : ptG = 0
  bottChern_vanish_F : T.int11 (QF.delta2 0 + QF.delta2 1) = 0
  bottChern_vanish_G : T.int11 (QG.delta2 0 + QG.delta2 1) = 0
  swap_symmetric : intF = intG

/-- **10.6.** For the special metric `u(F,G) = 0` in rank two. -/
theorem rankTwo_u_eq_zero {QF QG : FiltrationData T 2} (S : RankTwoSpecialMetric QF QG) :
    QF.ic2LogNorm 2 - QG.ic2LogNorm 2 = 0 := by
  have hF : QF.ic2LogNorm 2 = QF.pairLog 0 1 - T.int11 (QF.delta2 0 + QF.delta2 1) := by
    simp [FiltrationData.ic2LogNorm, FiltrationData.pairSum, sum_range_succ]
  have hG : QG.ic2LogNorm 2 = QG.pairLog 0 1 - T.int11 (QG.delta2 0 + QG.delta2 1) := by
    simp [FiltrationData.ic2LogNorm, FiltrationData.pairSum, sum_range_succ]
  rw [hF, hG, S.bottChern_vanish_F, S.bottChern_vanish_G, S.pair_split_F, S.pair_split_G,
    S.point_terms_vanish_F, S.point_terms_vanish_G, S.swap_symmetric, sub_self]

open ArithCoh.Jorgenson.DeligneBottChern in
/-- Where the metric splits `E = L ⊕ M` orthogonally (`B ≡ 0` in an adapted holomorphic frame),
the second fundamental form vanishes. -/
theorem secondFundamental_split {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : ℂ → Matrix ι ι ℂ) (z : ℂ) :
    secondFundamental A (fun _ => (0 : Matrix ι κ ℂ)) z = 0 := by
  ext i k
  simp [secondFundamental, ArithCoh.Archimedean.localDbar]

open ArithCoh.Jorgenson.DeligneBottChern in
/-- **10.6, the Bott–Chern integrand on `V`.** For a split metric (`B ≡ 0`) the concrete
chart integral `∫ δ²` of (10.1.1) vanishes. -/
theorem bottChernExponent_split {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (μ : MeasureTheory.Measure ℂ) (A : ℂ → Matrix ι ι ℂ)
    (D : ℂ → Matrix κ κ ℂ) :
    bottChernExponent μ A (fun _ => (0 : Matrix ι κ ℂ)) D = 0 := by
  simp [bottChernExponent, secondFundamental_split, alphaStarAlpha, delta2Density_eq]

/-! ### 2.4.4: `u(F,G)` does not depend on the metric -/

/-- The Laplacian at the origin of a function on the line `A = ℂ`, as `∂²_x + ∂²_y`. -/
def lap0 (g : ℂ → ℝ) : ℝ :=
  deriv (deriv fun x : ℝ => g x) 0 + deriv (deriv fun y : ℝ => g (y * Complex.I)) 0

theorem deriv_deriv_sq_comp (U : ℝ → ℝ) (hU : ContDiff ℝ 1 U) (t₀ : ℝ) :
    deriv (deriv fun x : ℝ => U (t₀ + x ^ 2)) 0 = 2 * deriv U t₀ := by
  have hd : Differentiable ℝ U := hU.differentiable one_ne_zero
  have hc : Continuous (deriv U) := hU.continuous_deriv le_rfl
  have h1 : (deriv fun x : ℝ => U (t₀ + x ^ 2)) = fun x => deriv U (t₀ + x ^ 2) * (2 * x) := by
    funext x
    have hx : HasDerivAt (fun x : ℝ => t₀ + x ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_add t₀)
    exact ((hd (t₀ + x ^ 2)).hasDerivAt.comp x hx).deriv
  rw [h1]
  have hg : Continuous fun x : ℝ => deriv U (t₀ + x ^ 2) := by fun_prop
  have hD : HasDerivAt (fun x : ℝ => deriv U (t₀ + x ^ 2) * (2 * x)) (2 * deriv U t₀) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have ht : Filter.Tendsto (fun t : ℝ => 2 * deriv U (t₀ + t ^ 2)) (nhdsWithin 0 {0}ᶜ)
        (nhds (2 * deriv U t₀)) := by
      have := ((hg.tendsto 0).const_mul 2).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (htne : t ≠ 0)
    simp only [zero_add, smul_eq_mul]
    field_simp
    ring
  exact hD.deriv

/-- **2.4.4, the key computation.** For the family of metrics `h(t₀ + z z̄)` over the line,
`Δ_z U(t₀ + |z|²)|_{z=0} = 4 U'(t₀)`. -/
theorem lap0_radial (U : ℝ → ℝ) (hU : ContDiff ℝ 1 U) (t₀ : ℝ) :
    lap0 (fun z => U (t₀ + ‖z‖ ^ 2)) = 4 * deriv U t₀ := by
  have e1 : (fun x : ℝ => U (t₀ + ‖(x : ℂ)‖ ^ 2)) = fun x => U (t₀ + x ^ 2) := by
    funext x; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have e2 : (fun y : ℝ => U (t₀ + ‖(y : ℂ) * Complex.I‖ ^ 2)) = fun y => U (t₀ + y ^ 2) := by
    funext y; rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [lap0, e1, e2, deriv_deriv_sq_comp U hU t₀]
  ring

/-- **2.4.4 (independence of the metric).** Let `U(t) = u(F,G)` for a `C¹` path of metrics
`h(t)`. If for every `t₀` the function `z ↦ U(t₀ + |z|²)` — which is `u(F,G)` for the family of
metrics `h(t₀ + z z̄)` over the line, hence pluriharmonic by `FiltrationFamily.ddcS_u` — is
harmonic at `0`, then `U` is constant. -/
theorem const_of_radial_harmonic (U : ℝ → ℝ) (hU : ContDiff ℝ 1 U)
    (hharm : ∀ t₀, lap0 (fun z => U (t₀ + ‖z‖ ^ 2)) = 0) (a b : ℝ) : U a = U b := by
  have hd : ∀ t, deriv U t = 0 := fun t => by
    have := hharm t
    rw [lap0_radial U hU t] at this
    linarith
  exact is_const_of_deriv_eq_zero (hU.differentiable one_ne_zero) hd a b

/-- **10.5 + 10.6 combined (over a point).** If `u(F,G)` along a `C¹` path of metrics from the
special metric of 10.6 (`t = 0`, where it vanishes) to `h` (`t = 1`) is pluriharmonic in the
radial families, then `u(F,G) = 0` for `h`. -/
theorem u_eq_zero_of_special (U : ℝ → ℝ) (hU : ContDiff ℝ 1 U)
    (hharm : ∀ t₀, lap0 (fun z => U (t₀ + ‖z‖ ^ 2)) = 0) (h0 : U 0 = 0) : U 1 = 0 := by
  rw [const_of_radial_harmonic U hU hharm 1 0, h0]

end ArithCoh.Jorgenson.DeligneIC2
