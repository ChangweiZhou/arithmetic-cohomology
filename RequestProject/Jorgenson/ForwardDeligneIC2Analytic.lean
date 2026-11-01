module

public import RequestProject.Jorgenson.ForwardDeligneBottChern2Frame
public import RequestProject.Jorgenson.ForwardDeligneIC2Functorial

/-!
# Deligne §10: discharging the analytic hypotheses of the `IC²` metric

Continuation of `ForwardDeligneIC2Metric`, `ForwardDeligneIC2Independence`,
`ForwardDeligneIC2Functorial` (abstract `FamilyForms` / `FiltrationData` model), using the
chart computations of `ForwardDeligneBottChern2Flag` / `ForwardDeligneBottChern2Frame`.

## 1. Bott–Chern transitivity (`ExactSeq.bottChern2_transitivity`,
`RankTwoQuotient.bottChern2_transitivity_F/_G`)

The chart computation (`FlagGram.bc2Trace_flag`) shows that in degree two the transitivity
holds **exactly at the level of forms** (no `∂`/`∂̄`-exact correction):
`δ²(E;E₂,E/E₂) + δ²(E₂;E₁,E₂/E₁) = δ²(E;E₁,E/E₁) + δ²(E/E₁;E₂/E₁,E/E₂)`.
* `RankTwoQuotient.ofForms` — the abstract fields follow from this form identity (apply
  `int11`).
* `ExactSeq.ofSteps` — the field `ExactSeq.bottChern2_transitivity` for a concatenated
  filtration follows, by induction along the steps of `F''`, from the same three-term form
  identity for `E' ⊂ E_{≤r₁+m} ⊂ E_{≤r₁+m+1}` (with `ext_m = δ²(E_{≤r₁+m}; E', E_{≤r₁+m}/E')`,
  `ext_0 = 0`) and from `δ²_l(E) = δ²_l(E')` for `l < r₁`.
* `chartDelta2`, `FlagGram.chartDelta2_flag` — the chart forms `δ² = (1/2πi)Tr(α*α)` as
  functions on a fibre chart, and the flag identity between them;
  `RankTwoQuotient.ofChart` — **an inhabitant** of `RankTwoQuotient` whenever the forms `δ²`
  of the filtration data on a fibre chart are the concrete chart forms (`Ω11 = ℂ → ℂ`), with
  the two flags `E_{≤k} ⊂ E^F_{≤k+1} ⊂ E_{≤k+2}` and `E_{≤k} ⊂ E^G_{≤k+1} ⊂ E_{≤k+2}` (the
  common term `δ²(E_{≤k+2}; E_{≤k}, Q)` computed in the two frames agrees by
  `bc2Trace_frame_change`; it is a hypothesis `hext` here).
* `ExactSeq.ofChart` — **an inhabitant** of `ExactSeq` on a fibre chart: the flags
  `E' ⊂ E_{≤r₁+m} ⊂ E_{≤r₁+m+1}` give the step identities (`chartDelta2_empty` gives
  `ext_0 = 0`); the two chart identifications of each `ext_m` (as bottom of flag `m` and as
  sub of flag `m−1`) are hypotheses (equal by `bc2Trace_frame_change`).
* `adjacent_reduction_rankTwo_chart` — 10.5's reduction to rank two with no transitivity
  hypothesis left.

## 2. The special metric of 10.6 (`RankTwoSpecialMetric`)
* `RankTwoSpecialMetricEq` — the weaker package that suffices for `u(F,G) = 0`: the
  Bott–Chern integrals of the two filtrations are **equal** (not necessarily `0`);
  `RankTwoSpecialMetric.toEq` (the old package implies it) and `rankTwo_u_eq_zero_of_eq`.
* `RankTwoSpecialMetricEq.ofChart` — **inhabitant** in the chart model: the Bott–Chern part is
  proved from the shape of the metric (split near each point of `V`, swap-invariant near each
  point of `U`: `bc2Trace_split_local`, `bc2Trace_swap_local`), and the point terms
  `Σ nₓ log‖ℓ(x)‖²` vanish when `‖ℓ‖ = 1` at the points. The only remaining input is the
  algebraic symmetry `swap_symmetric` (Lemma 10.6, `⟨ℓ,m⟩ = ±⟨m,ℓ⟩`), left as a hypothesis.
* `rankTwo_u_eq_zero_chart` — 10.6 in the chart model with only that hypothesis.

## 3. The bridge for 2.4.4
* `C2Fun`, `discDdc` — functions on the line `A¹ = ℂ` of class `C²` and the honest
  `(1/2πi) d'd''` as the `dx∧dy` coefficient, `discDdc φ = −(1/4π)(∂²ₓ + ∂²ᵧ)φ` (the
  normalization of `poincareLelong_chart`: `(1/2πi)d'd'' log|z|² = −δ₀`).
* `discFamilyForms` — a concrete `FamilyForms` with `ddcS = discDdc` (Stokes is then a
  condition on the total-space part, which is arbitrary in `const_of_disc_family`).
* `const_of_disc_family` — **2.4.4 without the harmonicity hypothesis**: if `U(t₀ + |z|²)`
  is `u(F,G)` of a `FiltrationFamily` over any `T` with `T.ddcS = discDdc`, for each `t₀`,
  then `U` is constant (`FiltrationFamily.ddcS_u` gives the hypothesis of
  `const_of_radial_harmonic`).
-/

@[expose] public noncomputable section

open Finset Matrix Filter
open scoped Topology ComplexOrder

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.DeligneIC2

open ArithCoh.Jorgenson.DeligneBottChern

variable {Fun Ω11S Ω11 Ω22 : Type*} [AddCommGroup Fun] [AddCommGroup Ω11S]
  [AddCommGroup Ω11] [AddCommGroup Ω22] {T : FamilyForms Fun Ω11S Ω11 Ω22}

/-! ### 1. Transitivity: from the form identity to the abstract fields -/

/-- `RankTwoQuotient` from the (exact) degree-two transitivity of the forms. -/
def RankTwoQuotient.ofForms {r : ℕ} {F G : FiltrationData T r} {k : ℕ}
    (QF QG : FiltrationData T 2) (ext : Ω11)
    (pairF : QF.pairLog 0 1 = F.pairLog k (k + 1)) (pairG : QG.pairLog 0 1 = G.pairLog k (k + 1))
    (hF : F.delta2 k + F.delta2 (k + 1) = ext + (QF.delta2 0 + QF.delta2 1))
    (hG : G.delta2 k + G.delta2 (k + 1) = ext + (QG.delta2 0 + QG.delta2 1)) :
    RankTwoQuotient F G k where
  QF := QF
  QG := QG
  ext := ext
  pairF := pairF
  pairG := pairG
  bottChern2_transitivity_F := congrArg T.int11 hF
  bottChern2_transitivity_G := congrArg T.int11 hG

/-- The step-by-step form identity behind `ExactSeq.bottChern2_transitivity`. -/
theorem sum_delta2_concat {r₁ r₂ : ℕ} (E' : FiltrationData T r₁) (E'' : FiltrationData T r₂)
    (E : FiltrationData T (r₁ + r₂)) (extm : ℕ → Ω11) (ext0 : extm 0 = 0)
    (hsub : ∀ l < r₁, E.delta2 l = E'.delta2 l)
    (hstep : ∀ m < r₂, E.delta2 (r₁ + m) + extm m = extm (m + 1) + E''.delta2 m) :
    ∀ m ≤ r₂, ∑ l ∈ range (r₁ + m), E.delta2 l =
      ∑ l ∈ range r₁, E'.delta2 l + extm m + ∑ l ∈ range m, E''.delta2 l
  | 0, _ => by
    rw [add_zero, ext0, range_zero, sum_empty, add_zero, add_zero]
    exact sum_congr rfl fun l hl => hsub l (mem_range.mp hl)
  | m + 1, hm => by
    rw [← add_assoc, sum_range_succ, sum_delta2_concat E' E'' E extm ext0 hsub hstep m (by omega),
      sum_range_succ]
    have h := hstep m (by omega)
    calc ∑ l ∈ range r₁, E'.delta2 l + extm m + ∑ l ∈ range m, E''.delta2 l + E.delta2 (r₁ + m)
        = ∑ l ∈ range r₁, E'.delta2 l + (E.delta2 (r₁ + m) + extm m) +
            ∑ l ∈ range m, E''.delta2 l := by abel
      _ = _ := by rw [h]; abel

/-- `ExactSeq` from the step-by-step degree-two transitivity of the forms. -/
def ExactSeq.ofSteps {r₁ r₂ : ℕ} {E' : FiltrationData T r₁} {E'' : FiltrationData T r₂}
    {E : FiltrationData T (r₁ + r₂)} (extm : ℕ → Ω11) (ext0 : extm 0 = 0)
    (hsub : ∀ l < r₁, E.delta2 l = E'.delta2 l)
    (hstep : ∀ m < r₂, E.delta2 (r₁ + m) + extm m = extm (m + 1) + E''.delta2 m)
    (pair_sub : ∀ j < r₁, ∀ i < j, E.pairLog i j = E'.pairLog i j)
    (pair_quot : ∀ j < r₂, ∀ i < j, E.pairLog (r₁ + i) (r₁ + j) = E''.pairLog i j) :
    ExactSeq E' E'' E where
  ext := extm r₂
  pair_sub := pair_sub
  pair_quot := pair_quot
  bottChern2_transitivity := by
    rw [sum_delta2_concat E' E'' E extm ext0 hsub hstep r₂ le_rfl, map_add, map_add]

/-- **10.2(ii) for `g^F`** with the transitivity derived from the step identities. -/
theorem ic2LogNorm_exact_ofSteps {r₁ r₂ : ℕ} {E' : FiltrationData T r₁}
    {E'' : FiltrationData T r₂} {E : FiltrationData T (r₁ + r₂)} (extm : ℕ → Ω11)
    (ext0 : extm 0 = 0) (hsub : ∀ l < r₁, E.delta2 l = E'.delta2 l)
    (hstep : ∀ m < r₂, E.delta2 (r₁ + m) + extm m = extm (m + 1) + E''.delta2 m)
    (pair_sub : ∀ j < r₁, ∀ i < j, E.pairLog i j = E'.pairLog i j)
    (pair_quot : ∀ j < r₂, ∀ i < j, E.pairLog (r₁ + i) (r₁ + j) = E''.pairLog i j) :
    E.ic2LogNorm (r₁ + r₂) = E'.ic2LogNorm r₁ + E''.ic2LogNorm r₂ +
      (ExactSeq.ofSteps extm ext0 hsub hstep pair_sub pair_quot).crossLog - T.int11 (extm r₂) :=
  (ExactSeq.ofSteps extm ext0 hsub hstep pair_sub pair_quot).ic2LogNorm_exact

/-! ### 1'. The chart forms -/

/-- The form `δ²(V; V', V/V') = (1/2πi) Tr(α*α)` on a fibre chart, as a function of `z`
(the `dz ∧ dz̄` coefficient; (10.1.1), `delta2Coeff_eq`). -/
def chartDelta2 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : ℂ → Matrix ι ι ℂ) (B : ℂ → Matrix ι κ ℂ) (D : ℂ → Matrix κ κ ℂ) : ℂ → ℂ :=
  fun z => 1 / (2 * (Real.pi : ℂ) * Complex.I) * bc2Trace A B D z

theorem chartDelta2_eq_delta2Coeff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : ℂ → Matrix ι ι ℂ) (B : ℂ → Matrix ι κ ℂ) (D : ℂ → Matrix κ κ ℂ)
    (K'' : Matrix κ κ ℂ) (z : ℂ) :
    chartDelta2 A B D z = delta2Coeff K'' (alphaStarAlpha (A z)
      (quotientMetric (A z) (B z) (D z)) (secondFundamental A B z)) := by
  rw [delta2Coeff_eq]; rfl

section ChartFlag

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃]

/-- Smoothness of the Gram blocks of a flag on the chart. -/
def _root_.ArithCoh.Jorgenson.DeligneBottChern.FlagGram.Smooth (G : FlagGram ι₁ ι₂ ι₃) : Prop :=
  ∀ z, MDiffAt ℝ G.a z ∧ MDiffAt ℝ G.b z ∧ MDiffAt ℝ G.c z ∧ MDiffAt ℝ G.d z ∧ MDiffAt ℝ G.e z

/-- **Exact degree-two transitivity of the chart forms for a flag.** -/
theorem _root_.ArithCoh.Jorgenson.DeligneBottChern.FlagGram.chartDelta2_flag (G : FlagGram ι₁ ι₂ ι₃) (hG : ∀ w, (G.gram w).PosDef)
    (hs : G.Smooth) :
    chartDelta2 G.A₁₂ G.B₃ G.f + chartDelta2 G.a G.b G.d =
      chartDelta2 G.a G.Brow G.D₂₃ + chartDelta2 G.s₂₂ G.s₂₃ G.s₃₃ := by
  funext z
  obtain ⟨ha, hb, hc, hd, he⟩ := hs z
  have h := G.bc2Trace_flag hG ha hb hc hd he
  simp only [FlagGram.trTop, FlagGram.trBottom, FlagGram.trSub, FlagGram.trQuot] at h
  simp only [Pi.add_apply, chartDelta2, ← mul_add, h]

variable {Fun Ω11S Ω22 : Type*} [AddCommGroup Fun] [AddCommGroup Ω11S] [AddCommGroup Ω22]
  {T : FamilyForms Fun Ω11S (ℂ → ℂ) Ω22}

/-- **Inhabitant of `RankTwoQuotient` in the chart model.** On a fibre chart (`Ω11 = ℂ → ℂ`)
let the step forms of `F`, `G` at `k, k+1` and of `QF, QG` be the concrete chart forms of the
flags `E_{≤k} ⊂ E^F_{≤k+1} ⊂ E_{≤k+2}` (`GF`) and `E_{≤k} ⊂ E^G_{≤k+1} ⊂ E_{≤k+2}` (`GG`)
(`δ²₀ = 0` on the first line of `Q`). Then the Bott–Chern transitivity holds. -/
def RankTwoQuotient.ofChart {r : ℕ} {F G : FiltrationData T r} {k : ℕ}
    (QF QG : FiltrationData T 2) (GF GG : FlagGram ι₁ ι₂ ι₃)
    (hGF : ∀ w, (GF.gram w).PosDef) (hGG : ∀ w, (GG.gram w).PosDef)
    (sF : GF.Smooth) (sG : GG.Smooth)
    (pairF : QF.pairLog 0 1 = F.pairLog k (k + 1)) (pairG : QG.pairLog 0 1 = G.pairLog k (k + 1))
    (dFk : F.delta2 k = chartDelta2 GF.a GF.b GF.d)
    (dFk1 : F.delta2 (k + 1) = chartDelta2 GF.A₁₂ GF.B₃ GF.f)
    (dGk : G.delta2 k = chartDelta2 GG.a GG.b GG.d)
    (dGk1 : G.delta2 (k + 1) = chartDelta2 GG.A₁₂ GG.B₃ GG.f)
    (dQF0 : QF.delta2 0 = 0) (dQF1 : QF.delta2 1 = chartDelta2 GF.s₂₂ GF.s₂₃ GF.s₃₃)
    (dQG0 : QG.delta2 0 = 0) (dQG1 : QG.delta2 1 = chartDelta2 GG.s₂₂ GG.s₂₃ GG.s₃₃)
    (hext : chartDelta2 GF.a GF.Brow GF.D₂₃ = chartDelta2 GG.a GG.Brow GG.D₂₃) :
    RankTwoQuotient F G k :=
  RankTwoQuotient.ofForms QF QG (chartDelta2 GF.a GF.Brow GF.D₂₃) pairF pairG
    (by rw [dFk, dFk1, dQF0, dQF1, zero_add, add_comm, GF.chartDelta2_flag hGF sF])
    (by rw [dGk, dGk1, dQG0, dQG1, zero_add, add_comm, GG.chartDelta2_flag hGG sG, hext])

/-- **10.5, reduction to rank two, in the chart model**: no transitivity hypothesis remains. -/
theorem adjacent_reduction_rankTwo_chart {r : ℕ} {F G : FiltrationData T r} {k : ℕ}
    (h : Adjacent F G k) (QF QG : FiltrationData T 2) (GF GG : FlagGram ι₁ ι₂ ι₃)
    (hGF : ∀ w, (GF.gram w).PosDef) (hGG : ∀ w, (GG.gram w).PosDef)
    (sF : GF.Smooth) (sG : GG.Smooth)
    (pairF : QF.pairLog 0 1 = F.pairLog k (k + 1)) (pairG : QG.pairLog 0 1 = G.pairLog k (k + 1))
    (dFk : F.delta2 k = chartDelta2 GF.a GF.b GF.d)
    (dFk1 : F.delta2 (k + 1) = chartDelta2 GF.A₁₂ GF.B₃ GF.f)
    (dGk : G.delta2 k = chartDelta2 GG.a GG.b GG.d)
    (dGk1 : G.delta2 (k + 1) = chartDelta2 GG.A₁₂ GG.B₃ GG.f)
    (dQF0 : QF.delta2 0 = 0) (dQF1 : QF.delta2 1 = chartDelta2 GF.s₂₂ GF.s₂₃ GF.s₃₃)
    (dQG0 : QG.delta2 0 = 0) (dQG1 : QG.delta2 1 = chartDelta2 GG.s₂₂ GG.s₂₃ GG.s₃₃)
    (hext : chartDelta2 GF.a GF.Brow GF.D₂₃ = chartDelta2 GG.a GG.Brow GG.D₂₃) :
    F.ic2LogNorm r - G.ic2LogNorm r = QF.ic2LogNorm 2 - QG.ic2LogNorm 2 :=
  adjacent_reduction_rankTwo h (RankTwoQuotient.ofChart QF QG GF GG hGF hGG sF sG pairF pairG
    dFk dFk1 dGk dGk1 dQF0 dQF1 dQG0 dQG1 hext)

/-- On the empty quotient (`E' ⊂ E'`) the chart form vanishes. -/
theorem chartDelta2_empty {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ℂ → Matrix ι ι ℂ)
    (B : ℂ → Matrix ι (Fin 0) ℂ) (D : ℂ → Matrix (Fin 0) (Fin 0) ℂ) : chartDelta2 A B D = 0 := by
  funext z; simp [chartDelta2, bc2Trace, Matrix.trace]

/-- **Inhabitant of `ExactSeq` in the chart model.** For `0 → E' → E → E'' → 0` with `F`
the concatenation of `F'` (rank `r₁`) and `F''` (line quotients), on a fibre chart: the step
forms of `F` are those of `F'` on `E'`, and for each `m < r₂` the flag
`E' ⊂ E_{≤r₁+m} ⊂ E_{≤r₁+m+1}` (`Gr m`, ranks `r₁, m, 1`) has as chart forms the step form
`δ²_{r₁+m}(F)`, `ext m = δ²(E_{≤r₁+m}; E', ·)`, `ext (m+1)` and `δ²_m(F'')`. Then
`ExactSeq.bottChern2_transitivity` holds, with `ext = ext r₂ = δ²(E; E', E'')`. -/
def ExactSeq.ofChart {r₁ r₂ : ℕ} {E' : FiltrationData T r₁} {E'' : FiltrationData T r₂}
    {E : FiltrationData T (r₁ + r₂)}
    (ext : ℕ → ℂ → ℂ) (G : (m : ℕ) → FlagGram (Fin r₁) (Fin m) (Fin 1))
    (hG : ∀ m < r₂, ∀ w, ((G m).gram w).PosDef) (hs : ∀ m < r₂, (G m).Smooth)
    (hsub : ∀ l < r₁, E.delta2 l = E'.delta2 l)
    (hE : ∀ m < r₂, E.delta2 (r₁ + m) = chartDelta2 (G m).A₁₂ (G m).B₃ (G m).f)
    (hext0 : ext 0 = chartDelta2 (G 0).a (G 0).b (G 0).d)
    (hextB : ∀ m < r₂, ext m = chartDelta2 (G m).a (G m).b (G m).d)
    (hextS : ∀ m < r₂, ext (m + 1) = chartDelta2 (G m).a (G m).Brow (G m).D₂₃)
    (hE'' : ∀ m < r₂, E''.delta2 m = chartDelta2 (G m).s₂₂ (G m).s₂₃ (G m).s₃₃)
    (pair_sub : ∀ j < r₁, ∀ i < j, E.pairLog i j = E'.pairLog i j)
    (pair_quot : ∀ j < r₂, ∀ i < j, E.pairLog (r₁ + i) (r₁ + j) = E''.pairLog i j) :
    ExactSeq E' E'' E :=
  ExactSeq.ofSteps ext (by rw [hext0, chartDelta2_empty]) hsub
    (fun m hm => by
      rw [hE m hm, hextB m hm, hextS m hm, hE'' m hm, (G m).chartDelta2_flag (hG m hm) (hs m hm)])
    pair_sub pair_quot

end ChartFlag

/-! ### 2. The special metric of 10.6 -/

/-- **The package that suffices for 10.6**: as `RankTwoSpecialMetric`, but the Bott–Chern
integrals of the two filtrations are only required to be *equal*. -/
structure RankTwoSpecialMetricEq (QF QG : FiltrationData T 2) where
  intF : Fun
  intG : Fun
  ptF : Fun
  ptG : Fun
  pair_split_F : QF.pairLog 0 1 = intF + ptF
  pair_split_G : QG.pairLog 0 1 = intG + ptG
  point_terms_vanish_F : ptF = 0
  point_terms_vanish_G : ptG = 0
  bottChern_eq : T.int11 (QF.delta2 0 + QF.delta2 1) = T.int11 (QG.delta2 0 + QG.delta2 1)
  /-- Lemma 10.6 (algebraic): `⟨ℓ,m⟩ = ±⟨m,ℓ⟩`, so the pairing integrals agree. -/
  swap_symmetric : intF = intG

/-- The original package gives the weaker one. -/
def RankTwoSpecialMetric.toEq {QF QG : FiltrationData T 2} (S : RankTwoSpecialMetric QF QG) :
    RankTwoSpecialMetricEq QF QG where
  intF := S.intF
  intG := S.intG
  ptF := S.ptF
  ptG := S.ptG
  pair_split_F := S.pair_split_F
  pair_split_G := S.pair_split_G
  point_terms_vanish_F := S.point_terms_vanish_F
  point_terms_vanish_G := S.point_terms_vanish_G
  bottChern_eq := by rw [S.bottChern_vanish_F, S.bottChern_vanish_G]
  swap_symmetric := S.swap_symmetric

/-- **10.6.** For the special metric `u(F,G) = 0` in rank two (equal Bott–Chern integrals). -/
theorem rankTwo_u_eq_zero_of_eq {QF QG : FiltrationData T 2} (S : RankTwoSpecialMetricEq QF QG) :
    QF.ic2LogNorm 2 - QG.ic2LogNorm 2 = 0 := by
  have hF : QF.ic2LogNorm 2 = QF.pairLog 0 1 - T.int11 (QF.delta2 0 + QF.delta2 1) := by
    simp [FiltrationData.ic2LogNorm, FiltrationData.pairSum, sum_range_succ]
  have hG : QG.ic2LogNorm 2 = QG.pairLog 0 1 - T.int11 (QG.delta2 0 + QG.delta2 1) := by
    simp [FiltrationData.ic2LogNorm, FiltrationData.pairSum, sum_range_succ]
  rw [hF, hG, S.bottChern_eq, S.pair_split_F, S.pair_split_G, S.point_terms_vanish_F,
    S.point_terms_vanish_G, S.swap_symmetric, sub_self]

/-- The point terms `Σₓ nₓ log‖ℓ(x)‖²` of the pairing norm (1.5.1) vanish when `‖ℓ(x)‖ = 1` at
the points of the divisor. -/
theorem pointTerm_eq_zero {X : Type*} (pts : Finset X) (n : X → ℤ) (normSq : X → ℝ)
    (h1 : ∀ x ∈ pts, normSq x = 1) : ∑ x ∈ pts, (n x : ℝ) * Real.log (normSq x) = 0 :=
  sum_eq_zero fun x hx => by rw [h1 x hx, Real.log_one, mul_zero]

section ChartSpecial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Fun Ω11S Ω22 : Type*} [AddCommGroup Fun] [AddCommGroup Ω11S] [AddCommGroup Ω22]
  {T : FamilyForms Fun Ω11S (ℂ → ℂ) Ω22}

/-- **10.6, the Bott–Chern part, at the level of forms.** If near each point the metric is
split (`B ≡ 0`, region `V`) or swap-invariant (`A = D`, `B = Bᴴ`, region `U`), the chart form
`δ²` of the filtration by `L` (frame `(ℓ,m)`) equals that of the filtration by `M` (frame
`(m,ℓ)`). -/
theorem chartDelta2_special {A B D : ℂ → Matrix ι ι ℂ}
    (hcover : ∀ z, (∀ᶠ w in 𝓝 z, B w = 0) ∨
      ((∀ᶠ w in 𝓝 z, A w = D w) ∧ ∀ᶠ w in 𝓝 z, (B w)ᴴ = B w)) :
    chartDelta2 A B D = chartDelta2 D (fun w => (B w)ᴴ) A := by
  funext z
  simp only [chartDelta2]
  congr 1
  rcases hcover z with hV | ⟨hAD, hB⟩
  · rw [bc2Trace_split_local hV,
      bc2Trace_split_local (B := fun w => (B w)ᴴ) (hV.mono fun w h => by simp [h])]
  · exact bc2Trace_swap_local hAD hB

/-- **Inhabitant of `RankTwoSpecialMetricEq` in the chart model.** `QF`, `QG` are the
filtrations of the rank-two `E` by `L` and by `M`, whose second step forms are the chart forms
of `(A, B, D)` and `(D, Bᴴ, A)`; the pairing norms split as integral plus point terms
`Σ nₓ log‖·‖²`, with norm `1` at the points (the choice of 10.6). Only the algebraic symmetry
`hswap` of Lemma 10.6 remains a hypothesis. -/
def RankTwoSpecialMetricEq.ofChart (QF QG : FiltrationData T 2) {A B D : ℂ → Matrix ι ι ℂ}
    (hcover : ∀ z, (∀ᶠ w in 𝓝 z, B w = 0) ∨
      ((∀ᶠ w in 𝓝 z, A w = D w) ∧ ∀ᶠ w in 𝓝 z, (B w)ᴴ = B w))
    (dF0 : QF.delta2 0 = 0) (dF1 : QF.delta2 1 = chartDelta2 A B D)
    (dG0 : QG.delta2 0 = 0) (dG1 : QG.delta2 1 = chartDelta2 D (fun w => (B w)ᴴ) A)
    {X : Type*} (ofReal : ℝ →+ Fun) (intF intG : Fun) (ptsF ptsG : Finset X) (nF nG : X → ℤ)
    (νF νG : X → ℝ)
    (hpairF : QF.pairLog 0 1 = intF + ofReal (∑ x ∈ ptsF, (nF x : ℝ) * Real.log (νF x)))
    (hpairG : QG.pairLog 0 1 = intG + ofReal (∑ x ∈ ptsG, (nG x : ℝ) * Real.log (νG x)))
    (hνF : ∀ x ∈ ptsF, νF x = 1) (hνG : ∀ x ∈ ptsG, νG x = 1)
    (hswap : intF = intG) : RankTwoSpecialMetricEq QF QG where
  intF := intF
  intG := intG
  ptF := ofReal (∑ x ∈ ptsF, (nF x : ℝ) * Real.log (νF x))
  ptG := ofReal (∑ x ∈ ptsG, (nG x : ℝ) * Real.log (νG x))
  pair_split_F := hpairF
  pair_split_G := hpairG
  point_terms_vanish_F := by rw [pointTerm_eq_zero ptsF nF νF hνF, map_zero]
  point_terms_vanish_G := by rw [pointTerm_eq_zero ptsG nG νG hνG, map_zero]
  bottChern_eq := by rw [dF0, dF1, dG0, dG1, chartDelta2_special hcover]
  swap_symmetric := hswap

/-- **10.6 in the chart model**: `u(F,G) = 0` for the special metric, given only the algebraic
symmetry of Lemma 10.6. -/
theorem rankTwo_u_eq_zero_chart (QF QG : FiltrationData T 2) {A B D : ℂ → Matrix ι ι ℂ}
    (hcover : ∀ z, (∀ᶠ w in 𝓝 z, B w = 0) ∨
      ((∀ᶠ w in 𝓝 z, A w = D w) ∧ ∀ᶠ w in 𝓝 z, (B w)ᴴ = B w))
    (dF0 : QF.delta2 0 = 0) (dF1 : QF.delta2 1 = chartDelta2 A B D)
    (dG0 : QG.delta2 0 = 0) (dG1 : QG.delta2 1 = chartDelta2 D (fun w => (B w)ᴴ) A)
    {X : Type*} (ofReal : ℝ →+ Fun) (intF intG : Fun) (ptsF ptsG : Finset X) (nF nG : X → ℤ)
    (νF νG : X → ℝ)
    (hpairF : QF.pairLog 0 1 = intF + ofReal (∑ x ∈ ptsF, (nF x : ℝ) * Real.log (νF x)))
    (hpairG : QG.pairLog 0 1 = intG + ofReal (∑ x ∈ ptsG, (nG x : ℝ) * Real.log (νG x)))
    (hνF : ∀ x ∈ ptsF, νF x = 1) (hνG : ∀ x ∈ ptsG, νG x = 1)
    (hswap : intF = intG) : QF.ic2LogNorm 2 - QG.ic2LogNorm 2 = 0 :=
  rankTwo_u_eq_zero_of_eq (RankTwoSpecialMetricEq.ofChart QF QG hcover dF0 dF1 dG0 dG1 ofReal
    intF intG ptsF ptsG nF nG νF νG hpairF hpairG hνF hνG hswap)

end ChartSpecial

/-! ### 3. The bridge for 2.4.4: `ddc` on the line is a multiple of the Laplacian -/

/-- Functions of class `C²` on the line `A¹ = ℂ`. -/
def C2Fun : AddSubgroup (ℂ → ℝ) where
  carrier := {f | ContDiff ℝ 2 f}
  add_mem' := fun {f g} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) => hf.add hg
  zero_mem' := (contDiff_const : ContDiff ℝ 2 fun _ : ℂ => (0 : ℝ))
  neg_mem' := fun {f} (hf : ContDiff ℝ 2 f) => hf.neg

/-- Second derivative of `f` at `z` along the real direction `v`. -/
def dir2 (f : ℂ → ℝ) (z v : ℂ) : ℝ := deriv (deriv fun x : ℝ => f (z + x * v)) 0

/-- The Laplacian `∂²ₓ + ∂²ᵧ` at `z`. -/
def lapAt (f : ℂ → ℝ) (z : ℂ) : ℝ := dir2 f z 1 + dir2 f z Complex.I

theorem lapAt_zero (g : ℂ → ℝ) : lapAt g 0 = lap0 g := by
  simp [lapAt, dir2, lap0]

theorem contDiff_line {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z v : ℂ) :
    ContDiff ℝ 2 fun x : ℝ => f (z + x * v) :=
  hf.comp (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const))

theorem dir2_add {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (z v : ℂ) :
    dir2 (f + g) z v = dir2 f z v + dir2 g z v := by
  have h1 := contDiff_line hf z v
  have h2 := contDiff_line hg z v
  have d1 : ContDiff ℝ 1 (deriv fun x : ℝ => f (z + x * v)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) _ from h1)).2.2
  have d2 : ContDiff ℝ 1 (deriv fun x : ℝ => g (z + x * v)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) _ from h2)).2.2
  have e : (deriv fun x : ℝ => (f + g) (z + x * v)) =
      fun x => deriv (fun x : ℝ => f (z + x * v)) x + deriv (fun x : ℝ => g (z + x * v)) x := by
    funext x
    exact deriv_fun_add ((h1.differentiable (by norm_num)) x) ((h2.differentiable (by norm_num)) x)
  rw [dir2, e, deriv_fun_add ((d1.differentiable one_ne_zero) 0) ((d2.differentiable one_ne_zero) 0)]
  rfl

/-- **`(1/2πi) d'd''` on the line**, as the `dx ∧ dy` coefficient: `−(1/4π) Δ`. -/
def discDdc : C2Fun →+ (ℂ → ℝ) where
  toFun f := fun z => -(1 / (4 * Real.pi)) * lapAt f z
  map_zero' := by
    funext z; simp [lapAt, dir2]
  map_add' f g := by
    funext z
    simp only [AddSubgroup.coe_add, Pi.add_apply, lapAt, dir2_add f.2 g.2]
    ring

/-- A concrete `FamilyForms` over the line with the honest `ddcS` (the total-space part is
taken trivial here; `const_of_disc_family` allows any). -/
def discFamilyForms : FamilyForms C2Fun (ℂ → ℝ) PUnit PUnit where
  ddcS := discDdc
  ddc := 0
  wedge := 0
  int11 := 0
  int22 := 0
  stokes := fun _ => by simp

/-- **2.4.4, bridged.** If for every `t₀` the function `z ↦ U(t₀ + |z|²)` is `u(F,G)` of a
family of filtrations over a form calculus whose `ddcS` is the honest `(1/2πi)d'd''` on the
line, then `U` is constant. -/
theorem const_of_disc_family {Ω11 Ω22 : Type*} [AddCommGroup Ω11] [AddCommGroup Ω22]
    (T : FamilyForms C2Fun (ℂ → ℝ) Ω11 Ω22) (hT : ∀ φ, T.ddcS φ = discDdc φ)
    (U : ℝ → ℝ) (hU : ContDiff ℝ 2 U)
    (hfam : ∀ t₀ : ℝ, ∃ (r : ℕ) (ι : Type) (P : FiltrationFamily T r ι) (i j : ι),
      ((P.u i j : C2Fun) : ℂ → ℝ) = fun z => U (t₀ + ‖z‖ ^ 2)) (a b : ℝ) : U a = U b := by
  refine const_of_radial_harmonic U (hU.of_le (by norm_num)) (fun t₀ => ?_) a b
  obtain ⟨r, ι, P, i, j, hu⟩ := hfam t₀
  have h := congrFun (P.ddcS_u i j) 0
  rw [hT] at h
  change -(1 / (4 * Real.pi)) * lapAt (P.u i j : ℂ → ℝ) 0 = 0 at h
  have hpi : -(1 / (4 * Real.pi)) ≠ 0 := by
    have := Real.pi_pos; field_simp; norm_num
  have h' := (mul_eq_zero.mp h).resolve_left hpi
  rwa [hu, lapAt_zero] at h'

end ArithCoh.Jorgenson.DeligneIC2
