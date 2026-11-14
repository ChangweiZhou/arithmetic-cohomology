module

public import RequestProject.Jorgenson.ForwardJorgensonGenusLawCurves
public import RequestProject.Jorgenson.Degeneration.GeometricPairCharOneNode
public import RequestProject.Jorgenson.Surface.ZeroModeInvarianceTate
public import RequestProject.Jorgenson.Surface.PaperJP1Spectrum
public import RequestProject.Jorgenson.Surface.ZetaZeroGenusScalarShift
public import RequestProject.Jorgenson.Surface.ZetaZeroGenusSpinShift
public import RequestProject.Jorgenson.Degeneration.FibreMarkingAssembly

/-!
# Milestone M0: the honest conditional Theorem 3.13 for Jorgenson's J

`ROADMAP.md` ("Joint decisions", "Adopted plan for the cited inputs"), `ROADMAP_REVIEW.md` §5.

## Statement

`jorgenson_theorem_3_13_M0`: for every `GeometricSurface` `X` in `M0Class`, i.e.
* admissible (`Admissible`: connected, `h⁰(S) = 0`, period matrix and characteristic coming from a
  symplectic marking of rank = genus and the spin characteristic) of genus ≥ 2, or
* admissible of genus 1 and a Tate model (`TateModel`: literally a Tate plumbing fibre), or
* `p1Surface` (P¹, round metric, O(−1)),

  `X.J = (1 − thetaGenus X) · a(0)`,  `a(0) = jorgensonA0 ζ'(−1)`,

with `X.J = surfacePaperJ …` (rfl, `M0_J_eq_surfacePaperJ`). `jorgenson_theorem_3_13_M0'` is the
same with C4 replaced by the double-difference gate input `hdd` (`GluingGate`);
`jorgenson_theorem_3_13_M0_closure` replaces C2 by the iterated-plumbing closure clause.

## Hypothesis structures (all `Prop`s about concrete objects)

* `SupplyOfPairs`: for each `n` a `GeometricOneNodePair` of connected compact bases of marking
  ranks `n + 1`, `n` (matched collars, common parameters `τ m → 0` are fields of the pair).
* `FayBaseData`: Codex's Fay data `N, P, k` with `N.parameter (m + k) = τ m`, base markings with
  `P.oldPeriodMatrix = periodMatrix`, base spin characteristics `ε` and base characteristic `ε/2`,
  fibre markings `FibreMarkingInput`, fibre characteristic `= char/2`.
* `LowGenusModels`: the genus-1 surfaces used by the (2,1) and (3,2) pairs are Tate models; the
  genus-0 base of the (2,1) pair is the P¹ base model.
* `CitedDeligne`: C1 (genus ≥ 3) and C2 (genus 2, flagged), on admissible surfaces.
* `CitedJoLu`: C3 (`CitedInputs.CitedInputC3`).
* `CitedTheta`: C5 (`GenusEqMarkingCard`, `SpinThetaVanishing` on bases/fibres,
  `BaseSpinNoHarmonic`, an empty P¹ marking, `h⁰(O(−1)) = 0`).
* `P1Normalization`: atlas independence on P¹ (four-chart vs two-chart atlas, at the round
  metric) and conformality of every background metric on P¹ to the round one.
* `GluingC4` (C4 on every pair) or `GluingGate` (`Lcap`, `hdd` on every pair).

## Proved here (not assumed)

* C1′ on Tate models (`TateModel.J_eq_zero`, from `tate_plumbingPaperJ_eq_zero_uncond`);
* J(P¹) = a(0) (`p1Surface_J_eq_a0`) and the (2,1) genus-0 base value `P1Model.J_eq` (metric
  independence `surfacePaperJ_metric_independent''` + the P¹ normalization inputs);
* admissibility of P¹, of the bases and (eventually) of the fibres;
* `CharacteristicMatchingNS` (`charMatchingNS`, from `char_node`, `restrictChar_char`);
* the scalar ζ(0) bridge (`scalarZetaZeroShift`) and the spin ζ(0) bridge (`spinShift`, from
  h⁰ = 0 on fibres via `eventually_fibreSpinNoHarmonic_of_fibreMarking` and on bases);
* C4 from the gate in M0′ (`c4_of_gate`);
* all pairs: `toThetaOneNodePairChar` (Thm 2.4, Lemma 3.6 and the limit relation), restricted to
  admissible surfaces (`PairOps.restrict`), then `GenusLawCurves.theorem_3_13_curves`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.ForwardJorgensonM0

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Theta
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1 (ProjLine p1Atlas p1Spin p1RoundMetric p1PaperJ)

/-! ### Generic helpers -/

/-- J depends on the period/characteristic data only through `‖θ[α,β]‖²(0,Ω)`. -/
theorem surfacePaperJ_theta_congr {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    (S : FiniteHolAtlas M) (Q : SpinAtlas S) (A : AtlasMetric S.chart)
    {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    {Ω : Matrix κ κ ℂ} {α β : κ → ℝ} {Ω' : Matrix κ' κ' ℂ} {α' β' : κ' → ℝ}
    (h : thetaCharNormSq Ω α β = thetaCharNormSq Ω' α' β') :
    surfacePaperJ S Q A Ω α β = surfacePaperJ S Q A Ω' α' β' := by
  unfold surfacePaperJ paperJ
  rw [h]

/-- With an empty index type, `‖θ‖² = 1` (the paper's convention log‖θ‖² = 0 in genus 0). -/
theorem thetaCharNormSq_of_isEmpty {κ : Type} [Fintype κ] [DecidableEq κ] [IsEmpty κ]
    (Ω : Matrix κ κ ℂ) (α β : κ → ℝ) : thetaCharNormSq Ω α β = 1 := by
  unfold thetaCharNormSq riemannThetaChar
  rw [Matrix.det_isEmpty, Real.sqrt_one, one_mul, tsum_eq_single (default : κ → ℤ)
    (fun b hb => absurd (Subsingleton.elim b default) hb)]
  simp [thetaCharTerm]

/-! ### Admissible surfaces -/

/-- **Admissible `GeometricSurface`s**: the class on which the cited constancy statements C1/C2
are asserted. The carrier is connected; `h⁰(S) = 0` for the spin line (even, non-vanishing θ);
and the period matrix and characteristic are not free: there is a symplectic marking `m` with
`genus = rank m` (`GenusEqMarkingCard`), `period = periodMatrix m`, and the characteristic is
`ε/2` for the spin characteristic `ε` of the spin structure with respect to `m`. -/
def Admissible (X : GeometricSurface) : Prop :=
  ConnectedSpace X.carrier ∧ (spinCocycle X.spin).h0 = 0 ∧
    ∃ (m : ArithCoh.Theta.SymplecticMarking X.atlas X.ι) (ε : ArithCoh.Theta.HalfChar X.ι),
      ArithCoh.Theta.GenusEqMarkingCard X.atlas m ∧
      X.period = ArithCoh.Theta.periodMatrix X.atlas m ∧
      ArithCoh.Theta.IsSpinCharacteristic X.atlas m (spinCocycle X.spin)
        (spinData_spinCocycle X.spin) ε ∧
      X.charα = (fun i => ((ε.1 i).val : ℝ) / 2) ∧ X.charβ = (fun i => ((ε.2 i).val : ℝ) / 2)

/-- The type of admissible surfaces: the `Surf` of `GenusLawCurves` used by M0. -/
abbrev AdmSurf : Type 1 := {X : GeometricSurface // Admissible X}

/-- The genus on admissible surfaces (`thetaGenus`, the theta package's analytic genus). -/
abbrev admGenus (X : AdmSurf) : ℕ := thetaGenus X.1

/-- Jorgenson's J on admissible surfaces (`GeometricSurface.J = surfacePaperJ …`). -/
abbrev admJ (X : AdmSurf) : ℝ := X.1.J

/-! ### The paper's value a(0) and P¹ -/

/-- The paper's explicit constant a(0) = `jorgensonA0 ζ'(−1)` (Def 1.3 = Thm 6.3). -/
abbrev a0 : ℝ :=
  ArithCoh.Archimedean.Wentworth.jorgensonA0 ArithCoh.Jorgenson.ForwardSphere.zetaPrimeNegOne

/-- **P¹** with the two-chart atlas, the round metric µ_ah and S = O(−1), as a
`GeometricSurface` (empty period matrix). -/
def p1Surface : GeometricSurface where
  carrier := ProjLine
  atlas := p1Atlas
  spin := p1Spin
  metric := p1RoundMetric
  ι := Fin 0
  period := 0
  charα := 0
  charβ := 0

/-- Sanity: J(P¹) is literally `p1PaperJ`. -/
theorem p1Surface_J : p1Surface.J = p1PaperJ := rfl

/-- **J(P¹) = a(0)**, unconditionally (`P1.p1PaperJ_eq_a0_uncond`). -/
theorem p1Surface_J_eq_a0 : p1Surface.J = a0 :=
  ArithCoh.Archimedean.AtlasPort.PaperJ.P1.p1PaperJ_eq_a0_uncond.2.1

instance projLine_connected : ConnectedSpace ProjLine := by
  have h : IsConnected (range ((↑) : ℂ → ProjLine)) :=
    isConnected_range OnePoint.continuous_coe
  have hd : closure (range ((↑) : ℂ → ProjLine)) = univ := OnePoint.denseRange_coe.closure_eq
  rw [connectedSpace_iff_univ, ← hd]
  exact h.closure

/-! ### Genus-1 models: Tate fibres (C1′) -/

/-- **The Tate fibre**: the plumbed P¹ (`tateBase`, four-chart atlas, S = O(−1)) at parameter
`τ`, with the grafted metric of a background `A`, the period `(τ′)` and the characteristic of
the Tate spin kind. -/
def tateSurface (τ : Parameter) (A : AtlasMetric (baseMetricChart (X := ProjLine))) :
    GeometricSurface :=
  fibreSurface tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁ tateP1_he₂
    tateP1_hcharts A (tateOmega τ) (tateCharA τ) (tateCharB τ)

/-- Sanity: J of the Tate fibre is literally `plumbingPaperJ` of the Tate plumbing data. -/
theorem tateSurface_J_def (τ : Parameter) (A : AtlasMetric (baseMetricChart (X := ProjLine))) :
    (tateSurface τ A).J = plumbingPaperJ tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2
      tateP1_he₁ tateP1_he₂ tateP1_hcharts A (tateOmega τ) (tateCharA τ) (tateCharB τ) := rfl

/-- **C1′ on Tate fibres, unconditionally** (`tate_plumbingPaperJ_eq_zero_uncond`). -/
theorem tateSurface_J (τ : Parameter) (A : AtlasMetric (baseMetricChart (X := ProjLine))) :
    (tateSurface τ A).J = 0 :=
  tate_plumbingPaperJ_eq_zero_uncond τ A

/-- **Tate model.** `X` is literally a Tate plumbing fibre `Fiber tateBase τ` (atlas, spin
atlas and grafted metric of some background `A`), carrying *some* marking data `(Ω, α, β)`
whose theta norm is that of the Tate marking `((τ′), tate characteristic)`. -/
def TateModel (X : GeometricSurface) : Prop :=
  ∃ (τ : Parameter) (A : AtlasMetric (baseMetricChart (X := ProjLine))) (κ : Type)
    (_ : Fintype κ) (_ : DecidableEq κ) (Ω : Matrix κ κ ℂ) (α β : κ → ℝ),
    X = fibreSurface tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateP1_he₁ tateP1_he₂
      tateP1_hcharts A Ω α β ∧
    thetaCharNormSq Ω α β = thetaCharNormSq (tateOmega τ) (tateCharA τ) (tateCharB τ)

theorem tateModel_tateSurface (τ : Parameter) (A : AtlasMetric (baseMetricChart (X := ProjLine))) :
    TateModel (tateSurface τ A) :=
  ⟨τ, A, Fin 1, inferInstance, inferInstance, _, _, _, rfl, rfl⟩

/-- **J = 0 on Tate models.** -/
theorem TateModel.J_eq_zero {X : GeometricSurface} (h : TateModel X) : X.J = 0 := by
  obtain ⟨τ, A, κ, _, _, Ω, α, β, rfl, hθ⟩ := h
  rw [← tateSurface_J τ A]
  exact surfacePaperJ_theta_congr _ _ _ hθ

/-! ### Genus-0 model and the P¹ normalization -/

/-- **P¹ base model.** `X` is the base P¹ in the four-chart atlas `tateP1Atlas` carrying the two
marked charts of `tateBase`, with S = O(−1) (`tateP1Spin`) and the background metric `A₀` read on
that atlas, and an empty marking. This is the genus-0 base of a (2,1) pair whose genus-0 member
is the Tate plumbing. -/
def P1Model (X : GeometricSurface) : Prop :=
  ∃ (A₀ : AtlasMetric (baseMetricChart (X := ProjLine))) (κ : Type) (_ : Fintype κ)
    (_ : DecidableEq κ) (_ : IsEmpty κ) (Ω : Matrix κ κ ℂ) (α β : κ → ℝ),
    X = baseSurface tateP1Atlas tateP1Spin tateP1_hcharts A₀ Ω α β

/-- **P¹ normalization inputs (atlas and metric independence on P¹).**
* `M₀` is the round metric µ_ah read on the four-chart atlas (`round`: on the charts
  `(s, false) = p1Chart s` it is `p1RoundMetric`);
* `atlas` (**atlas independence**, the instance of `AtlasIndependence*`'s
  `spectralInvariants_of_common_atlas` for the sub-atlas `p1Atlas ⊂ tateP1Atlas`): J computed on
  the four-chart atlas with `M₀` is J computed on the two-chart atlas with µ_ah;
* `conformal`: every background metric `A₀` of P¹, read on the four-chart atlas, is a conformal
  change `e^Φ M₀` of `M₀` (uniformization of the metric on P¹).
Metric independence itself is **proved** (`surfacePaperJ_metric_independent''`), using
`h⁰(O(−1)) = 0`. -/
structure P1Normalization where
  M₀ : AtlasMetric tateP1Atlas.chart
  round : ∀ (s : Bool) (z : ℂ), M₀.weight (s, false) z = p1RoundMetric.weight s z
  atlas : surfacePaperJ tateP1Atlas tateP1Spin M₀ (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 0 = p1PaperJ
  conformal : ∀ A₀ : AtlasMetric (baseMetricChart (X := ProjLine)),
    ∃ W : ComplexFibreSmoothWeight (surfaceScalarAtlas tateP1Atlas),
      CitedInputs.baseAtlasMetric tateP1Atlas tateP1_hcharts A₀ =
        conformalAtlasMetric tateP1Atlas M₀ W

/-- **`pair21_B₀`-type statement.** A P¹ base model has J = J(P¹) = a(0), from the P¹
normalization inputs, metric independence (proved) and `h⁰(O(−1)) = 0`. -/
theorem P1Model.J_eq (hN : P1Normalization) (h0 : (spinCocycle tateP1Spin).h0 = 0)
    {X : GeometricSurface} (hX : P1Model X) : X.J = p1Surface.J := by
  obtain ⟨A₀, κ, _, _, _, Ω, α, β, rfl⟩ := hX
  obtain ⟨W, hW⟩ := hN.conformal A₀
  have h0' := (zeroModeCard_eq_h0 (spinLineAtlas tateP1Spin) (spinAnalyticPartition tateP1Spin)
    (spinAnalyticArea tateP1Spin hN.M₀) (spinAnalyticMetric tateP1Spin hN.M₀)).trans h0
  change surfacePaperJ tateP1Atlas tateP1Spin
    (CitedInputs.baseAtlasMetric tateP1Atlas tateP1_hcharts A₀) Ω α β = p1PaperJ
  rw [hW, surfacePaperJ_metric_independent'' tateP1Atlas tateP1Spin hN.M₀ W inferInstance h0'
    Ω α β, ← hN.atlas]
  exact surfacePaperJ_theta_congr _ _ _
    (by rw [thetaCharNormSq_of_isEmpty, thetaCharNormSq_of_isEmpty])

/-! ### Generic operations on `GenusLawCurves.OneNodePair` -/

namespace PairOps

open GenusLawCurves

universe u

variable {Surf : Type u} {genus : Surf → ℕ} {J : Surf → ℝ}

/-- Relabel the genera of a pair along equalities (all data unchanged). -/
def castGenus {g₁ g₀ g₁' g₀' : ℕ} (h₁ : g₁ = g₁') (h₀ : g₀ = g₀')
    (p : OneNodePair genus J g₁ g₀) : OneNodePair genus J g₁' g₀' where
  α := p.α
  L := p.L
  neBot := p.neBot
  F₁ := p.F₁
  F₀ := p.F₀
  B₁ := p.B₁
  B₀ := p.B₀
  genus_F₁ := h₁ ▸ p.genus_F₁
  genus_F₀ := h₀ ▸ p.genus_F₀
  genus_B₁ := h₁ ▸ p.genus_B₁
  genus_B₀ := h₀ ▸ p.genus_B₀
  limit := p.limit

open Classical in
/-- **Restriction to an admissible class.** If the members are eventually in `Adm` and the bases
are in `Adm`, the pair is a pair on the subtype `{X // Adm X}` (members outside `Adm`, which occur
only finitely often, are replaced by the base; this does not affect any eventual statement). -/
def restrict (Adm : Surf → Prop) {g₁ g₀ : ℕ} (p : OneNodePair genus J g₁ g₀)
    (hF₁ : ∀ᶠ t in p.L, Adm (p.F₁ t)) (hF₀ : ∀ᶠ t in p.L, Adm (p.F₀ t))
    (hB₁ : Adm p.B₁) (hB₀ : Adm p.B₀) :
    OneNodePair (fun X : {X // Adm X} => genus X.1) (fun X => J X.1) g₁ g₀ where
  α := p.α
  L := p.L
  neBot := p.neBot
  F₁ t := if h : Adm (p.F₁ t) then ⟨p.F₁ t, h⟩ else ⟨p.B₁, hB₁⟩
  F₀ t := if h : Adm (p.F₀ t) then ⟨p.F₀ t, h⟩ else ⟨p.B₀, hB₀⟩
  B₁ := ⟨p.B₁, hB₁⟩
  B₀ := ⟨p.B₀, hB₀⟩
  genus_F₁ := by
    filter_upwards [p.genus_F₁, hF₁] with t h1 h2
    simp only [dif_pos h2, h1]
  genus_F₀ := by
    filter_upwards [p.genus_F₀, hF₀] with t h1 h2
    simp only [dif_pos h2, h1]
  genus_B₁ := p.genus_B₁
  genus_B₀ := p.genus_B₀
  limit := by
    refine p.limit.congr' ?_
    filter_upwards [hF₁, hF₀] with t h1 h0
    simp only [dif_pos h1, dif_pos h0]

open Classical in
/-- The restricted members are eventually the original ones. -/
theorem restrict_F₁ (Adm : Surf → Prop) {g₁ g₀ : ℕ} (p : OneNodePair genus J g₁ g₀)
    (hF₁ hF₀ hB₁ hB₀) : ∀ᶠ t in p.L, ((restrict Adm p hF₁ hF₀ hB₁ hB₀).F₁ t).1 = p.F₁ t := by
  filter_upwards [hF₁] with t h
  show ((if h : Adm (p.F₁ t) then (⟨p.F₁ t, h⟩ : {X // Adm X}) else ⟨p.B₁, hB₁⟩).1) = p.F₁ t
  rw [dif_pos h]

open Classical in
theorem restrict_F₀ (Adm : Surf → Prop) {g₁ g₀ : ℕ} (p : OneNodePair genus J g₁ g₀)
    (hF₁ hF₀ hB₁ hB₀) : ∀ᶠ t in p.L, ((restrict Adm p hF₁ hF₀ hB₁ hB₀).F₀ t).1 = p.F₀ t := by
  filter_upwards [hF₀] with t h
  show ((if h : Adm (p.F₀ t) then (⟨p.F₀ t, h⟩ : {X // Adm X}) else ⟨p.B₀, hB₀⟩).1) = p.F₀ t
  rw [dif_pos h]

theorem restrict_B₁ (Adm : Surf → Prop) {g₁ g₀ : ℕ} (p : OneNodePair genus J g₁ g₀)
    (hF₁ hF₀ hB₁ hB₀) : (restrict Adm p hF₁ hF₀ hB₁ hB₀).B₁.1 = p.B₁ := rfl

theorem restrict_B₀ (Adm : Surf → Prop) {g₁ g₀ : ℕ} (p : OneNodePair genus J g₁ g₀)
    (hF₁ hF₀ hB₁ hB₀) : (restrict Adm p hF₁ hF₀ hB₁ hB₀).B₀.1 = p.B₀ := rfl

theorem restrict_L (Adm : Surf → Prop) {g₁ g₀ : ℕ} (p : OneNodePair genus J g₁ g₀)
    (hF₁ hF₀ hB₁ hB₀) : (restrict Adm p hF₁ hF₀ hB₁ hB₀).L = p.L := rfl

end PairOps

/-! ### Admissibility of the concrete surfaces -/

section AdmissibleSurfaces

open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]

/-- A base `X′` with a marking of rank = genus, the period matrix of the marking, characteristic
`ε/2` for the spin characteristic `ε`, and `h⁰(X′, S) = 0`, is admissible. -/
theorem baseSurface_admissible [ConnectedSpace X] (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (Q : SpinAtlas S)
    {κ : Type} [Fintype κ] [DecidableEq κ] (Ω : Matrix κ κ ℂ) (α β : κ → ℝ)
    (m : ArithCoh.Theta.SymplecticMarking S κ) (hm : ArithCoh.Theta.GenusEqMarkingCard S m)
    (hΩ : Ω = ArithCoh.Theta.periodMatrix S m) (ε : ArithCoh.Theta.HalfChar κ)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) ε)
    (hα : α = fun i => ((ε.1 i).val : ℝ) / 2) (hβ : β = fun i => ((ε.2 i).val : ℝ) / 2)
    (hS : CitedInputs.BaseSpinNoHarmonic S hcharts A Q) :
    Admissible (baseSurface S Q hcharts A Ω α β) :=
  ⟨‹ConnectedSpace X›, (baseSpinNoHarmonic_iff_h0_eq_zero S hcharts A Q).mp hS,
    m, ε, hm, hΩ, hε, hα, hβ⟩

/-- **A plumbing fibre is admissible** once its marking input (`FibreMarkingInput`, which gives
the marking and `hΩF`), the genus of the fibre (`GenusEqMarkingCard`), `h⁰(S) = 0` on the fibre
(`FibreSpinNoHarmonic`) and the fibre characteristic `= char/2` are given. -/
theorem fibreSurface_admissible [PreconnectedSpace X] (B : BaseCharts X) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (Q : SpinAtlas S) (e₁ e₂ : S.ι)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
    {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)
    (m : ArithCoh.Theta.SymplecticMarking S ι) (k : ℕ)
    (I : FibreMarkingInput hcharts he₁ he₂ N D m k)
    (hmF : ArithCoh.Theta.GenusEqMarkingCard _ I.marking)
    (hNH : ArithCoh.Jorgenson.Gluing.FibreSpinNoHarmonic B (N.parameter k) S hcharts A Q e₁ e₂
      he₁ he₂)
    (fα fβ : ι ⊕ Unit → ℝ) (hfα : fα = fun j => (((I.char Q).1 j).val : ℝ) / 2)
    (hfβ : fβ = fun j => (((I.char Q).2 j).val : ℝ) / 2) :
    Admissible (fibreSurface B (N.parameter k) S Q e₁ e₂ he₁ he₂ hcharts A
      (N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) k) fα fβ) :=
  ⟨inferInstanceAs (ConnectedSpace (Fiber B (N.parameter k))),
    (isEmpty_zeroIndex_iff_h0_eq_zero _ _ _ _).mp hNH,
    I.marking, I.char Q, hmF, I.bPeriodMatrix_eq, I.isSpinCharacteristic_char Q, hfα, hfβ⟩

/-- **P¹ is admissible**, given a (necessarily empty) marking of `p1Atlas` of rank = genus and
`h⁰(O(−1)) = 0`. -/
theorem p1Surface_admissible (mP1 : ArithCoh.Theta.SymplecticMarking p1Atlas (Fin 0))
    (hmP1 : ArithCoh.Theta.GenusEqMarkingCard p1Atlas mP1) (h0 : (spinCocycle p1Spin).h0 = 0) :
    Admissible p1Surface :=
  ⟨projLine_connected, h0, mP1, _, hmP1, funext fun i => i.elim0, rfl,
    funext fun i => i.elim0, funext fun i => i.elim0⟩

theorem thetaGenus_p1Surface (mP1 : ArithCoh.Theta.SymplecticMarking p1Atlas (Fin 0))
    (hmP1 : ArithCoh.Theta.GenusEqMarkingCard p1Atlas mP1) : thetaGenus p1Surface = 0 :=
  hmP1.trans (Fintype.card_fin 0)

end AdmissibleSurfaces

/-! ### One member of a pair: fibre facts from the fibre-marking inputs -/

section Member

open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X] [PreconnectedSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X))) (Q : SpinAtlas S) (e₁ e₂ : S.ι)
  (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
  {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1} (D : FixedBPeriodData N r hr hr1)
  (m : ArithCoh.Theta.SymplecticMarking S ι)

/-- **Characteristic matching from the fibre marking.** If the fibre characteristic is
`char/2` for the spin characteristic `char` of the plumbed spin structure w.r.t. the fibre
marking, then it is the base characteristic `ε₀/2` extended by `0` (A-part) and by a free node
value (B-part): `CharacteristicMatchingNS` for this member. Uses `char_node` (NS along the core
circle) and `restrictChar_char` (the plumbed spin structure is `Q` on the exterior). -/
theorem fibreChar_matching {n : ℕ} (I : FibreMarkingInput hcharts he₁ he₂ N D m n)
    (ε₀ : ArithCoh.Theta.HalfChar ι)
    (hε : ArithCoh.Theta.IsSpinCharacteristic S m (spinCocycle Q) (spinData_spinCocycle Q) ε₀)
    (bα bβ : ι → ℝ)
    (hb : bα = (fun i => ((ε₀.1 i).val : ℝ) / 2) ∧ bβ = (fun i => ((ε₀.2 i).val : ℝ) / 2))
    (fα fβ : ι ⊕ Unit → ℝ)
    (hf : fα = (fun j => (((I.char Q).1 j).val : ℝ) / 2) ∧
      fβ = (fun j => (((I.char Q).2 j).val : ℝ) / 2)) :
    fα = Sum.elim bα 0 ∧ ∃ b : Unit → ℝ, fβ = Sum.elim bβ b := by
  have hnode := I.char_node Q
  have hres := I.restrictChar_char Q ε₀ hε
  have h1 : ∀ a, (I.char Q).1 (Sum.inl a) = ε₀.1 a := fun a =>
    congrArg (fun c : ArithCoh.Theta.HalfChar ι => c.1 a) hres
  have h2 : ∀ a, (I.char Q).2 (Sum.inl a) = ε₀.2 a := fun a =>
    congrArg (fun c : ArithCoh.Theta.HalfChar ι => c.2 a) hres
  refine ⟨funext fun j => ?_, ⟨fun _ => fβ (Sum.inr ()), funext fun j => ?_⟩⟩
  · rcases j with a | u
    · rw [hf.1, hb.1]; simp only [Sum.elim_inl, h1]
    · cases u; rw [hf.1]; simp [hnode]
  · rcases j with a | u
    · rw [hf.2, hb.2]; simp only [Sum.elim_inl, h2]
    · cases u; rfl

/-- **Eventual fibre facts, at the pair's own parameters `τ n`** (Fay index `n + k`):
admissibility of the fibre `GeometricSurface`, a fibre marking with `GenusEqMarkingCard`, and
`h⁰(S) = 0` on the fibre. -/
theorem member_fibre_eventually (k : ℕ) (τ : ℕ → Parameter) (hτ : ∀ n, N.parameter (n + k) = τ n)
    (I : ∀ n, FibreMarkingInput hcharts he₁ he₂ N D m n)
    (hmF : ∀ᶠ n in atTop, ArithCoh.Theta.GenusEqMarkingCard _ (I n).marking)
    (hNH : ∀ᶠ n in atTop, ArithCoh.Jorgenson.Gluing.FibreSpinNoHarmonic B (N.parameter n) S
      hcharts A Q e₁ e₂ he₁ he₂)
    (fα fβ : ι ⊕ Unit → ℝ)
    (hfc : ∀ᶠ n in atTop, fα = (fun j => ((((I n).char Q).1 j).val : ℝ) / 2) ∧
      fβ = (fun j => ((((I n).char Q).2 j).val : ℝ) / 2)) :
    ∀ᶠ n in atTop,
      Admissible (fibreSurface B (τ n) S Q e₁ e₂ he₁ he₂ hcharts A
        (N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) (n + k)) fα fβ) ∧
      (∃ mF : ArithCoh.Theta.SymplecticMarking
          (fibreSurface B (τ n) S Q e₁ e₂ he₁ he₂ hcharts A
            (N.bPeriodMatrix D hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) (n + k))
            fα fβ).atlas (ι ⊕ Unit),
        ArithCoh.Theta.GenusEqMarkingCard _ mF) ∧
      ArithCoh.Jorgenson.Gluing.FibreSpinNoHarmonic B (τ n) S hcharts A Q e₁ e₂ he₁ he₂ := by
  have h := (tendsto_add_atTop_nat k).eventually (hmF.and (hNH.and hfc))
  filter_upwards [h] with n hn
  rw [← hτ n]
  exact ⟨fibreSurface_admissible B S hcharts A Q e₁ e₂ he₁ he₂ N D m (n + k) (I (n + k)) hn.1
      hn.2.1 fα fβ hn.2.2.1 hn.2.2.2, ⟨(I (n + k)).marking, hn.1⟩, hn.2.1⟩

end Member

/-! ## The hypothesis structures of M0 -/

open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking

/-- **One geometric pair of genera (n + 2, n + 1).** Connected compact bases `X₁, X₀` (genera
`n + 1`, `n`, via `card₁, card₀` and `GenusEqMarkingCard`) and a `GeometricOneNodePair`, which
carries the marked disks, atlases, spin data, background metrics, the common plumbing
parameters `τ m → 0` (same rate) and the isometric collars `MatchedMarkedDisks`. -/
structure GeometricPairData (n : ℕ) where
  X₁ : Type
  [top₁ : TopologicalSpace X₁]
  [t2₁ : T2Space X₁]
  [cs₁ : ChartedSpace ℂ X₁]
  [man₁ : IsManifold complexModel ∞ X₁]
  [compact₁ : CompactSpace X₁]
  [conn₁ : ConnectedSpace X₁]
  X₀ : Type
  [top₀ : TopologicalSpace X₀]
  [t2₀ : T2Space X₀]
  [cs₀ : ChartedSpace ℂ X₀]
  [man₀ : IsManifold complexModel ∞ X₀]
  [compact₀ : CompactSpace X₀]
  [conn₀ : ConnectedSpace X₀]
  ι₁ : Type
  [fin₁ : Fintype ι₁]
  [dec₁ : DecidableEq ι₁]
  ι₀ : Type
  [fin₀ : Fintype ι₀]
  [dec₀ : DecidableEq ι₀]
  /-- the geometric pair (no analytic fields) -/
  pair : GeometricOneNodePair X₁ X₀ ι₁ ι₀
  /-- rank of the genus-(n+1) base marking -/
  card₁ : Fintype.card ι₁ = n + 1
  /-- rank of the genus-n base marking -/
  card₀ : Fintype.card ι₀ = n

attribute [instance] GeometricPairData.top₁ GeometricPairData.t2₁ GeometricPairData.cs₁
  GeometricPairData.man₁ GeometricPairData.compact₁ GeometricPairData.conn₁
  GeometricPairData.top₀ GeometricPairData.t2₀ GeometricPairData.cs₀ GeometricPairData.man₀
  GeometricPairData.compact₀ GeometricPairData.conn₀ GeometricPairData.fin₁
  GeometricPairData.dec₁ GeometricPairData.fin₀ GeometricPairData.dec₀

/-- **`SupplyOfPairs`**: a geometric pair of genera (g, g − 1) for every g ≥ 2. -/
structure SupplyOfPairs where
  geom : ∀ n, GeometricPairData n

/-- **Fixed-base (Fay) data of one pair.** For each member: Codex's normalized seed collection
`N` and fixed B-period data `P` (D1b), the index shift `k` with `N.parameter (m + k) = τ m`
(common parameters), the base marking `mB` with `P.oldPeriodMatrix = periodMatrix mB` (`hΩ`), the
base spin characteristic `ε` (`hε`) and base characteristic `= ε/2` (`hb`), the fibre markings
`I m : FibreMarkingInput` (D1b marking, all `m`), and the fibre characteristic `= char/2` for
the spin characteristic of the plumbed spin structure w.r.t. the fibre marking (`hfc`). -/
structure FayPairData {n : ℕ} (G : GeometricPairData n) where
  r₁ : ℝ
  hr₁ : 1 / 4 < r₁
  hr1₁ : r₁ < 1
  N₁ : NormalizedSeedCollection (ι := G.ι₁) G.pair.B₁ G.pair.S₁ G.pair.e₁₁ G.pair.e₂₁
  P₁ : FixedBPeriodData N₁ r₁ hr₁ hr1₁
  k₁ : ℕ
  hτ₁ : ∀ m, N₁.parameter (m + k₁) = G.pair.τ m
  mB₁ : ArithCoh.Theta.SymplecticMarking G.pair.S₁ G.ι₁
  hΩ₁ : P₁.oldPeriodMatrix = ArithCoh.Theta.periodMatrix G.pair.S₁ mB₁
  ε₁ : ArithCoh.Theta.HalfChar G.ι₁
  hε₁ : ArithCoh.Theta.IsSpinCharacteristic G.pair.S₁ mB₁ (spinCocycle G.pair.Q₁)
    (spinData_spinCocycle G.pair.Q₁) ε₁
  hb₁ : G.pair.baseα₁ = (fun i => ((ε₁.1 i).val : ℝ) / 2) ∧
    G.pair.baseβ₁ = (fun i => ((ε₁.2 i).val : ℝ) / 2)
  I₁ : ∀ m, FibreMarkingInput G.pair.hcharts₁ G.pair.he₁₁ G.pair.he₂₁ N₁ P₁ mB₁ m
  hfc₁ : ∀ᶠ m in atTop, G.pair.fibreα₁ = (fun j => ((((I₁ m).char G.pair.Q₁).1 j).val : ℝ) / 2) ∧
    G.pair.fibreβ₁ = (fun j => ((((I₁ m).char G.pair.Q₁).2 j).val : ℝ) / 2)
  r₀ : ℝ
  hr₀ : 1 / 4 < r₀
  hr1₀ : r₀ < 1
  N₀ : NormalizedSeedCollection (ι := G.ι₀) G.pair.B₀ G.pair.S₀ G.pair.e₁₀ G.pair.e₂₀
  P₀ : FixedBPeriodData N₀ r₀ hr₀ hr1₀
  k₀ : ℕ
  hτ₀ : ∀ m, N₀.parameter (m + k₀) = G.pair.τ m
  mB₀ : ArithCoh.Theta.SymplecticMarking G.pair.S₀ G.ι₀
  hΩ₀ : P₀.oldPeriodMatrix = ArithCoh.Theta.periodMatrix G.pair.S₀ mB₀
  ε₀ : ArithCoh.Theta.HalfChar G.ι₀
  hε₀ : ArithCoh.Theta.IsSpinCharacteristic G.pair.S₀ mB₀ (spinCocycle G.pair.Q₀)
    (spinData_spinCocycle G.pair.Q₀) ε₀
  hb₀ : G.pair.baseα₀ = (fun i => ((ε₀.1 i).val : ℝ) / 2) ∧
    G.pair.baseβ₀ = (fun i => ((ε₀.2 i).val : ℝ) / 2)
  I₀ : ∀ m, FibreMarkingInput G.pair.hcharts₀ G.pair.he₁₀ G.pair.he₂₀ N₀ P₀ mB₀ m
  hfc₀ : ∀ᶠ m in atTop, G.pair.fibreα₀ = (fun j => ((((I₀ m).char G.pair.Q₀).1 j).val : ℝ) / 2) ∧
    G.pair.fibreβ₀ = (fun j => ((((I₀ m).char G.pair.Q₀).2 j).val : ℝ) / 2)

/-- **`FayBaseData`**: the fixed-base data of every supplied pair. -/
structure FayBaseData (S : SupplyOfPairs) where
  fay : ∀ n, FayPairData (S.geom n)

/-- **`CitedTheta`** (C5, the classical theta package / Faltings T2+ Props) on the relevant
surfaces: `GenusEqMarkingCard` for base and (eventually) fibre markings, `SpinThetaVanishing` on
bases and fibres, `h⁰(X′, S) = 0` on the bases (`BaseSpinNoHarmonic`, i.e. the base spin
structures are even with θ ≠ 0), and for P¹ an (empty) marking with `GenusEqMarkingCard` and
`h⁰(O(−1)) = 0`. -/
structure CitedTheta (S : SupplyOfPairs) (F : FayBaseData S) where
  hm₁ : ∀ n, ArithCoh.Theta.GenusEqMarkingCard (S.geom n).pair.S₁ (F.fay n).mB₁
  hm₀ : ∀ n, ArithCoh.Theta.GenusEqMarkingCard (S.geom n).pair.S₀ (F.fay n).mB₀
  hV₁ : ∀ n, ArithCoh.Theta.SpinThetaVanishing (S.geom n).pair.S₁ (F.fay n).mB₁
    (spinCocycle (S.geom n).pair.Q₁) (spinData_spinCocycle (S.geom n).pair.Q₁)
  hV₀ : ∀ n, ArithCoh.Theta.SpinThetaVanishing (S.geom n).pair.S₀ (F.fay n).mB₀
    (spinCocycle (S.geom n).pair.Q₀) (spinData_spinCocycle (S.geom n).pair.Q₀)
  hS₁ : ∀ n, CitedInputs.BaseSpinNoHarmonic (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁
    (S.geom n).pair.A₁ (S.geom n).pair.Q₁
  hS₀ : ∀ n, CitedInputs.BaseSpinNoHarmonic (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀
    (S.geom n).pair.A₀ (S.geom n).pair.Q₀
  hmF₁ : ∀ n, ∀ᶠ m in atTop, ArithCoh.Theta.GenusEqMarkingCard _ ((F.fay n).I₁ m).marking
  hmF₀ : ∀ n, ∀ᶠ m in atTop, ArithCoh.Theta.GenusEqMarkingCard _ ((F.fay n).I₀ m).marking
  hVF₁ : ∀ n, ∀ᶠ m in atTop, ArithCoh.Theta.SpinThetaVanishing _ ((F.fay n).I₁ m).marking
    (spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₁ ((F.fay n).N₁.parameter m)
      (S.geom n).pair.S₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
      (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.hcharts₁))
    (spinData_spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₁ ((F.fay n).N₁.parameter m)
      (S.geom n).pair.S₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
      (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.hcharts₁))
  hVF₀ : ∀ n, ∀ᶠ m in atTop, ArithCoh.Theta.SpinThetaVanishing _ ((F.fay n).I₀ m).marking
    (spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₀ ((F.fay n).N₀.parameter m)
      (S.geom n).pair.S₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀
      (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.hcharts₀))
    (spinData_spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₀ ((F.fay n).N₀.parameter m)
      (S.geom n).pair.S₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀
      (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.hcharts₀))
  mP1 : ArithCoh.Theta.SymplecticMarking p1Atlas (Fin 0)
  hmP1 : ArithCoh.Theta.GenusEqMarkingCard p1Atlas mP1
  p1_h0 : (spinCocycle p1Spin).h0 = 0

/-- **`CitedDeligne`** (C1, Deligne 11.3/11.4 + Thm 1.2 + Riemann existence; and C2, genus-2
constancy, flagged, review B3): J depends only on the genus on admissible surfaces of genus
≥ 3, resp. genus 2. -/
structure CitedDeligne where
  c1 : ∀ X Y : GeometricSurface, Admissible X → Admissible Y → 3 ≤ thetaGenus X →
    thetaGenus Y = thetaGenus X → Y.J = X.J
  c2 : ∀ X Y : GeometricSurface, Admissible X → Admissible Y → thetaGenus X = 2 →
    thetaGenus Y = 2 → Y.J = X.J

/-- **`CitedJoLu`** (C3, Jorgenson–Lundelius relative O-theory, Thm 3.11 compact-endpoint
form, for all connected same-rate pairs with matched collars). -/
structure CitedJoLu where
  c3 : CitedInputs.CitedInputC3

/-- **`GluingC4`** (C4, Thm 3.12 for S compact-endpoint form) on every supplied pair. -/
structure GluingC4 (S : SupplyOfPairs) where
  c4 : ∀ n, (S.geom n).pair.C4

/-- **`GluingGate`** (C4 replaced by the double-difference input of the convex-cap gate): for
every supplied pair, cap lengths `Lcap n` and the limit `hdd` (B6) of the flat-neck fibre spin
log-determinants minus the capped-base spin log-determinants. -/
structure GluingGate (S : SupplyOfPairs) where
  Lcap : ℕ → ℕ → ℝ
  hdd : ∀ n, Tendsto (fun m =>
      ArithCoh.Jorgenson.Gluing.flatFibreSpinLogDet (S.geom n).pair.B₁ ((S.geom n).pair.τ m)
          (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.Q₁
          (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ -
        ArithCoh.Jorgenson.Gluing.flatFibreSpinLogDet (S.geom n).pair.B₀ ((S.geom n).pair.τ m)
          (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.Q₀
          (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ -
        (ArithCoh.Jorgenson.Gluing.cappedBaseSpinLogDet' (S.geom n).pair.B₁ (S.geom n).pair.S₁
            (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
            (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.Q₁ (Lcap n m) -
          ArithCoh.Jorgenson.Gluing.cappedBaseSpinLogDet' (S.geom n).pair.B₀ (S.geom n).pair.S₀
            (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀
            (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.Q₀ (Lcap n m)))
    atTop (𝓝 0)

/-- **Low-genus adaptation of the supply** (where C1′ and the P¹ normalization enter): the
genus-1 surfaces used by the pairs are Tate models (the fibres of the genus-1 family of the
(2,1) pair, the genus-1 base of the (2,1) pair, the genus-1 base of the (3,2) pair), and the
genus-0 base of the (2,1) pair is the P¹ base model. -/
structure LowGenusModels (S : SupplyOfPairs) (F : FayBaseData S) where
  tate21F₀ : ∀ᶠ m in atTop, TateModel
    ((S.geom 0).pair.fibre₀ (F.fay 0).N₀ (F.fay 0).P₀ (F.fay 0).k₀ m)
  tate21B₁ : TateModel ((S.geom 0).pair.base₁ (F.fay 0).N₁ (F.fay 0).P₁)
  tate32B₀ : TateModel ((S.geom 1).pair.base₀ (F.fay 1).N₀ (F.fay 1).P₀)
  p1B₀ : P1Model ((S.geom 0).pair.base₀ (F.fay 0).N₀ (F.fay 0).P₀)

/-! ## The producer: from the structures to `GenusLawCurves.PairSupply` -/

section Producer

variable {n : ℕ} (G : GeometricPairData n) (D : FayPairData G)

theorem plumbingSpinZeroModes_eq_zero {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold complexModel ∞ X] [CompactSpace X]
    (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (Q : SpinAtlas S) (e₁ e₂ : S.ι)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (h : ArithCoh.Jorgenson.Gluing.FibreSpinNoHarmonic B τ S hcharts A Q e₁ e₂ he₁ he₂) :
    ZetaZeroGenus.plumbingSpinZeroModes B τ S Q e₁ e₂ he₁ he₂ hcharts A = 0 := by
  unfold ZetaZeroGenus.plumbingSpinZeroModes
  rw [@Nat.card_of_isEmpty _ h]
  simp

theorem baseSpinZeroModes_eq_zero {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold complexModel ∞ X] [CompactSpace X] (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) (Q : SpinAtlas S)
    (h : CitedInputs.BaseSpinNoHarmonic S hcharts A Q) :
    ZetaZeroGenus.baseSpinZeroModes S Q hcharts A = 0 := by
  unfold ZetaZeroGenus.baseSpinZeroModes
  rw [@Nat.card_of_isEmpty _ h]
  simp

variable (hm₁ : ArithCoh.Theta.GenusEqMarkingCard G.pair.S₁ D.mB₁)
  (hm₀ : ArithCoh.Theta.GenusEqMarkingCard G.pair.S₀ D.mB₀)
  (hV₁ : ArithCoh.Theta.SpinThetaVanishing G.pair.S₁ D.mB₁ (spinCocycle G.pair.Q₁)
    (spinData_spinCocycle G.pair.Q₁))
  (hV₀ : ArithCoh.Theta.SpinThetaVanishing G.pair.S₀ D.mB₀ (spinCocycle G.pair.Q₀)
    (spinData_spinCocycle G.pair.Q₀))
  (hS₁ : CitedInputs.BaseSpinNoHarmonic G.pair.S₁ G.pair.hcharts₁ G.pair.A₁ G.pair.Q₁)
  (hS₀ : CitedInputs.BaseSpinNoHarmonic G.pair.S₀ G.pair.hcharts₀ G.pair.A₀ G.pair.Q₀)
  (hmF₁ : ∀ᶠ m in atTop, ArithCoh.Theta.GenusEqMarkingCard _ (D.I₁ m).marking)
  (hmF₀ : ∀ᶠ m in atTop, ArithCoh.Theta.GenusEqMarkingCard _ (D.I₀ m).marking)
  (hVF₁ : ∀ᶠ m in atTop, ArithCoh.Theta.SpinThetaVanishing _ (D.I₁ m).marking
    (spinCocycle (plumbingSpinAtlas G.pair.B₁ (D.N₁.parameter m) G.pair.S₁ G.pair.Q₁
      G.pair.e₁₁ G.pair.e₂₁ G.pair.he₁₁ G.pair.he₂₁ G.pair.hcharts₁))
    (spinData_spinCocycle (plumbingSpinAtlas G.pair.B₁ (D.N₁.parameter m) G.pair.S₁ G.pair.Q₁
      G.pair.e₁₁ G.pair.e₂₁ G.pair.he₁₁ G.pair.he₂₁ G.pair.hcharts₁)))
  (hVF₀ : ∀ᶠ m in atTop, ArithCoh.Theta.SpinThetaVanishing _ (D.I₀ m).marking
    (spinCocycle (plumbingSpinAtlas G.pair.B₀ (D.N₀.parameter m) G.pair.S₀ G.pair.Q₀
      G.pair.e₁₀ G.pair.e₂₀ G.pair.he₁₀ G.pair.he₂₀ G.pair.hcharts₀))
    (spinData_spinCocycle (plumbingSpinAtlas G.pair.B₀ (D.N₀.parameter m) G.pair.S₀ G.pair.Q₀
      G.pair.e₁₀ G.pair.e₂₀ G.pair.he₁₀ G.pair.he₂₀ G.pair.hcharts₀)))

include hm₁ hV₁ hS₁ hmF₁ hVF₁ in
/-- Eventual facts on the genus-(n+2) fibres. -/
theorem fibre₁_facts :
    ∀ᶠ m in atTop,
      Admissible (G.pair.fibre₁ D.N₁ D.P₁ D.k₁ m) ∧
      (∃ mF : ArithCoh.Theta.SymplecticMarking (G.pair.fibre₁ D.N₁ D.P₁ D.k₁ m).atlas
          (G.ι₁ ⊕ Unit), ArithCoh.Theta.GenusEqMarkingCard _ mF) ∧
      ArithCoh.Jorgenson.Gluing.FibreSpinNoHarmonic G.pair.B₁ (G.pair.τ m) G.pair.S₁
        G.pair.hcharts₁ G.pair.A₁ G.pair.Q₁ G.pair.e₁₁ G.pair.e₂₁ G.pair.he₁₁ G.pair.he₂₁ :=
  member_fibre_eventually G.pair.B₁ G.pair.S₁ G.pair.hcharts₁ G.pair.A₁ G.pair.Q₁ G.pair.e₁₁
    G.pair.e₂₁ G.pair.he₁₁ G.pair.he₂₁ D.N₁ D.P₁ D.mB₁ D.k₁ G.pair.τ D.hτ₁ D.I₁ hmF₁
    (eventually_fibreSpinNoHarmonic_of_fibreMarking G.pair.B₁ G.pair.S₁ G.pair.hcharts₁
      G.pair.A₁ G.pair.Q₁ G.pair.e₁₁ G.pair.e₂₁ G.pair.he₁₁ G.pair.he₂₁ D.N₁ D.P₁ D.mB₁ hm₁
      D.hΩ₁ hV₁ D.ε₁ D.hε₁ hS₁ D.I₁ hVF₁) _ _ D.hfc₁

include hm₀ hV₀ hS₀ hmF₀ hVF₀ in
/-- Eventual facts on the genus-(n+1) fibres. -/
theorem fibre₀_facts :
    ∀ᶠ m in atTop,
      Admissible (G.pair.fibre₀ D.N₀ D.P₀ D.k₀ m) ∧
      (∃ mF : ArithCoh.Theta.SymplecticMarking (G.pair.fibre₀ D.N₀ D.P₀ D.k₀ m).atlas
          (G.ι₀ ⊕ Unit), ArithCoh.Theta.GenusEqMarkingCard _ mF) ∧
      ArithCoh.Jorgenson.Gluing.FibreSpinNoHarmonic G.pair.B₀ (G.pair.τ m) G.pair.S₀
        G.pair.hcharts₀ G.pair.A₀ G.pair.Q₀ G.pair.e₁₀ G.pair.e₂₀ G.pair.he₁₀ G.pair.he₂₀ :=
  member_fibre_eventually G.pair.B₀ G.pair.S₀ G.pair.hcharts₀ G.pair.A₀ G.pair.Q₀ G.pair.e₁₀
    G.pair.e₂₀ G.pair.he₁₀ G.pair.he₂₀ D.N₀ D.P₀ D.mB₀ D.k₀ G.pair.τ D.hτ₀ D.I₀ hmF₀
    (eventually_fibreSpinNoHarmonic_of_fibreMarking G.pair.B₀ G.pair.S₀ G.pair.hcharts₀
      G.pair.A₀ G.pair.Q₀ G.pair.e₁₀ G.pair.e₂₀ G.pair.he₁₀ G.pair.he₂₀ D.N₀ D.P₀ D.mB₀ hm₀
      D.hΩ₀ hV₀ D.ε₀ D.hε₀ hS₀ D.I₀ hVF₀) _ _ D.hfc₀

include D in
/-- **`CharacteristicMatchingNS` is derived** from the fibre-characteristic inputs `hfc`. -/
theorem charMatchingNS : G.pair.CharacteristicMatchingNS := by
  obtain ⟨m₁, hm₁⟩ := D.hfc₁.exists
  obtain ⟨m₀, hm₀⟩ := D.hfc₀.exists
  obtain ⟨a₁, b₁⟩ := fibreChar_matching G.pair.B₁ G.pair.S₁ G.pair.hcharts₁ G.pair.Q₁ G.pair.e₁₁
    G.pair.e₂₁ G.pair.he₁₁ G.pair.he₂₁ D.N₁ D.P₁ D.mB₁ (D.I₁ m₁) D.ε₁ D.hε₁ _ _ D.hb₁ _ _ hm₁
  obtain ⟨a₀, b₀⟩ := fibreChar_matching G.pair.B₀ G.pair.S₀ G.pair.hcharts₀ G.pair.Q₀ G.pair.e₁₀
    G.pair.e₂₀ G.pair.he₁₀ G.pair.he₂₀ D.N₀ D.P₀ D.mB₀ (D.I₀ m₀) D.ε₀ D.hε₀ _ _ D.hb₀ _ _ hm₀
  exact ⟨a₁, b₁, a₀, b₀⟩

include hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀ in
/-- **The spin ζ(0) bridge is derived** (`spinZetaZeroShift_of_noSpinZeroModes`): h⁰(S) = 0 on
the fibres (from the fibre markings) and on the bases. -/
theorem spinShift : G.pair.SpinZetaZeroShift :=
  G.pair.spinZetaZeroShift_of_noSpinZeroModes
    ⟨((fibre₁_facts G D hm₁ hV₁ hS₁ hmF₁ hVF₁).and (fibre₀_facts G D hm₀ hV₀ hS₀ hmF₀ hVF₀)).mono
        fun _ h => ⟨plumbingSpinZeroModes_eq_zero _ _ _ _ _ _ _ _ _ _ h.1.2.2,
          plumbingSpinZeroModes_eq_zero _ _ _ _ _ _ _ _ _ _ h.2.2.2⟩,
      baseSpinZeroModes_eq_zero _ _ _ _ hS₁, baseSpinZeroModes_eq_zero _ _ _ _ hS₀⟩

/-- **The concrete one-node pair** (`ThetaBridge.GeometricOneNodePair.toThetaOneNodePairChar`)
with genus `thetaGenus` and J = `GeometricSurface.J`, genera relabelled to (n + 2, n + 1). C3
from `CitedInputC3`, the scalar ζ(0) bridge proved (`scalarZetaZeroShift`), the spin ζ(0)
bridge derived (`spinShift`), characteristic matching derived (`charMatchingNS`). -/
def thetaPair (hC3 : CitedInputs.CitedInputC3) (hC4 : G.pair.C4) :
    GenusLawCurves.OneNodePair thetaGenus GeometricSurface.J (n + 2) (n + 1) :=
  PairOps.castGenus (by rw [G.card₁]) (by rw [G.card₀])
    (GeometricOneNodePair.toThetaOneNodePairChar G.pair D.N₁ D.P₁ D.k₁ D.N₀ D.P₀ D.k₀
      D.mB₁ hm₁ D.mB₀ hm₀
      ((fibre₁_facts G D hm₁ hV₁ hS₁ hmF₁ hVF₁).mono fun _ h => h.2.1)
      ((fibre₀_facts G D hm₀ hV₀ hS₀ hmF₀ hVF₀).mono fun _ h => h.2.1)
      D.hΩ₁ D.hΩ₀ hV₁ hV₀ D.ε₁ D.ε₀ D.hε₁ D.hε₀ D.hb₁ D.hb₀ hS₁ hS₀ D.hτ₁ D.hτ₀
      (charMatchingNS G D) (G.pair.c3_of_citedInputC3 hC3) hC4 G.pair.scalarZetaZeroShift
      (spinShift G D hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀))

/-- **The concrete pair on admissible surfaces.** -/
def admPair (hC3 : CitedInputs.CitedInputC3) (hC4 : G.pair.C4) :
    GenusLawCurves.OneNodePair admGenus admJ (n + 2) (n + 1) :=
  PairOps.restrict Admissible
    (thetaPair G D hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀ hC3 hC4)
    ((fibre₁_facts G D hm₁ hV₁ hS₁ hmF₁ hVF₁).mono fun _ h => h.1)
    ((fibre₀_facts G D hm₀ hV₀ hS₀ hmF₀ hVF₀).mono fun _ h => h.1)
    (baseSurface_admissible G.pair.S₁ G.pair.hcharts₁ G.pair.A₁ G.pair.Q₁ _ _ _ D.mB₁ hm₁ D.hΩ₁
      D.ε₁ D.hε₁ D.hb₁.1 D.hb₁.2 hS₁)
    (baseSurface_admissible G.pair.S₀ G.pair.hcharts₀ G.pair.A₀ G.pair.Q₀ _ _ _ D.mB₀ hm₀ D.hΩ₀
      D.ε₀ D.hε₀ D.hb₀.1 D.hb₀.2 hS₀)

/-- Sanity: the members of `admPair` are eventually the concrete plumbing fibres. -/
theorem admPair_F₁ (hC3 : CitedInputs.CitedInputC3) (hC4 : G.pair.C4) :
    ∀ᶠ m in (atTop : Filter ℕ),
      ((admPair G D hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀ hC3 hC4).F₁ m).1 =
        G.pair.fibre₁ D.N₁ D.P₁ D.k₁ m :=
  PairOps.restrict_F₁ Admissible (thetaPair G D hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀ hC3 hC4)
    _ _ _ _

theorem admPair_F₀ (hC3 : CitedInputs.CitedInputC3) (hC4 : G.pair.C4) :
    ∀ᶠ m in (atTop : Filter ℕ),
      ((admPair G D hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀ hC3 hC4).F₀ m).1 =
        G.pair.fibre₀ D.N₀ D.P₀ D.k₀ m :=
  PairOps.restrict_F₀ Admissible (thetaPair G D hm₁ hm₀ hV₁ hV₀ hS₁ hS₀ hmF₁ hmF₀ hVF₁ hVF₀ hC3 hC4)
    _ _ _ _

end Producer

/-! ## Assembly -/

/-- P¹ as an admissible surface. -/
def p1Adm (mP1 : ArithCoh.Theta.SymplecticMarking p1Atlas (Fin 0))
    (hmP1 : ArithCoh.Theta.GenusEqMarkingCard p1Atlas mP1) (h0 : (spinCocycle p1Spin).h0 = 0) :
    AdmSurf :=
  ⟨p1Surface, p1Surface_admissible mP1 hmP1 h0⟩

section Assembly

variable (S : SupplyOfPairs) (F : FayBaseData S) (T : CitedTheta S F) (Jo : CitedJoLu)


/-- The genus-1 class used for C1′: admissible Tate models of genus 1. -/
def tateClass (X : AdmSurf) : Prop := thetaGenus X.1 = 1 ∧ TateModel X.1

/-- **C1′ on `tateClass`, proved** (from `tate_plumbingPaperJ_eq_zero_uncond`). -/
theorem c1'_tateClass : GenusLawCurves.C1' admGenus admJ tateClass :=
  fun _ hX => ⟨hX.1, hX.2.J_eq_zero⟩

/-- The concrete pair of genera (n + 2, n + 1) of the supply, on admissible surfaces. -/
def supplyPair (hC4 : ∀ n, (S.geom n).pair.C4) (n : ℕ) :
    GenusLawCurves.OneNodePair admGenus admJ (n + 2) (n + 1) :=
  admPair (S.geom n) (F.fay n) (T.hm₁ n) (T.hm₀ n) (T.hV₁ n) (T.hV₀ n) (T.hS₁ n) (T.hS₀ n)
    (T.hmF₁ n) (T.hmF₀ n) (T.hVF₁ n) (T.hVF₀ n) Jo.c3 (hC4 n)

/-- Sanity: the members of the supplied pairs are, eventually, the concrete plumbing fibres
and the bases are the concrete bases. -/
theorem supplyPair_F₁ (hC4 : ∀ n, (S.geom n).pair.C4) (n : ℕ) :
    ∀ᶠ m in (atTop : Filter ℕ), ((supplyPair S F T Jo hC4 n).F₁ m).1 =
      (S.geom n).pair.fibre₁ (F.fay n).N₁ (F.fay n).P₁ (F.fay n).k₁ m :=
  admPair_F₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem supplyPair_F₀ (hC4 : ∀ n, (S.geom n).pair.C4) (n : ℕ) :
    ∀ᶠ m in (atTop : Filter ℕ), ((supplyPair S F T Jo hC4 n).F₀ m).1 =
      (S.geom n).pair.fibre₀ (F.fay n).N₀ (F.fay n).P₀ (F.fay n).k₀ m :=
  admPair_F₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem supplyPair_B₁ (hC4 : ∀ n, (S.geom n).pair.C4) (n : ℕ) :
    (supplyPair S F T Jo hC4 n).B₁.1 = (S.geom n).pair.base₁ (F.fay n).N₁ (F.fay n).P₁ := rfl

theorem supplyPair_B₀ (hC4 : ∀ n, (S.geom n).pair.C4) (n : ℕ) :
    (supplyPair S F T Jo hC4 n).B₀.1 = (S.geom n).pair.base₀ (F.fay n).N₀ (F.fay n).P₀ := rfl

/-- A P¹ base model that is admissible has J = J(P¹). -/
theorem P1Model.J_eq_of_admissible (hN : P1Normalization) {X : GeometricSurface}
    (hX : P1Model X) (hA : Admissible X) : X.J = p1Surface.J := by
  obtain ⟨A₀, κ, _, _, _, Ω, α, β, rfl⟩ := hX
  exact P1Model.J_eq hN hA.2.1 ⟨A₀, κ, inferInstance, inferInstance, inferInstance, Ω, α, β, rfl⟩

/-- **The `PairSupply` of `GenusLawCurves`** for J on admissible surfaces, from the concrete
pairs, the low-genus models and the P¹ normalization. -/
def pairSupply (L : LowGenusModels S F) (hN : P1Normalization) (hC4 : ∀ n, (S.geom n).pair.C4) :
    GenusLawCurves.PairSupply admGenus admJ (p1Adm T.mP1 T.hmP1 T.p1_h0) tateClass where
  pair := supplyPair S F T Jo hC4
  pair21_B₀ := P1Model.J_eq_of_admissible hN L.p1B₀ (supplyPair S F T Jo hC4 0).B₀.2
  pair21_B₁ := ⟨by
      have h := (supplyPair S F T Jo hC4 0).genus_B₁
      simp only [admGenus] at h
      omega, L.tate21B₁⟩
  pair21_F₀ := by
    have h1 := supplyPair_F₀ S F T Jo hC4 0
    have h2 := (supplyPair S F T Jo hC4 0).genus_F₀
    have h3 := L.tate21F₀
    refine (h1.and (h2.and h3)).mono fun m hm => ⟨hm.2.1, ?_⟩
    rw [hm.1]
    exact hm.2.2
  pair32_B₀ := ⟨by
      have h := (supplyPair S F T Jo hC4 1).genus_B₀
      simp only [admGenus] at h
      omega, L.tate32B₀⟩

/-- C1 on admissible surfaces, from `CitedDeligne`. -/
theorem c1_adm (hD : CitedDeligne) : GenusLawCurves.C1 admGenus admJ :=
  fun X Y h3 hY => hD.c1 X.1 Y.1 X.2 Y.2 h3 hY

/-- C2 on admissible surfaces, from `CitedDeligne`. -/
theorem c2_adm (hD : CitedDeligne) : GenusLawCurves.C2 admGenus admJ :=
  fun X Y hX hY => hD.c2 X.1 Y.1 X.2 Y.2 hX hY

end Assembly

/-! ## Milestone M0 -/

/-- **The class of surfaces covered by M0**: admissible surfaces of genus ≥ 2, admissible
genus-1 Tate models, and P¹ (with its round metric). -/
def M0Class (X : GeometricSurface) : Prop :=
  (Admissible X ∧ (2 ≤ thetaGenus X ∨ (thetaGenus X = 1 ∧ TateModel X))) ∨ X = p1Surface

/-- **Core of M0**, with C4 on every pair as a hypothesis in its unbundled form. -/
theorem m0_core (S : SupplyOfPairs) (F : FayBaseData S) (L : LowGenusModels S F)
    (hD : CitedDeligne) (Jo : CitedJoLu) (T : CitedTheta S F) (hN : P1Normalization)
    (hC4 : ∀ n, (S.geom n).pair.C4) (X : GeometricSurface) (hX : M0Class X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 := by
  have hP1 : admGenus (p1Adm T.mP1 T.hmP1 T.p1_h0) = 0 := thetaGenus_p1Surface T.mP1 T.hmP1
  have key := GenusLawCurves.theorem_3_13_curves hP1 (c1_adm hD) (c2_adm hD) c1'_tateClass
    (pairSupply S F T Jo L hN hC4)
  have hJP1 : admJ (p1Adm T.mP1 T.hmP1 T.p1_h0) = a0 := p1Surface_J_eq_a0
  rcases hX with ⟨hA, hX⟩ | rfl
  · refine (key ⟨X, hA⟩ ?_).trans (by rw [hJP1])
    rcases hX with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact (key (p1Adm T.mP1 T.hmP1 T.p1_h0) (Or.inr (Or.inr rfl))).trans (by rw [hJP1]; rfl)

/-- **Milestone M0: Theorem 3.13 for Jorgenson's J on the concrete surfaces.**

For every `GeometricSurface` `X` in `M0Class` (admissible of genus ≥ 2, an admissible genus-1
Tate model, or P¹),

  `X.J = (1 − thetaGenus X) · a(0)`,  `a(0) = jorgensonA0 ζ'(−1)`,

where `X.J = surfacePaperJ …` is Jorgenson's J (`GeometricSurface.J`, rfl) and `thetaGenus` is
the analytic genus of the theta package. The remaining inputs are the named hypothesis
structures `SupplyOfPairs`, `FayBaseData`, `LowGenusModels`, `CitedDeligne` (C1, C2),
`CitedJoLu` (C3), `CitedTheta` (C5), `P1Normalization` (atlas independence and conformality on
P¹) and `GluingC4` (C4). -/
theorem jorgenson_theorem_3_13_M0 (S : SupplyOfPairs) (F : FayBaseData S)
    (L : LowGenusModels S F) (hD : CitedDeligne) (Jo : CitedJoLu) (T : CitedTheta S F)
    (hN : P1Normalization) (hC4 : GluingC4 S) (X : GeometricSurface) (hX : M0Class X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  m0_core S F L hD Jo T hN hC4.c4 X hX

/-- **C4 from the double-difference gate** on every supplied pair
(`theorem312Compact_of_flatConvexCapDoubleDifference_fibreMarking`). -/
theorem c4_of_gate (S : SupplyOfPairs) (F : FayBaseData S) (T : CitedTheta S F)
    (hG : GluingGate S) (n : ℕ) : (S.geom n).pair.C4 :=
  theorem312Compact_of_flatConvexCapDoubleDifference_fibreMarking
    (S.geom n).pair.B₁ (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁
    (S.geom n).pair.B₀ (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀
    (S.geom n).pair.τ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
    (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀
    (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀
    (F.fay n).N₁ (F.fay n).P₁ (F.fay n).k₁ (F.fay n).N₀ (F.fay n).P₀ (F.fay n).k₀
    (F.fay n).mB₁ (F.fay n).mB₀ (S.geom n).pair.matched (hG.Lcap n)
    (F.fay n).hτ₁ (F.fay n).hτ₀ (T.hm₁ n) (T.hm₀ n) (F.fay n).hΩ₁ (F.fay n).hΩ₀
    (T.hV₁ n) (T.hV₀ n) (F.fay n).ε₁ (F.fay n).ε₀ (F.fay n).hε₁ (F.fay n).hε₀
    (F.fay n).I₁ (F.fay n).I₀ (T.hVF₁ n) (T.hVF₀ n) (T.hS₁ n) (T.hS₀ n) (hG.hdd n)

/-- **Milestone M0′**: M0 with C4 replaced by the gate's double-difference input `hdd`
(`GluingGate`). -/
theorem jorgenson_theorem_3_13_M0' (S : SupplyOfPairs) (F : FayBaseData S)
    (L : LowGenusModels S F) (hD : CitedDeligne) (Jo : CitedJoLu) (T : CitedTheta S F)
    (hN : P1Normalization) (hG : GluingGate S) (X : GeometricSurface) (hX : M0Class X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  m0_core S F L hD Jo T hN (c4_of_gate S F T hG) X hX

/-! ## Variant: C2 replaced by the iterated-plumbing closure (review B3, option R-a) -/

/-- **`CitedDeligneC1`**: C1 only (C2 is then derived from the closure clause). -/
structure CitedDeligneC1 where
  c1 : ∀ X Y : GeometricSurface, Admissible X → Admissible Y → 3 ≤ thetaGenus X →
    thetaGenus Y = thetaGenus X → Y.J = X.J

/-- **The closure clause** for the supplied (2,1) pair: every admissible genus-2 surface is the
genus-2 base of a (3,2) pair (on admissible surfaces) whose genus-1 base is in `tateClass` and
whose genus-2 family reparametrizes the genus-2 family of the supplied (2,1) pair. Its
geometric producer is `IteratedPlumbing.closurePair_hclose` (fibres are bases). -/
def ClosureClause (S : SupplyOfPairs) (F : FayBaseData S) (T : CitedTheta S F) (Jo : CitedJoLu)
    (hC4 : ∀ n, (S.geom n).pair.C4) : Prop :=
  ∀ X : AdmSurf, admGenus X = 2 → ∃ q : GenusLawCurves.OneNodePair admGenus admJ 3 2,
    q.B₁ = X ∧ tateClass q.B₀ ∧
      GenusLawCurves.FamilyReparam (supplyPair S F T Jo hC4 0).F₁ (supplyPair S F T Jo hC4 0).L
        q.F₀ q.L

/-- **M0 with C2 derived from the closure clause** (`GenusLawCurves.genus_law_of_closure`). -/
theorem jorgenson_theorem_3_13_M0_closure (S : SupplyOfPairs) (F : FayBaseData S)
    (L : LowGenusModels S F) (hD : CitedDeligneC1) (Jo : CitedJoLu) (T : CitedTheta S F)
    (hN : P1Normalization) (hC4 : GluingC4 S) (hcl : ClosureClause S F T Jo hC4.c4)
    (X : GeometricSurface) (hX : M0Class X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 := by
  have h1 : GenusLawCurves.C1 admGenus admJ := fun X Y h3 hY => hD.c1 X.1 Y.1 X.2 Y.2 h3 hY
  have hJP1 : admJ (p1Adm T.mP1 T.hmP1 T.p1_h0) = a0 := p1Surface_J_eq_a0
  rcases hX with ⟨hA, h2 | h1'⟩ | rfl
  · exact (GenusLawCurves.genus_law_of_closure (X := (⟨X, hA⟩ : AdmSurf)) h1 c1'_tateClass
      (pairSupply S F T Jo L hN hC4.c4) hcl h2).trans (by rw [hJP1])
  · exact (GenusLawCurves.genus_law_of_G₁ (X := (⟨X, hA⟩ : AdmSurf))
      (P1 := p1Adm T.mP1 T.hmP1 T.p1_h0) c1'_tateClass h1').trans (by rw [hJP1])
  · rw [thetaGenus_p1Surface T.mP1 T.hmP1, p1Surface_J_eq_a0]
    push_cast
    ring

/-! ## Sanity (anti-vacuity, review B1) -/

/-- The conclusion is about the concrete invariant: `GeometricSurface.J` is `surfacePaperJ` of
the surface's atlas, spin atlas, metric, period matrix and characteristic. -/
theorem M0_J_eq_surfacePaperJ (X : GeometricSurface) :
    X.J = surfacePaperJ X.atlas X.spin X.metric X.period X.charα X.charβ := rfl

/-- On the fibres of the supplied pairs the invariant is `plumbingPaperJ` of the plumbing data. -/
theorem M0_fibre_J_eq_plumbingPaperJ (S : SupplyOfPairs) (F : FayBaseData S) (n m : ℕ) :
    ((S.geom n).pair.fibre₁ (F.fay n).N₁ (F.fay n).P₁ (F.fay n).k₁ m).J =
      plumbingPaperJ (S.geom n).pair.B₁ ((S.geom n).pair.τ m) (S.geom n).pair.S₁
        (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁
        (S.geom n).pair.he₂₁ (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁
        ((F.fay n).N₁.bPeriodMatrix (F.fay n).P₁ (S.geom n).pair.hcharts₁
          (S.geom n).pair.hfirst₁ (S.geom n).pair.hsecond₁ (m + (F.fay n).k₁))
        (S.geom n).pair.fibreα₁ (S.geom n).pair.fibreβ₁ := rfl

/-- `p1Surface` is in the M0 class, and on it the conclusion is the (unconditional)
normalization J(P¹) = a(0); the Tate fibres are Tate models with J = 0. -/
theorem M0_sanity :
    M0Class p1Surface ∧ p1Surface.J = p1PaperJ ∧ p1Surface.J = a0 ∧
      ∀ (τ : Parameter) (A : AtlasMetric (baseMetricChart (X := ProjLine))),
        TateModel (tateSurface τ A) ∧ (tateSurface τ A).J = 0 :=
  ⟨Or.inr rfl, rfl, p1Surface_J_eq_a0, fun τ A => ⟨tateModel_tateSurface τ A, tateSurface_J τ A⟩⟩

end ArithCoh.Jorgenson.ForwardJorgensonM0
