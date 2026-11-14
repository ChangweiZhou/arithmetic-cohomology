module

public import RequestProject.Jorgenson.ForwardJorgensonM0
public import RequestProject.Jorgenson.Degeneration.TateGenusOneVanishing

/-!
# The P¹ normalization of M0, discharged

**Finding.** `P1Normalization` (`ForwardJorgensonM0`) is *unsatisfiable as stated*
(`not_P1Normalization`): its field `conformal` is an equality of `AtlasMetric` structures, so it
forces the weights of `baseAtlasMetric A₀` and of `e^Φ M₀` to agree at every `z ∈ ℂ`, also off
the chart targets, where `A₀` is unconstrained and `Φ` is extended by `0`. Hence
`jorgenson_theorem_3_13_M0` as stated is vacuous in `hN`.

**Repair.** `P1NormalizationOnTargets` asks `conformal` only on chart targets (all J sees,
`surfacePaperJ_congr`); it is inhabited (`p1NormalizationOnTargets`):
* `M₀ = tateP1RoundMetric`: µ_ah recharted to `tateP1Atlas`; on `(s, false)` it is
  `p1RoundMetric` everywhere (`tateP1RoundMetric_round`);
* `atlas` (`tateP1_atlas_J`): the scalar line of `p1Atlas` is *definitionally* the sub-atlas
  `restrictAtlas · (·, false)` of the scalar line of `tateP1Atlas` (`scalar_restrict_eq`), the spin
  line of `p1Spin` is *equal* to the restricted spin line of `tateP1Spin` (`spin_restrict_eq`, the
  factors `chartRoot false = 1`); `restrictEnergySectionEquiv` + partition independence;
* `conformal`: `Φ = log(A₀/M₀)` (`logRatioWeight`, `conformal_logRatio_weight`).

Then `P1Model.J_eq_uncond`, and `jorgenson_theorem_3_13_M0_noP1` / `…_M0'_noP1`: M0 / M0′ with
the hypothesis `P1Normalization` removed (the assembly `pairSupply`/`m0_core` re-done with the
proved P¹ step).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.ForwardJorgensonM0

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.PaperJ
open ArithCoh.Archimedean.AtlasPort.AtlasIndependence
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Theta
open ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ThetaBridge

/-! ### The round metric on the four-chart atlas -/

theorem p1_tate_union_holo (i j : Bool ⊕ (Bool × Bool)) :
    transition (Sum.elim p1Chart tateP1Chart) i j ∈ complexGroupoid := by
  have hall : ∀ k : Bool ⊕ (Bool × Bool),
      Sum.elim p1Chart tateP1Chart k ∈ complexGroupoid.maximalAtlas ProjLine := by
    rintro (k | k)
    · exact p1Chart_mem_maximalAtlas k
    · exact tateP1Chart_mem k
  exact complexGroupoid.compatible_of_mem_maximalAtlas (hall i) (hall j)

/-- The round metric µ_ah read on the four-chart atlas `tateP1Atlas`. -/
def tateP1RoundMetric : AtlasMetric tateP1Atlas.chart :=
  p1RoundMetric.rechart tateP1Atlas.chart p1_tate_union_holo tateP1Atlas.cover

theorem tateP1RoundMetric_round (s : Bool) (z : ℂ) :
    tateP1RoundMetric.weight (s, false) z = p1RoundMetric.weight s z := by
  have htgt : ∀ s : Bool, (p1Chart s).target = univ := by
    intro s; cases s
    · exact chartN_target
    · exact chartS_target
  have hz : z ∈ (tateP1Atlas.chart (s, false)).target := by
    change z ∈ (p1Chart s).target
    rw [htgt]; exact mem_univ z
  have hz' : z ∈ (p1Chart s).target := hz
  have h := p1RoundMetric.readWeight_eq tateP1Atlas.chart p1_tate_union_holo (s, false) hz s
    ((p1Chart s).map_target hz')
  have hd : deriv (transition (Sum.elim p1Chart tateP1Chart) (.inr (s, false)) (.inl s)) z = 1 :=
    transition_deriv_self (fun _ : Unit => p1Chart s) () hz'
  have hv : p1Chart s ((tateP1Atlas.chart (s, false)).symm z) = z := (p1Chart s).right_inv hz'
  change p1RoundMetric.readWeight tateP1Atlas.chart (s, false) z = _
  rw [h]
  change Complex.normSq (deriv (transition (Sum.elim p1Chart tateP1Chart) (.inr (s, false))
    (.inl s)) z) * p1RoundMetric.weight s (p1Chart s ((tateP1Atlas.chart (s, false)).symm z)) = _
  rw [hd, Complex.normSq_one, one_mul, hv]

/-! ### Atlas independence: the two-chart sub-atlas -/

/-- The sub-atlas `p1Atlas ⊂ tateP1Atlas`. -/
abbrev p1Sub : Bool → Bool × Bool := fun s => (s, false)

theorem scalar_restrict_eq :
    restrictAtlas (surfaceScalarAtlas tateP1Atlas) p1Sub p1Atlas.cover =
      surfaceScalarAtlas p1Atlas := rfl

theorem lineAtlas_eq_of {M : Type} [TopologicalSpace M] {𝔛 𝔜 : LineAtlas M}
    (hι : 𝔛.ι = 𝔜.ι) (hc : HEq 𝔛.chart 𝔜.chart) (hk : HEq 𝔛.coeff 𝔜.coeff) : 𝔛 = 𝔜 := by
  cases 𝔛; cases 𝔜
  cases hι; cases hc; cases hk; rfl

theorem spin_restrict_eq :
    restrictAtlas (spinLineAtlas tateP1Spin) p1Sub p1Atlas.cover = spinLineAtlas p1Spin := by
  refine lineAtlas_eq_of rfl HEq.rfl (heq_of_eq ?_)
  funext k l z
  change spinLineCoeff tateP1Spin (k, false) (l, false) z = spinLineCoeff p1Spin k l z
  by_cases hz : z ∈ (transition p1Atlas.chart k l).source
  · rw [spinLineCoeff_of_mem p1Spin k l hz, spinLineCoeff_of_mem tateP1Spin (k, false) (l, false) hz,
      tateP1Spin_change]
    simp [chartRoot]
    rfl
  · exact ((spinLineAtlas tateP1Spin).coeff_zero (k, false) (l, false) z hz).trans
      ((spinLineAtlas p1Spin).coeff_zero k l z hz).symm

/-- Energy equivalence along an equality of line atlases. -/
def energyEquivOfEq {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {𝔛 𝔜 : LineAtlas M} (h : 𝔛 = 𝔜)
    (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (P' : ComplexFibreFiniteFramePartition 𝔜) (A' : ComplexFibreSmoothAreaDensity 𝔜)
    (H' : ComplexFibreSmoothLineCoefficientMetric 𝔜)
    (hA : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      A.weight i z = A'.weight (cast (congrArg LineAtlas.ι h) i) z)
    (hH : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      H.weight i z = H'.weight (cast (congrArg LineAtlas.ι h) i) z) :
    EnergySectionEquiv 𝔛 P A H 𝔜 P' A' H' := by
  subst h
  exact partitionEnergySectionEquiv P P' hA hH

theorem tateP1_scalar_invariants :
    paperStructureConst (surfaceScalarAtlas tateP1Atlas) (surfaceScalarPartition tateP1Atlas)
        (surfaceScalarArea tateP1Atlas tateP1RoundMetric) (surfaceScalarMetric tateP1Atlas) =
      paperStructureConst (surfaceScalarAtlas p1Atlas) (surfaceScalarPartition p1Atlas)
        (surfaceScalarArea p1Atlas p1RoundMetric) (surfaceScalarMetric p1Atlas) := by
  have σ := (restrictEnergySectionEquiv (surfaceScalarAtlas tateP1Atlas) p1Sub p1Atlas.cover
    (surfaceScalarPartition tateP1Atlas) (surfaceScalarPartition p1Atlas)
    (surfaceScalarArea tateP1Atlas tateP1RoundMetric) (surfaceScalarMetric tateP1Atlas)).trans
    (partitionEnergySectionEquiv (𝔛 := surfaceScalarAtlas p1Atlas)
      (surfaceScalarPartition p1Atlas) (surfaceScalarPartition p1Atlas)
      (A' := surfaceScalarArea p1Atlas p1RoundMetric) (H' := surfaceScalarMetric p1Atlas)
      (fun s z _ => tateP1RoundMetric_round s z) (fun _ _ _ => rfl))
  exact (spectralInvariants_of_sectionEquiv σ).2.2.2.2.2

theorem tateP1_spin_invariants :
    paperLogDet (spinLineAtlas tateP1Spin) (spinAnalyticPartition tateP1Spin)
        (spinAnalyticArea tateP1Spin tateP1RoundMetric)
        (spinAnalyticMetric tateP1Spin tateP1RoundMetric) =
      paperLogDet (spinLineAtlas p1Spin) (spinAnalyticPartition p1Spin)
        (spinAnalyticArea p1Spin p1RoundMetric) (spinAnalyticMetric p1Spin p1RoundMetric) := by
  have σ := (restrictEnergySectionEquiv (spinLineAtlas tateP1Spin) p1Sub p1Atlas.cover
    (spinAnalyticPartition tateP1Spin)
    (anyPartition (restrictAtlas (spinLineAtlas tateP1Spin) p1Sub p1Atlas.cover))
    (spinAnalyticArea tateP1Spin tateP1RoundMetric)
    (spinAnalyticMetric tateP1Spin tateP1RoundMetric)).trans
    (energyEquivOfEq spin_restrict_eq _ _ _ (spinAnalyticPartition p1Spin)
      (spinAnalyticArea p1Spin p1RoundMetric) (spinAnalyticMetric p1Spin p1RoundMetric)
      (fun s z _ => by
        rw [cast_eq]
        exact tateP1RoundMetric_round s z)
      (fun s z _ => by
        rw [cast_eq]
        change 1 / Real.sqrt (tateP1RoundMetric.weight (s, false) z) =
          1 / Real.sqrt (p1RoundMetric.weight s z)
        rw [tateP1RoundMetric_round]))
  exact (spectralInvariants_of_sectionEquiv σ).2.2.2.2.1

/-- **Atlas independence on P¹**: J on the four-chart atlas with the round metric is `p1PaperJ`. -/
theorem tateP1_atlas_J :
    surfacePaperJ tateP1Atlas tateP1Spin tateP1RoundMetric (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 0 =
      p1PaperJ := by
  rw [surfacePaperJ_eq, p1PaperJ, surfacePaperJ_eq]
  unfold surfaceSpinPaperLogDet surfaceStructureConst
  rw [tateP1_spin_invariants, tateP1_scalar_invariants]

/-! ### The `conformal` field of `P1Normalization` is unsatisfiable -/

section Refutation

variable {M ι : Type*} [TopologicalSpace M] {c : ι → OpenPartialHomeomorph M ℂ}

open Classical in
/-- Change a conformal metric off the chart targets (where it is unconstrained) to the constant
`r`. -/
def offTargetMetric (A : AtlasMetric c) (r : ℝ) : AtlasMetric c where
  cover := A.cover
  holomorphic := A.holomorphic
  weight i z := if z ∈ (c i).target then A.weight i z else r
  smooth i := (A.smooth i).congr fun z hz => if_pos hz
  positive i z hz := by
    simp only [if_pos hz]
    exact A.positive i z hz
  transform i j z hz := by
    have h1 : z ∈ (c i).target := hz.1
    have h2 : transition c i j z ∈ (c j).target := (c j).map_source hz.2
    simp only [if_pos h1, if_pos h2]
    exact A.transform i j z hz

theorem offTargetMetric_weight_of_not_mem (A : AtlasMetric c) (r : ℝ) {i : ι} {z : ℂ}
    (hz : z ∉ (c i).target) : (offTargetMetric A r).weight i z = r := by
  classical
  simp only [offTargetMetric, if_neg hz]

end Refutation

theorem p1_base_union_holo (i j : Bool ⊕ BaseMetricIndex ProjLine) :
    transition (Sum.elim p1Chart (baseMetricChart (X := ProjLine))) i j ∈ complexGroupoid := by
  have hall : ∀ k : Bool ⊕ BaseMetricIndex ProjLine,
      Sum.elim p1Chart (baseMetricChart (X := ProjLine)) k ∈
        complexGroupoid.maximalAtlas ProjLine := by
    rintro (k | k)
    · exact p1Chart_mem_maximalAtlas k
    · exact k.property
  exact complexGroupoid.compatible_of_mem_maximalAtlas (hall i) (hall j)

/-- A background metric on P¹ (the round metric read in every chart of the maximal atlas). -/
def p1BaseMetric : AtlasMetric (baseMetricChart (X := ProjLine)) :=
  p1RoundMetric.rechart (baseMetricChart (X := ProjLine)) p1_base_union_holo
    (fun p => let ⟨s, hs⟩ := p1Atlas.cover p; ⟨⟨p1Chart s, p1Chart_mem_maximalAtlas s⟩, hs⟩)

theorem three_not_mem_tateE1_target : (3 : ℂ) ∉ (tateP1Atlas.chart tateE1).target := by
  change (3 : ℂ) ∉ (scaledChart chartN).target
  rw [scaledChart_target chartN_target, Metric.mem_ball, dist_zero_right]
  norm_num

/-- **`P1Normalization` (as stated in `ForwardJorgensonM0`) has no inhabitant.** Its field
`conformal` asks for an *equality of `AtlasMetric` structures* `baseAtlasMetric A₀ = e^Φ M₀`,
hence equality of the weights at every `z ∈ ℂ`, including off the chart targets. There the
weight of `A₀` is unconstrained, while that of `e^Φ M₀` is `e^0 · M₀` (`Φ` is extended by `0`).
Two background metrics differing only off the target of the scaled chart `tateE1`
(`|z| ≥ 2`) give a contradiction. -/
theorem not_P1Normalization : P1Normalization → False := by
  intro hN
  have key : ∀ r : ℝ, hN.M₀.weight tateE1 3 = r := by
    intro r
    obtain ⟨W, hW⟩ := hN.conformal (offTargetMetric p1BaseMetric r)
    have h := congrArg (fun m : AtlasMetric tateP1Atlas.chart => m.weight tateE1 3) hW
    simp only at h
    rw [CitedInputs.baseAtlasMetric_weight, conformalAtlasMetric_weight,
      offTargetMetric_weight_of_not_mem (c := baseMetricChart (X := ProjLine))
        (i := ⟨tateP1Atlas.chart tateE1, tateP1_hcharts tateE1⟩) _ _
        three_not_mem_tateE1_target] at h
    have hW0 : W.chart tateE1 3 = 0 := by
      unfold ComplexFibreSmoothWeight.chart
      split_ifs with h3
      · exact absurd h3 three_not_mem_tateE1_target
      · rfl
    rw [hW0, mul_zero, Real.exp_zero, one_mul] at h
    exact h.symm
  have h01 := (key 0).symm.trans (key 1)
  norm_num at h01

theorem not_nonempty_P1Normalization : ¬ Nonempty P1Normalization :=
  fun ⟨h⟩ => not_P1Normalization h

/-! ### The corrected normalization (conformality on chart targets) and its inhabitant -/

/-- `P1Normalization` with `conformal` asked only on the chart targets (where J sees the metric,
`surfacePaperJ_congr`). -/
structure P1NormalizationOnTargets where
  M₀ : AtlasMetric tateP1Atlas.chart
  round : ∀ (s : Bool) (z : ℂ), M₀.weight (s, false) z = p1RoundMetric.weight s z
  atlas : surfacePaperJ tateP1Atlas tateP1Spin M₀ (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 0 = p1PaperJ
  conformal : ∀ A₀ : AtlasMetric (baseMetricChart (X := ProjLine)),
    ∃ W : ComplexFibreSmoothWeight (surfaceScalarAtlas tateP1Atlas),
      ∀ i z, z ∈ (tateP1Atlas.chart i).target →
        (CitedInputs.baseAtlasMetric tateP1Atlas tateP1_hcharts A₀).weight i z =
          (conformalAtlasMetric tateP1Atlas M₀ W).weight i z

/-- **The inhabitant**: `M₀` the round metric on the four-chart atlas, atlas independence by
restriction to the sub-atlas `p1Atlas`, and `Φ = log(A₀/M₀)`. -/
def p1NormalizationOnTargets : P1NormalizationOnTargets where
  M₀ := tateP1RoundMetric
  round := tateP1RoundMetric_round
  atlas := tateP1_atlas_J
  conformal A₀ := ⟨logRatioWeight tateP1Atlas
      (CitedInputs.baseAtlasMetric tateP1Atlas tateP1_hcharts A₀) tateP1RoundMetric,
    fun i _ hz => (conformal_logRatio_weight tateP1Atlas _ _ i hz).symm⟩

/-- `P1Model.J_eq` from the corrected normalization. -/
theorem P1Model.J_eq_onTargets (hN : P1NormalizationOnTargets)
    (h0 : (spinCocycle tateP1Spin).h0 = 0) {X : GeometricSurface} (hX : P1Model X) :
    X.J = p1Surface.J := by
  obtain ⟨A₀, κ, _, _, _, Ω, α, β, rfl⟩ := hX
  obtain ⟨W, hW⟩ := hN.conformal A₀
  have h0' := (zeroModeCard_eq_h0 (spinLineAtlas tateP1Spin) (spinAnalyticPartition tateP1Spin)
    (spinAnalyticArea tateP1Spin hN.M₀) (spinAnalyticMetric tateP1Spin hN.M₀)).trans h0
  change surfacePaperJ tateP1Atlas tateP1Spin
    (CitedInputs.baseAtlasMetric tateP1Atlas tateP1_hcharts A₀) Ω α β = p1PaperJ
  rw [surfacePaperJ_congr tateP1Atlas tateP1Spin hW,
    surfacePaperJ_metric_independent'' tateP1Atlas tateP1Spin hN.M₀ W inferInstance h0'
    Ω α β, ← hN.atlas]
  exact surfacePaperJ_theta_congr _ _ _
    (by rw [thetaCharNormSq_of_isEmpty, thetaCharNormSq_of_isEmpty])

/-- **J of every P¹ base model is J(P¹)** (given `h⁰(O(−1)) = 0` on the four-chart atlas). -/
theorem P1Model.J_eq_uncond (h0 : (spinCocycle tateP1Spin).h0 = 0) {X : GeometricSurface}
    (hX : P1Model X) : X.J = p1Surface.J :=
  P1Model.J_eq_onTargets p1NormalizationOnTargets h0 hX

theorem P1Model.J_eq_of_admissible_uncond {X : GeometricSurface} (hX : P1Model X)
    (hA : Admissible X) : X.J = p1Surface.J := by
  obtain ⟨A₀, κ, _, _, _, Ω, α, β, rfl⟩ := hX
  exact P1Model.J_eq_uncond hA.2.1 ⟨A₀, κ, inferInstance, inferInstance, inferInstance, Ω, α, β, rfl⟩

/-! ### M0 without the P¹ normalization hypothesis -/

section AssemblyNoP1

variable (S : SupplyOfPairs) (F : FayBaseData S) (T : CitedTheta S F) (Jo : CitedJoLu)

/-- `pairSupply` with the P¹ input discharged. -/
def pairSupplyNoP1 (L : LowGenusModels S F) (hC4 : ∀ n, (S.geom n).pair.C4) :
    GenusLawCurves.PairSupply admGenus admJ (p1Adm T.mP1 T.hmP1 T.p1_h0) tateClass where
  pair := supplyPair S F T Jo hC4
  pair21_B₀ := P1Model.J_eq_of_admissible_uncond L.p1B₀ (supplyPair S F T Jo hC4 0).B₀.2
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

end AssemblyNoP1

/-- `m0_core` without `P1Normalization`. -/
theorem m0_core_noP1 (S : SupplyOfPairs) (F : FayBaseData S) (L : LowGenusModels S F)
    (hD : CitedDeligne) (Jo : CitedJoLu) (T : CitedTheta S F)
    (hC4 : ∀ n, (S.geom n).pair.C4) (X : GeometricSurface) (hX : M0Class X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 := by
  have hP1 : admGenus (p1Adm T.mP1 T.hmP1 T.p1_h0) = 0 := thetaGenus_p1Surface T.mP1 T.hmP1
  have key := GenusLawCurves.theorem_3_13_curves hP1 (c1_adm hD) (c2_adm hD) c1'_tateClass
    (pairSupplyNoP1 S F T Jo L hC4)
  have hJP1 : admJ (p1Adm T.mP1 T.hmP1 T.p1_h0) = a0 := p1Surface_J_eq_a0
  rcases hX with ⟨hA, hX⟩ | rfl
  · refine (key ⟨X, hA⟩ ?_).trans (by rw [hJP1])
    rcases hX with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact (key (p1Adm T.mP1 T.hmP1 T.p1_h0) (Or.inr (Or.inr rfl))).trans (by rw [hJP1]; rfl)

/-- **Milestone M0 with the P¹ normalization discharged.** Same conclusion as
`jorgenson_theorem_3_13_M0`, with the hypothesis `P1Normalization` removed (it is
unsatisfiable as stated, `not_P1Normalization`; its corrected form is proved,
`p1NormalizationOnTargets`). -/
theorem jorgenson_theorem_3_13_M0_noP1 (S : SupplyOfPairs) (F : FayBaseData S)
    (L : LowGenusModels S F) (hD : CitedDeligne) (Jo : CitedJoLu) (T : CitedTheta S F)
    (hC4 : GluingC4 S) (X : GeometricSurface) (hX : M0Class X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  m0_core_noP1 S F L hD Jo T hC4.c4 X hX

/-- **M0′ (gate form) with the P¹ normalization discharged.** -/
theorem jorgenson_theorem_3_13_M0'_noP1 (S : SupplyOfPairs) (F : FayBaseData S)
    (L : LowGenusModels S F) (hD : CitedDeligne) (Jo : CitedJoLu) (T : CitedTheta S F)
    (hG : GluingGate S) (X : GeometricSurface) (hX : M0Class X) :
    X.J = (1 - (thetaGenus X : ℝ)) * a0 :=
  m0_core_noP1 S F L hD Jo T (c4_of_gate S F T hG) X hX

end ArithCoh.Jorgenson.ForwardJorgensonM0
