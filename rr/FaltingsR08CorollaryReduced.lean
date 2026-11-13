import FaltingsZetaHdualClosed
import FaltingsTheorem2Closed

/-! # The Corollary to Theorem 3: reduction of `faltingsRRCorollary_of_R08_actual_closed`

`faltingsRRCorollary_of_R08_actual_closed` (rr/FaltingsZetaHdualClosed.lean) has, besides the
structural data (`C`, `hregular`, `hdim`, `hSmooth`, `P`, `A`, `ν0`, `hν0Hom`, `hν0Pos`, `hGI`,
`omega_rel`, `eOmega`), the hypotheses `hDdeg` (`deg D_K > 0`, a hypothesis of the paper),
`hD` (`(D, D) > 0`, a hypothesis of the paper), `hμ1` (`μ_w(X_w) = 1`) and the input
`In : FaltingsR08ActualCorollaryInput`, whose fields are `deg`, `deg_pos`, `start`, `loss`,
`level` (`data`, `frame`, `volume_ge`, `ae_ne_zero`, `section_divisor`), `rank_pos`, `rank_le`,
`vLower`, `vLower_pos`, `v_ge`.

## Proved here
* **`frrR08_rank_eventually`**: with `deg := ⌈deg D_K⌉₊ + 1` (`frrR08RedDeg`), for `n ≫ 0`,
  `0 < h⁰(X_K, O(nD)) ≤ n · deg` — Riemann–Roch on `X_K` in large degree from the closed
  generic-curve facts `frrZetaFacts_closed` (no genus assumption: `deg` is free in the input, and
  `⌈d⌉₊ + 1` absorbs the `+1` of `h⁰ = nd + 1 − g` at `g = 0`). This discharges `deg`, `deg_pos`,
  `rank_pos`, `rank_le`.
* **`frrR08_hmap_false_of_isReal`**: the frame-Jacobian identity `hmap` of `frrR08_volume_ge_of_map`
  is FALSE for every `data`, `frame` as soon as `K` has a real place and `h⁰(X_K, O(nD)) > 0`
  (`H⁰ ⊗ ℝ` has real dimension `rk [K:ℚ] < 2 rk #S_∞`, so the image of `frame` is a proper subspace,
  null for the product Haar measure `Π_w vol_w`, but of full measure for the pushforward). So the
  `loss = 0` route is only available for totally complex `K`.
* **`FaltingsR08ReducedInput`** and **`faltingsRRCorollary_of_R08_reduced`**: the Corollary with
  `deg`, `rank_pos`, `rank_le` (and `hF`/`hdual`) discharged. Remaining fields: `start`, `loss`,
  `level`, `vLower`, `vLower_pos`, `v_ge`.
* **`FaltingsR08ActualLevel.ofMap`**, **`faltingsRRCorollary_of_R08_reduced_map`**: the totally
  complex form, `loss = 0`, `volume_ge` from `hmap`.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Faltings.Calculus
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Theorem2
open ArithCoh.Faltings.Zeta ArithCoh.Faltings.RRCorollary ArithCoh.Faltings.Noether
open ArithCoh.Theta.LambdaLine
open MeasureTheory Set Metric
open scoped Classical BigOperators TensorProduct

namespace ArithCoh.Faltings.R08

/-! ### Rank facts (Riemann–Roch on `X_K`) -/

section Rank
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- The degree bound used for `rank_le`: `⌈deg D_K⌉₊ + 1`. -/
def frrR08RedDeg (D : RR.Divisor C) : ℕ :=
  ⌈faltingsZetaDegree C hregular hdim D.1⌉₊ + 1

theorem frrR08RedDeg_pos (D : RR.Divisor C) : 0 < frrR08RedDeg C hregular hdim D :=
  Nat.succ_pos _

/-- **Rank facts for `n ≫ 0`** (from the generic-curve facts): `0 < h⁰(X_K, O(nD)) ≤ n · deg`. -/
theorem frrR08_rank_eventually_of_facts (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (D : RR.Divisor C) (hDdeg : 0 < faltingsZetaDegree C hregular hdim D.1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      0 < originalHRRank C (RR.divisorSheaf C hregular hdim (n • D)) 0 ∧
      originalHRRank C (RR.divisorSheaf C hregular hdim (n • D)) 0 ≤
        n * frrR08RedDeg C hregular hdim D := by
  set d := faltingsZetaDegree C hregular hdim D.1 with hd
  set g : ℝ := (faltingsZetaGenus C : ℝ) with hg
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * g / d)
  refine ⟨max m 1, fun n hn => ?_⟩
  have hnm : (m : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hlarge : 2 * g < n * d := by
    rw [div_lt_iff₀ hDdeg] at hm
    nlinarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hdeg : faltingsZetaDegree C hregular hdim (n • D.1) = n * d := frrR08_degree_nsmul C hregular hdim _ n
  have hRR := faltingsZeta_h0_eq_of_large C hregular hdim hF (n • D.1) (by rw [hdeg]; linarith)
  rw [hdeg] at hRR
  change (originalHRRank C (RR.divisorSheaf C hregular hdim (n • D)) 0 : ℝ) = _ at hRR
  constructor
  · have : (0 : ℝ) < originalHRRank C (RR.divisorSheaf C hregular hdim (n • D)) 0 := by
      rw [hRR]; linarith
    exact_mod_cast this
  · have hceil : d ≤ (⌈d⌉₊ : ℝ) := Nat.le_ceil d
    have : (originalHRRank C (RR.divisorSheaf C hregular hdim (n • D)) 0 : ℝ) ≤
        (n : ℝ) * ((⌈d⌉₊ : ℝ) + 1) := by
      rw [hRR]; nlinarith
    unfold frrR08RedDeg
    rw [← hd]
    exact_mod_cast this

end Rank

/-! ### The Corollary with the rank facts discharged -/

section Reduced
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance faltingsR08RedTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance faltingsR08RedMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C₀ w.embedding) :=
  borel (ComplexRationalPoint C₀ w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding
      (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))

/-- A linear map from a space of smaller dimension cannot push a Haar measure to a Haar measure. -/
theorem frrR08_map_ne_addHaar_of_finrank_lt {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] [MeasurableSpace T]
    [BorelSpace T] (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure T) [ν.IsAddHaarMeasure]
    (f : E →ₗ[ℝ] T) (h : finrank ℝ E < finrank ℝ T) : Measure.map f μ ≠ ν := by
  intro hmap
  have hVne : LinearMap.range f ≠ ⊤ := by
    intro htop
    have h1 := LinearMap.finrank_range_le f
    rw [htop, finrank_top] at h1
    omega
  have h0 : ν (LinearMap.range f : Set T) = 0 := Measure.addHaar_submodule ν _ hVne
  rw [← hmap, Measure.map_apply (LinearMap.continuous_of_finiteDimensional f).measurable
    (Submodule.closed_of_finiteDimensional _).measurableSet] at h0
  have hpre : f ⁻¹' (LinearMap.range f : Set T) = univ := by
    ext x; simp
  rw [hpre] at h0
  exact (IsOpen.measure_pos μ isOpen_univ univ_nonempty).ne' h0

/-- **`hmap` is false at a real place.** If `K` has a real place and `h⁰(X_K, O(nD)) > 0`, then
for every Theorem-1 data and every real-linear `frame`, the pushforward of the actual Haar measure
of `H⁰ ⊗ ℝ` is not `Π_w vol_w`: the image of `frame` has dimension `≤ rk [K:ℚ] < 2 rk #S_∞`. -/
theorem frrR08_hmap_false_of_isReal (D : RR.Divisor C₀) (n : ℕ)
    (w₀ : InfinitePlace K) (hw₀ : w₀.IsReal)
    (hrk : 0 < originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)
    (data : ∀ w : InfinitePlace K,
      FaltingsT2VolumeData (faltingsRRCorMeasure C hSmooth P A w)
        (faltingsRRCorGreen C hSmooth P A hGI w)
        (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))
    (frame : originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 →ₗ[ℝ]
      (InfinitePlace K →
        EuclideanSpace ℂ (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)))) :
    Measure.map frame
        (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n) ≠
      Measure.pi fun w => (data w).vol := by
  haveI : ∀ w, (data w).vol.IsAddHaarMeasure := fun w =>
    (data w).vol_isAddHaar (faltingsRRCorGreen_pos C hSmooth P A hGI w)
  haveI : ∀ w, SigmaFinite (data w).vol := fun w => inferInstance
  refine frrR08_map_ne_addHaar_of_finrank_lt _ _ frame ?_
  rw [frrR08_finrank_mixedSpacePi, faltingsRRCor_finrank]
  have hr1 : 0 < InfinitePlace.nrRealPlaces K := Fintype.card_pos_iff.mpr ⟨⟨w₀, hw₀⟩⟩
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, ← InfinitePlace.card_add_two_mul_card_eq_rank]
  nlinarith

/-- The input of the Corollary with `deg`, `rank_pos`, `rank_le` removed (they are proved,
`frrR08_rank_eventually_of_facts`). -/
structure FaltingsR08ReducedInput (D : RR.Divisor C₀) where
  start : ℕ
  loss : ℝ
  level : ∀ n : ℕ, start ≤ n →
    FaltingsR08ActualLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI loss D n
  vLower : ℝ
  vLower_pos : 0 < vLower
  v_ge : ∀ n (hn : start ≤ n) (w : InfinitePlace K) Q,
    (faltingsT2EvalMatrix ((level n hn).data w).φ Q).det ≠ 0 → vLower ≤ ((level n hn).data w).v Q

/-- The full input `FaltingsR08ActualCorollaryInput` from the reduced one and the generic-curve
facts. -/
def FaltingsR08ReducedInput.toInput {D : RR.Divisor C₀}
    (hF : FaltingsZetaGenericCurveFacts C₀ hregular hdim)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (R : FaltingsR08ReducedInput C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D) :
    FaltingsR08ActualCorollaryInput C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D where
  deg := frrR08RedDeg C₀ hregular hdim D
  deg_pos := frrR08RedDeg_pos C₀ hregular hdim D
  start := max R.start (frrR08_rank_eventually_of_facts C₀ hregular hdim hF D hDdeg).choose
  loss := R.loss
  level := fun n hn => R.level n (le_trans (le_max_left _ _) hn)
  rank_pos := fun n hn =>
    ((frrR08_rank_eventually_of_facts C₀ hregular hdim hF D hDdeg).choose_spec n
      (le_trans (le_max_right _ _) hn)).1
  rank_le := fun n hn =>
    ((frrR08_rank_eventually_of_facts C₀ hregular hdim hF D hDdeg).choose_spec n
      (le_trans (le_max_right _ _) hn)).2
  vLower := R.vLower
  vLower_pos := R.vLower_pos
  v_ge := fun n hn => R.v_ge n (le_trans (le_max_left _ _) hn)

variable (omega_rel : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)

local notation "hCon" => fun (w : InfinitePlace K) =>
  complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI
local notation "I'" => actualRRIntersection C₀ hregular hdim hSmooth P A hCon

include omega_rel eOmega in
/-- **The Corollary to Theorem 3, reduced**: `faltingsRRCorollary_of_R08_actual_closed` with
`deg`, `rank_pos`, `rank_le` discharged (Riemann–Roch on `X_K`, `frrZetaFacts_closed`). -/
theorem faltingsRRCorollary_of_R08_reduced (D : RR.Divisor C₀)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w univ = 1)
    (hD : 0 < (I').pair D D)
    (R : FaltingsR08ReducedInput C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D) :
    FaltingsRRCorollaryConclusion C hregular hSmooth P A D :=
  faltingsRRCorollary_of_R08_actual_closed C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI
    omega_rel eOmega D hDdeg hμ1 hD
    (R.toInput C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI
      (frrZetaFacts_closed C₀ hregular hdim (Classical.arbitrary (InfinitePlace K)).embedding
        hSmooth hGI) hDdeg)

/-- The level with `loss = 0` from the frame-Jacobian identity `hmap` (totally complex `K`;
`frrR08_hmap_false_of_isReal` shows `hmap` cannot hold at a real place when `rk > 0`). -/
def FaltingsR08ActualLevel.ofMap (D : RR.Divisor C₀) (n : ℕ)
    (data : ∀ w : InfinitePlace K,
      FaltingsT2VolumeData (faltingsRRCorMeasure C hSmooth P A w)
        (faltingsRRCorGreen C hSmooth P A hGI w)
        (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))
    (frame : originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 →ₗ[ℝ]
      (InfinitePlace K →
        EuclideanSpace ℂ (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))))
    (hmap : Measure.map frame
        (frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n) =
      Measure.pi fun w => (data w).vol)
    (ae_ne_zero : ∀ (w : InfinitePlace K)
      (c : EuclideanSpace ℂ (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))),
      c ≠ 0 → ∀ᵐ x ∂(faltingsRRCorMeasure C hSmooth P A w), (∑ j, c j * (data w).φ j x) ≠ 0)
    (section_divisor : ∀ x ∈ frrR08ActualH0Lattice C hregular hdim D n, x ≠ 0 →
      (∀ w : InfinitePlace K, (∫ y, Real.log ‖∑ j, frame x w j * (data w).φ j y‖
        ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 0) →
      ∃ f : C.X.functionFieldˣ, FaltingsArakelovPositive (n • D +
        RR.arakelovPrincipal C₀ hregular hSmooth P A f)) :
    FaltingsR08ActualLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI 0 D n where
  data := data
  frame := frame
  volume_ge := frrR08_volume_ge_of_map C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n data
    frame hmap
  ae_ne_zero := ae_ne_zero
  section_divisor := section_divisor


include hGI in
/-- `X_w` is connected as soon as `μ_w(X_w) = 1` (nonempty) — the instance needed by
`FaltingsR08XSigmaLevel` follows from the hypothesis `hμ1` of the Corollary. -/
theorem frrR08_connectedSpace_of_measure_univ (w : InfinitePlace K)
    (hμ1 : faltingsRRCorMeasure C hSmooth P A w univ = 1) :
    ConnectedSpace (ComplexRationalPoint C₀ w.embedding) := by
  haveI : PreconnectedSpace (ComplexRationalPoint C₀ w.embedding) :=
    complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI
  haveI : Nonempty (ComplexRationalPoint C₀ w.embedding) := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at hμ1
    exact zero_ne_one hμ1
  exact @ConnectedSpace.mk _ _ inferInstance inferInstance

/-! ### The Theorem-1 data from a Theorem-1 system: `v_ge` from a lower bound of the system -/

local notation "dGw" w => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth (P w) (A w)
  (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)

variable [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)]
  (ν : ∀ w : InfinitePlace K, ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve w.embedding → ℝ)
  (hν : ∀ w : InfinitePlace K, (xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve w.embedding
    hSmooth (P w) (A w) (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve w.embedding
      hSmooth hGI)).IsSystem (ν w))

/-- The level-`n` input with the Theorem-1 data `data w := xSigmaT2Data (ν w)` of an analytic
divisor `E w` on `X_w` (the analytic divisor of `O(nD) ⊗_w ℂ`) and an `L²(μ_w)`-orthonormal basis
`b w` of `L(E w) = Γ(X_w, O(nD))`; (★) is proved (`xSigma_star_real`). -/
structure FaltingsR08XSigmaLevel (loss : ℝ) (D : RR.Divisor C₀) (n : ℕ) where
  E : ∀ w : InfinitePlace K, ComplexFibreAnalyticDivisor C₀ w.embedding
  hΩ : ∀ w : InfinitePlace K, finrank ℂ ((dGw w).Ω (E w)) = 0
  b : ∀ w : InfinitePlace K, Basis (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)) ℂ ((dGw w).L (E w))
  hmem : ∀ (w : InfinitePlace K) (j : Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)), MemLp (xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
    (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val) 2
    (faltingsRRCorMeasure C hSmooth P A w)
  hON : ∀ w : InfinitePlace K, FaltingsT2Orthonormal (faltingsRRCorMeasure C hSmooth P A w) fun j =>
    xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
      (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val
  frame : originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 →ₗ[ℝ]
    (InfinitePlace K → EuclideanSpace ℂ (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)))
  volume_ge : ∏ w, ENNReal.ofReal (faltingsT2Volume (faltingsRRCorMeasure C hSmooth P A w)
      (faltingsRRCorGreen C hSmooth P A hGI w)
      (xSigmaT2Data C₀ w.embedding hSmooth (P w) (A w)
        (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (ν w) (hν w) (E w) (hΩ w)
        (b w) (hmem w) (hON w))) ≤
    ENNReal.ofReal (Real.exp (loss * (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 : ℝ))) *
      frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n
        (frame ⁻¹' closedBall 0 1)
  ae_ne_zero : ∀ (w : InfinitePlace K) (c : EuclideanSpace ℂ (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))), c ≠ 0 →
    ∀ᵐ x ∂(faltingsRRCorMeasure C hSmooth P A w),
      (∑ j, c j * xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
        (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val x) ≠ 0
  section_divisor : ∀ x ∈ frrR08ActualH0Lattice C hregular hdim D n, x ≠ 0 →
    (∀ w : InfinitePlace K, (∫ y, Real.log ‖∑ j, frame x w j *
      xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
        (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val y‖
      ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 0) →
    ∃ f : C.X.functionFieldˣ, FaltingsArakelovPositive (n • D +
      RR.arakelovPrincipal C₀ hregular hSmooth P A f)

/-- The Theorem-1 data of a `FaltingsR08XSigmaLevel`. -/
def FaltingsR08XSigmaLevel.data {loss : ℝ} {D : RR.Divisor C₀} {n : ℕ}
    (L : FaltingsR08XSigmaLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν loss D n)
    (w : InfinitePlace K) :
    FaltingsT2VolumeData (faltingsRRCorMeasure C hSmooth P A w)
      (faltingsRRCorGreen C hSmooth P A hGI w) (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) :=
  xSigmaT2Data C₀ w.embedding hSmooth (P w) (A w)
    (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (ν w) (hν w) (L.E w) (L.hΩ w)
    (L.b w) (L.hmem w) (L.hON w)

/-- The level of the Corollary chain from a `FaltingsR08XSigmaLevel`. -/
def FaltingsR08XSigmaLevel.toLevel {loss : ℝ} {D : RR.Divisor C₀} {n : ℕ}
    (L : FaltingsR08XSigmaLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν loss D n) :
    FaltingsR08ActualLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI loss D n where
  data := L.data
  frame := L.frame
  volume_ge := L.volume_ge
  ae_ne_zero := L.ae_ne_zero
  section_divisor := L.section_divisor

/-- **`v_ge` from a lower bound of the Theorem-1 systems**: if `ν w ≥ c > 0` on every analytic
divisor without sections and forms (at every place), then `c² ≤ v(Q)` for the data of every
`FaltingsR08XSigmaLevel` at every general `Q` (`xSigma_star_v_lower`). -/
theorem FaltingsR08XSigmaLevel.v_ge {loss : ℝ} {D : RR.Divisor C₀} {n : ℕ}
    (L : FaltingsR08XSigmaLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν loss D n)
    {c : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ (w : InfinitePlace K) (E : ComplexFibreAnalyticDivisor C₀ w.embedding), finrank ℂ ((dGw w).L E) = 0 → finrank ℂ ((dGw w).Ω E) = 0 → c ≤ ν w E)
    (w : InfinitePlace K) (Q : Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0) → ComplexRationalPoint C₀ w.embedding)
    (hQ : (faltingsT2EvalMatrix (L.toLevel.data w).φ Q).det ≠ 0) :
    c ^ 2 ≤ (L.toLevel.data w).v Q :=
  xSigma_star_v_lower C₀ w.embedding hSmooth (P w) (A w)
    (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (ν w) (hν w) (L.E w) (L.hΩ w)
    (L.b w) (L.hmem w) (L.hON w) hc (hlow w) Q hQ

include omega_rel eOmega in
/-- **The Corollary to Theorem 3, reduced to the Theorem-1 system** (`faltingsRRCorollary_of_R08_reduced`
with the data `xSigmaT2Data (ν w)`): `deg`, `rank_pos`, `rank_le`, (★) and `vLower`/`v_ge` are
discharged; `vLower` from the lower bound `hlow` of the Theorem-1 systems `ν w`. Remaining level
inputs (fields of `FaltingsR08XSigmaLevel`): the analytic divisor and orthonormal basis, `frame`,
`volume_ge` (= `hmap` for totally complex `K`), `ae_ne_zero`, `section_divisor`. -/
theorem faltingsRRCorollary_of_R08_xSigma (D : RR.Divisor C₀)
    (hDdeg : 0 < faltingsZetaDegree C₀ hregular hdim D.1)
    (hμ1 : ∀ w, faltingsRRCorMeasure C hSmooth P A w univ = 1)
    (hD : 0 < (I').pair D D)
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ (w : InfinitePlace K) (E : ComplexFibreAnalyticDivisor C₀ w.embedding), finrank ℂ ((dGw w).L E) = 0 → finrank ℂ ((dGw w).Ω E) = 0 → c ≤ ν w E)
    (start : ℕ) (loss : ℝ)
    (level : ∀ n : ℕ, start ≤ n →
      FaltingsR08XSigmaLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν loss D n) :
    FaltingsRRCorollaryConclusion C hregular hSmooth P A D :=
  faltingsRRCorollary_of_R08_reduced C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI omega_rel
    eOmega D hDdeg hμ1 hD
    { start := start
      loss := loss
      level := fun n hn => (level n hn).toLevel
      vLower := c ^ 2
      vLower_pos := pow_pos hc 2
      v_ge := fun n hn w Q hQ => (level n hn).v_ge C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI
        ν hν hc.le hlow w Q hQ }

end Reduced
end ArithCoh.Faltings.R08

#print axioms ArithCoh.Faltings.R08.frrR08_rank_eventually_of_facts
#print axioms ArithCoh.Faltings.R08.frrR08_hmap_false_of_isReal
#print axioms ArithCoh.Faltings.R08.faltingsRRCorollary_of_R08_reduced
#print axioms ArithCoh.Faltings.R08.FaltingsR08XSigmaLevel.v_ge
#print axioms ArithCoh.Faltings.R08.faltingsRRCorollary_of_R08_xSigma
#print axioms ArithCoh.Faltings.R08.frrR08_connectedSpace_of_measure_univ
