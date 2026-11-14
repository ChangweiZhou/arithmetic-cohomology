module

public import RequestProject.Jorgenson.ForwardDeligneIC2Frames
public import RequestProject.Archimedean.ComplexFibreSupportedDensityPartition

/-!
# Deligne §10 on a compact curve: gluing chart densities into an honest fibre integral

On the complex fibre `X_σ` of a smooth projective relative curve, with its finitely many
line-frame charts `φ_i` and the constructed smooth partition of unity
(`ComplexFibreFiniteFramePartition`), a `(1,1)`-form is a family of chart coefficients
`η_i` (`η = η_i dz ∧ dz̄` on the image of `φ_i`) that transform by `|d(φ_j ∘ φ_i⁻¹)|²` on
overlaps. Its integral is the glued integral `∫_X η = (−2i) Σ_i ∫ (ρ_i ∘ φ_i⁻¹) η_i dx dy`
(`[dz ∧ dz̄] = −2i`, `dz_wedge_dbarz_orientation`).

## Definitions and results
* `CurveForm11 P` — the additive group of compatible, integrable chart coefficient families;
  `curveIntegral P : CurveForm11 P →+ ℂ` — the glued integral.
* `curveIntegral_eq_chart` — **honesty of the gluing**: a form supported in one chart
  integrates to `(−2i) ∫ η_j` in that chart, whatever the partition
  (`complexFibreSupportedDensity_partition_integral`: actual Jacobians, `Σ ρ_i = 1`).
* `curveFamilyForms P` — a `FamilyForms` over a point base whose `int11` is this honest
  integral on `X_σ` (the base and degree-`(2,2)` parts are trivial: one fibre).
* `CurveForm11.eq_of_charts` — two forms whose coefficients agree on every chart image are
  equal; hence the chart identities integrate:
  - `RankTwoQuotient.ofCurveCharts` / `adjacent_reduction_rankTwo_curve` — Bott–Chern
    transitivity, with `int11` the integral over `X_σ`, from the chart flags
    (`FlagGram.chartDelta2_flag` on each chart);
  - `RankTwoSpecialMetricEq.ofCurveCharts` / `rankTwo_u_eq_zero_curve` — 10.6 on `X_σ`, from
    the chart condition `SpecialAt` on each chart (`chartDelta2_special_frames`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped Topology ComplexOrder

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.DeligneIC2

open ArithCoh.Jorgenson.DeligneBottChern

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance curveFormsPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The chart `φ_i` of `X_σ`. -/
abbrev curveChart (i : ComplexFibreLineFrameChartIndex C σ L) :=
  complexFibreLineFrameChart C σ hSmooth L i

/-- Compatible, integrable families of `dz ∧ dz̄`-coefficients of `(1,1)`-forms on `X_σ`. -/
def CurveForm11 (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    AddSubgroup (ComplexFibreLineFrameChartIndex C σ L → ℂ → ℂ) where
  carrier := {η |
    (∀ i z, z ∉ (curveChart C σ hSmooth L i).target → η i z = 0) ∧
    (∀ i j z, z ∈ ((curveChart C σ hSmooth L i).symm.trans (curveChart C σ hSmooth L j)).source →
      η i z = (Complex.normSq (deriv ((curveChart C σ hSmooth L i).symm.trans
        (curveChart C σ hSmooth L j)) z) : ℂ) *
        η j (((curveChart C σ hSmooth L i).symm.trans (curveChart C σ hSmooth L j)) z)) ∧
    ∀ i : P.frames, Integrable (fun z : ℂ =>
      (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * η i.val z)}
  add_mem' := by
    rintro η θ ⟨h0, h1, h2⟩ ⟨k0, k1, k2⟩
    refine ⟨fun i z hz => ?_, fun i j z hz => ?_, fun i => ?_⟩
    · simp [h0 i z hz, k0 i z hz]
    · simp only [Pi.add_apply]; rw [h1 i j z hz, k1 i j z hz]; ring
    · simpa [mul_add] using (h2 i).add (k2 i)
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ _ => by simp, fun _ => by simp [integrable_zero]⟩
  neg_mem' := by
    rintro η ⟨h0, h1, h2⟩
    refine ⟨fun i z hz => ?_, fun i j z hz => ?_, fun i => ?_⟩
    · simp [h0 i z hz]
    · simp only [Pi.neg_apply]; rw [h1 i j z hz]; ring
    · exact (h2 i).neg.congr (Eventually.of_forall fun z => by simp)

variable {C σ hSmooth L}

/-- **The glued integral** `∫_{X_σ} η = (−2i) Σ_i ∫ (ρ_i ∘ φ_i⁻¹) η_i dx dy`. -/
def curveIntegral (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    CurveForm11 C σ hSmooth L P →+ ℂ where
  toFun η := (-2 * Complex.I) * ∑ i : P.frames, ∫ z : ℂ,
    (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * (η : _ → ℂ → ℂ) i.val z
  map_zero' := by simp
  map_add' η θ := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_add (η.2.2.2 i) (θ.2.2.2 i)]
    simp [mul_add]

/-- **Honesty of the gluing.** A form supported in the chart `φ_j` integrates to
`(−2i) ∫ η_j dx dy` there, independently of the partition of unity. -/
theorem curveIntegral_eq_chart (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (η : CurveForm11 C σ hSmooth L P) (j : ComplexFibreLineFrameChartIndex C σ L)
    (hsupp : ∀ i z, z ∈ (curveChart C σ hSmooth L i).target →
      (curveChart C σ hSmooth L i).symm z ∉ (curveChart C σ hSmooth L j).source →
        (η : _ → ℂ → ℂ) i z = 0) :
    curveIntegral P η = (-2 * Complex.I) * ∫ z : ℂ, (η : _ → ℂ → ℂ) j z := by
  change (-2 * Complex.I) * _ = _
  rw [complexFibreSupportedDensity_partition_integral C σ hSmooth L P j _ η.2.1 hsupp
    (fun i z hz => η.2.2.1 i j z hz) η.2.2.2]

/-- A form-calculus over a point base whose `int11` is the honest glued integral on `X_σ`. -/
def curveFamilyForms (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    FamilyForms ℂ Unit (CurveForm11 C σ hSmooth L P) Unit where
  ddcS := 0
  ddc := 0
  wedge := 0
  int11 := curveIntegral P
  int22 := 0
  stokes := fun _ => rfl

/-- Two forms whose chart coefficients agree on every chart image are equal. -/
theorem CurveForm11.eq_of_charts {P : ComplexFibreFiniteFramePartition C σ hSmooth L}
    {η θ : CurveForm11 C σ hSmooth L P}
    (h : ∀ i z, z ∈ (curveChart C σ hSmooth L i).target →
      (η : _ → ℂ → ℂ) i z = (θ : _ → ℂ → ℂ) i z) : η = θ := by
  apply Subtype.ext
  funext i z
  by_cases hz : z ∈ (curveChart C σ hSmooth L i).target
  · exact h i z hz
  · rw [η.2.1 i z hz, θ.2.1 i z hz]

section Charts

variable {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃] {P : ComplexFibreFiniteFramePartition C σ hSmooth L}

local notation "coef" η => ((η : CurveForm11 C σ hSmooth L P) : _ → ℂ → ℂ)

/-- **Bott–Chern transitivity on `X_σ`.** If on every chart `φ_i` the step forms are the chart
forms of flags `GF i` (for `F`) and `GG i` (for `G`) and the common term is `ext`, the
transitivity holds for the honest integral over `X_σ`. -/
def RankTwoQuotient.ofCurveCharts {r : ℕ} {F G : FiltrationData (curveFamilyForms P) r} {k : ℕ}
    (QF QG : FiltrationData (curveFamilyForms P) 2) (ext : CurveForm11 C σ hSmooth L P)
    (GF GG : ComplexFibreLineFrameChartIndex C σ L → FlagGram ι₁ ι₂ ι₃)
    (hGF : ∀ i w, ((GF i).gram w).PosDef) (hGG : ∀ i w, ((GG i).gram w).PosDef)
    (sF : ∀ i, (GF i).Smooth) (sG : ∀ i, (GG i).Smooth)
    (pairF : QF.pairLog 0 1 = F.pairLog k (k + 1)) (pairG : QG.pairLog 0 1 = G.pairLog k (k + 1))
    (dQF0 : QF.delta2 0 = 0) (dQG0 : QG.delta2 0 = 0)
    (hF : ∀ i z, z ∈ (curveChart C σ hSmooth L i).target →
      (coef F.delta2 k) i z = chartDelta2 (GF i).a (GF i).b (GF i).d z ∧
      (coef F.delta2 (k + 1)) i z = chartDelta2 (GF i).A₁₂ (GF i).B₃ (GF i).f z ∧
      (coef QF.delta2 1) i z = chartDelta2 (GF i).s₂₂ (GF i).s₂₃ (GF i).s₃₃ z ∧
      (coef ext) i z = chartDelta2 (GF i).a (GF i).Brow (GF i).D₂₃ z)
    (hG : ∀ i z, z ∈ (curveChart C σ hSmooth L i).target →
      (coef G.delta2 k) i z = chartDelta2 (GG i).a (GG i).b (GG i).d z ∧
      (coef G.delta2 (k + 1)) i z = chartDelta2 (GG i).A₁₂ (GG i).B₃ (GG i).f z ∧
      (coef QG.delta2 1) i z = chartDelta2 (GG i).s₂₂ (GG i).s₂₃ (GG i).s₃₃ z ∧
      (coef ext) i z = chartDelta2 (GG i).a (GG i).Brow (GG i).D₂₃ z) :
    RankTwoQuotient F G k :=
  RankTwoQuotient.ofForms QF QG ext pairF pairG
    (CurveForm11.eq_of_charts fun i z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hF i z hz
      have hf := congrFun ((GF i).chartDelta2_flag (hGF i) (sF i)) z
      simp only [Pi.add_apply] at hf
      simp only [AddSubgroup.coe_add, Pi.add_apply, dQF0, zero_add, h1, h2, h3, h4]
      rw [add_comm, hf])
    (CurveForm11.eq_of_charts fun i z hz => by
      obtain ⟨h1, h2, h3, h4⟩ := hG i z hz
      have hf := congrFun ((GG i).chartDelta2_flag (hGG i) (sG i)) z
      simp only [Pi.add_apply] at hf
      simp only [AddSubgroup.coe_add, Pi.add_apply, dQG0, zero_add, h1, h2, h3, h4]
      rw [add_comm, hf])

/-- **10.5 on `X_σ`**: the reduction to rank two with the honest integral and no transitivity
hypothesis. -/
theorem adjacent_reduction_rankTwo_curve {r : ℕ} {F G : FiltrationData (curveFamilyForms P) r}
    {k : ℕ} (h : Adjacent F G k)
    (QF QG : FiltrationData (curveFamilyForms P) 2) (ext : CurveForm11 C σ hSmooth L P)
    (GF GG : ComplexFibreLineFrameChartIndex C σ L → FlagGram ι₁ ι₂ ι₃)
    (hGF : ∀ i w, ((GF i).gram w).PosDef) (hGG : ∀ i w, ((GG i).gram w).PosDef)
    (sF : ∀ i, (GF i).Smooth) (sG : ∀ i, (GG i).Smooth)
    (pairF : QF.pairLog 0 1 = F.pairLog k (k + 1)) (pairG : QG.pairLog 0 1 = G.pairLog k (k + 1))
    (dQF0 : QF.delta2 0 = 0) (dQG0 : QG.delta2 0 = 0)
    (hF : ∀ i z, z ∈ (curveChart C σ hSmooth L i).target →
      (coef F.delta2 k) i z = chartDelta2 (GF i).a (GF i).b (GF i).d z ∧
      (coef F.delta2 (k + 1)) i z = chartDelta2 (GF i).A₁₂ (GF i).B₃ (GF i).f z ∧
      (coef QF.delta2 1) i z = chartDelta2 (GF i).s₂₂ (GF i).s₂₃ (GF i).s₃₃ z ∧
      (coef ext) i z = chartDelta2 (GF i).a (GF i).Brow (GF i).D₂₃ z)
    (hG : ∀ i z, z ∈ (curveChart C σ hSmooth L i).target →
      (coef G.delta2 k) i z = chartDelta2 (GG i).a (GG i).b (GG i).d z ∧
      (coef G.delta2 (k + 1)) i z = chartDelta2 (GG i).A₁₂ (GG i).B₃ (GG i).f z ∧
      (coef QG.delta2 1) i z = chartDelta2 (GG i).s₂₂ (GG i).s₂₃ (GG i).s₃₃ z ∧
      (coef ext) i z = chartDelta2 (GG i).a (GG i).Brow (GG i).D₂₃ z) :
    F.ic2LogNorm r - G.ic2LogNorm r = QF.ic2LogNorm 2 - QG.ic2LogNorm 2 :=
  adjacent_reduction_rankTwo h (RankTwoQuotient.ofCurveCharts QF QG ext GF GG hGF hGG sF sG
    pairF pairG dQF0 dQG0 hF hG)

end Charts

section Special

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P : ComplexFibreFiniteFramePartition C σ hSmooth L}

local notation "coef" η => ((η : CurveForm11 C σ hSmooth L P) : _ → ℂ → ℂ)

/-- **10.6 on `X_σ`, the Bott–Chern part**, from honest frames `F_L i`, `F_M i` of `E` on each
chart satisfying the cover condition `SpecialAt` there. -/
def RankTwoSpecialMetricEq.ofCurveCharts (QF QG : FiltrationData (curveFamilyForms P) 2)
    (H FL FM : ComplexFibreLineFrameChartIndex C σ L → ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hH : ∀ i w, (H i w).PosDef) (hFM : ∀ i w, IsUnit (FM i w).det)
    (dH : ∀ i z, MDiffAt ℝ (H i) z) (dFM : ∀ i z, MDiffAt ℝ (FM i) z)
    (hcover : ∀ i z, SpecialAt (H i) (FL i) (FM i) z)
    (dF0 : QF.delta2 0 = 0) (dG0 : QG.delta2 0 = 0)
    (dF1 : ∀ i z, z ∈ (curveChart C σ hSmooth L i).target → (coef QF.delta2 1) i z =
      chartDelta2 (blk₁₁ (H i) (FL i)) (blk₁₂ (H i) (FL i)) (blk₂₂ (H i) (FL i)) z)
    (dG1 : ∀ i z, z ∈ (curveChart C σ hSmooth L i).target → (coef QG.delta2 1) i z =
      chartDelta2 (blk₁₁ (H i) (FM i)) (blk₁₂ (H i) (FM i)) (blk₂₂ (H i) (FM i)) z)
    {X : Type*} (ofReal : ℝ →+ ℂ) (intF intG : ℂ) (ptsF ptsG : Finset X) (nF nG : X → ℤ)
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
  bottChern_eq := by
    have hEq : QF.delta2 1 = QG.delta2 1 := CurveForm11.eq_of_charts fun i z hz => by
      rw [dF1 i z hz, dG1 i z hz,
        chartDelta2_special_frames (hH i) (hFM i) (dH i) (dFM i) (hcover i)]
    rw [dF0, dG0, hEq]
  swap_symmetric := hswap

/-- **10.6 on `X_σ`**: `u(F,G) = 0` for the special metric, with the honest integral; only the
algebraic symmetry `hswap` remains. -/
theorem rankTwo_u_eq_zero_curve (QF QG : FiltrationData (curveFamilyForms P) 2)
    (H FL FM : ComplexFibreLineFrameChartIndex C σ L → ℂ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    (hH : ∀ i w, (H i w).PosDef) (hFM : ∀ i w, IsUnit (FM i w).det)
    (dH : ∀ i z, MDiffAt ℝ (H i) z) (dFM : ∀ i z, MDiffAt ℝ (FM i) z)
    (hcover : ∀ i z, SpecialAt (H i) (FL i) (FM i) z)
    (dF0 : QF.delta2 0 = 0) (dG0 : QG.delta2 0 = 0)
    (dF1 : ∀ i z, z ∈ (curveChart C σ hSmooth L i).target → (coef QF.delta2 1) i z =
      chartDelta2 (blk₁₁ (H i) (FL i)) (blk₁₂ (H i) (FL i)) (blk₂₂ (H i) (FL i)) z)
    (dG1 : ∀ i z, z ∈ (curveChart C σ hSmooth L i).target → (coef QG.delta2 1) i z =
      chartDelta2 (blk₁₁ (H i) (FM i)) (blk₁₂ (H i) (FM i)) (blk₂₂ (H i) (FM i)) z)
    {X : Type*} (ofReal : ℝ →+ ℂ) (intF intG : ℂ) (ptsF ptsG : Finset X) (nF nG : X → ℤ)
    (νF νG : X → ℝ)
    (hpairF : QF.pairLog 0 1 = intF + ofReal (∑ x ∈ ptsF, (nF x : ℝ) * Real.log (νF x)))
    (hpairG : QG.pairLog 0 1 = intG + ofReal (∑ x ∈ ptsG, (nG x : ℝ) * Real.log (νG x)))
    (hνF : ∀ x ∈ ptsF, νF x = 1) (hνG : ∀ x ∈ ptsG, νG x = 1)
    (hswap : intF = intG) : QF.ic2LogNorm 2 - QG.ic2LogNorm 2 = 0 :=
  rankTwo_u_eq_zero_of_eq (RankTwoSpecialMetricEq.ofCurveCharts QF QG H FL FM hH hFM dH dFM
    hcover dF0 dG0 dF1 dG1 ofReal intF intG ptsF ptsG nF nG νF νG hpairF hpairG hνF hνG hswap)

end Special

end ArithCoh.Jorgenson.DeligneIC2
