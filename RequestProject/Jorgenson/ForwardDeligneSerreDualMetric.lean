module

public import RequestProject.Jorgenson.ForwardDeligneSerreDualExtension
public import RequestProject.Jorgenson.ForwardDeligneDualLineSections

/-!
# The area density and the dual metric on `L' = ω ⊗ L⁻¹`

Given the derivative frame atlas `Dat` of `omegaAdj` (chart-level adjunction comparison) and
metric data `(A, H)` on `L`, this file constructs on `L' = arithmeticSerreTarget C L hL`:

* `serreArea A`: the area density `A` read on `L'` (an area density only depends on the charts;
  on the gauge-fixed frame `auxSerre p` it is `A` on its companion `auxBase p`, which has the
  same chart: `serreArea_weight_auxSerre`);
* `serreMetric A H`: the dual metric `(A H)⁻¹` on `L' = K ⊗ L⁻¹` (`‖dz ⊗ e⁻¹‖² = 1/(A H)`),
  explicitly `serreMetric_weight_auxSerre`.

Both are obtained by extending from the covering sub-atlas of gauge-fixed frames
(`ForwardDeligneSerreDualExtension`); the cocycle laws on the sub-atlas are exactly the
transformation law `coeff_{L'} = coeff_L⁻¹ · T'` of `complexFibreLineFrameCoefficient_derivSerreIndex`
and the laws of `A`, `H`.

Also: `exists_serrePartition`, a finite smooth partition of unity of `L'` all of whose frames are
gauge-fixed frames `auxSerre p` (so each has an `L`-companion with literally the same chart).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Curves ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine
open scoped Topology ContDiff Manifold

namespace ArithCoh.Jorgenson.DeligneSerreDual

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (L : C.X.Modules) (hL : LocallyRankOne L)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (Dat : DerivativeFrameAtlas C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C))

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Ls" => arithmeticSerreTarget C L hL
local notation "χ" => complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth L
local notation "χ'" => complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth
  (arithmeticSerreTarget C L hL)
local notation "sA" => auxSerre C σ L hL hSmooth Dat
local notation "bA" => auxBase C σ L hL hSmooth Dat

local instance serreDualMetricPointTopology :
    TopologicalSpace (ComplexRationalPoint C₀ σ) := complexRationalPointTopology C₀ σ

/-- The gauge-fixed frame and its companion have literally the same chart. -/
theorem chart_auxSerre (p : ComplexRationalPoint C₀ σ) : χ' (sA p) = χ (bA p) := rfl

/-- The transformation law of the gauge-fixed frames (specialization of
`complexFibreLineFrameCoefficient_derivSerreIndex`). -/
theorem coeff_auxSerre (p q : ComplexRationalPoint C₀ σ) (z : ℂ) :
    complexFibreLineFrameCoefficient C₀ σ hSmooth Ls (sA p) (sA q) z =
      (complexFibreLineFrameCoefficient C₀ σ hSmooth L (bA p) (bA q) z)⁻¹ *
        deriv ((χ (bA p)).symm.trans (χ (bA q))) z :=
  complexFibreLineFrameCoefficient_derivSerreIndex C σ L hL hSmooth Dat p q
    (auxOmega C σ L hL p) (auxOmega C σ L hL q) (auxPoint C σ p) (auxPoint C σ q)
    (auxOpen_le C σ L hL p) (auxOpen_le C σ L hL q) (aux_mem C σ L hL p) (aux_mem C σ L hL q) z

variable (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C.toProjectiveFlatRelativeCurve σ hSmooth L)

/-- The sub-atlas weights of the area density `A` on `L'`. -/
def serreAreaSub : SubAtlasWeights (areaCocycle C₀ σ hSmooth Ls) where
  s := sA
  mem := auxSerre_mem_source C σ L hL hSmooth Dat
  w p := A.weight (bA p)
  smooth p := A.smooth (bA p)
  pos p z hz := A.positive (bA p) z hz
  law p q z hz := A.transition (bA p) (bA q) z hz

/-- **The area density `A`, read on `L'`.** -/
def serreArea : ComplexFibreSmoothAreaDensity C₀ σ hSmooth Ls :=
  extArea (serreAreaSub C σ L hL hSmooth Dat A)

theorem serreArea_weight_auxSerre (p : ComplexRationalPoint C₀ σ) {z : ℂ}
    (hz : z ∈ (χ' (sA p)).target) :
    (serreArea C σ L hL hSmooth Dat A).weight (sA p) z = A.weight (bA p) z :=
  extWeight_sub (serreAreaSub C σ L hL hSmooth Dat A) p hz

/-- The law of the dual metric `(A H)⁻¹` among the gauge-fixed frames. -/
theorem serreMetric_law (p q : ComplexRationalPoint C₀ σ) {z : ℂ}
    (hz : z ∈ ((χ' (sA p)).symm.trans (χ' (sA q))).source) :
    (A.weight (bA p) z * H.weight (bA p) z)⁻¹ =
      (metricCocycle C₀ σ hSmooth Ls).κ (sA p) (sA q) z *
        (A.weight (bA q) (((χ' (sA p)).symm.trans (χ' (sA q))) z) *
          H.weight (bA q) (((χ' (sA p)).symm.trans (χ' (sA q))) z))⁻¹ := by
  have hz' : z ∈ ((χ (bA p)).symm.trans (χ (bA q))).source := hz
  change _ = (Complex.normSq (complexFibreLineFrameCoefficient C₀ σ hSmooth Ls
    (sA p) (sA q) z))⁻¹ * _
  rw [coeff_auxSerre]
  have hA := A.transition (bA p) (bA q) z hz'
  have hH := H.transition (bA p) (bA q) z hz'
  have hrev := complexFibreLineFrameCoefficient_mul_reverse_transport C₀ σ hSmooth L
    (bA p) (bA q) z hz'
  have hrev' := congrArg Complex.normSq hrev
  rw [Complex.normSq_mul, map_one] at hrev'
  change A.weight (bA p) z = _ * A.weight (bA q) (((χ (bA p)).symm.trans (χ (bA q))) z) at hA
  change H.weight (bA p) z = _ * H.weight (bA q) (((χ (bA p)).symm.trans (χ (bA q))) z) at hH
  change _ = _ * (A.weight (bA q) (((χ (bA p)).symm.trans (χ (bA q))) z) *
    H.weight (bA q) (((χ (bA p)).symm.trans (χ (bA q))) z))⁻¹
  rw [hA, hH]
  have hc : Complex.normSq (complexFibreLineFrameCoefficient C₀ σ hSmooth L (bA p) (bA q) z) ≠ 0 :=
    (Complex.normSq_pos.mpr (complexFibreLineFrameCoefficient_ne_zero C₀ σ hSmooth L _ _ z hz')).ne'
  have hd : Complex.normSq (deriv ((χ (bA p)).symm.trans (χ (bA q))) z) ≠ 0 :=
    (Complex.normSq_pos.mpr (complexFibreFrameTransition_deriv_ne_zero C₀ σ hSmooth L _ _ hz')).ne'
  have hrw : Complex.normSq (complexFibreLineFrameCoefficient C₀ σ hSmooth L (bA q) (bA p)
      (((χ (bA p)).symm.trans (χ (bA q))) z)) =
      (Complex.normSq (complexFibreLineFrameCoefficient C₀ σ hSmooth L (bA p) (bA q) z))⁻¹ :=
    (inv_eq_of_mul_eq_one_right hrev').symm
  rw [hrw, Complex.normSq_mul, Complex.normSq_inv]
  field_simp

/-- The sub-atlas weights of the dual metric `(A H)⁻¹` on `L'`. -/
def serreMetricSub : SubAtlasWeights (metricCocycle C₀ σ hSmooth Ls) where
  s := sA
  mem := auxSerre_mem_source C σ L hL hSmooth Dat
  w p z := (A.weight (bA p) z * H.weight (bA p) z)⁻¹
  smooth p := ((A.smooth (bA p)).mul (H.smooth (bA p))).inv (fun z hz =>
    (mul_pos (A.positive (bA p) z hz) (H.positive (bA p) z hz)).ne')
  pos p z hz := inv_pos.mpr (mul_pos (A.positive (bA p) z hz) (H.positive (bA p) z hz))
  law p q z hz := serreMetric_law C σ L hL hSmooth Dat A H p q hz

/-- **The dual metric `(A H)⁻¹` on `L' = K ⊗ L⁻¹`.** -/
def serreMetric : ComplexFibreSmoothLineCoefficientMetric C₀ σ hSmooth Ls :=
  extMetric (serreMetricSub C σ L hL hSmooth Dat A H)

theorem serreMetric_weight_auxSerre (p : ComplexRationalPoint C₀ σ) {z : ℂ}
    (hz : z ∈ (χ' (sA p)).target) :
    (serreMetric C σ L hL hSmooth Dat A H).weight (sA p) z =
      (A.weight (bA p) z * H.weight (bA p) z)⁻¹ :=
  extWeight_sub (serreMetricSub C σ L hL hSmooth Dat A H) p hz

/-- On the gauge-fixed frames, `A' · H' = H⁻¹`. -/
theorem serreArea_mul_serreMetric_auxSerre (p : ComplexRationalPoint C₀ σ) {z : ℂ}
    (hz : z ∈ (χ' (sA p)).target) :
    (serreArea C σ L hL hSmooth Dat A).weight (sA p) z *
        (serreMetric C σ L hL hSmooth Dat A H).weight (sA p) z = (H.weight (bA p) z)⁻¹ := by
  rw [serreArea_weight_auxSerre C σ L hL hSmooth Dat A p hz,
    serreMetric_weight_auxSerre C σ L hL hSmooth Dat A H p hz]
  have hA := (A.positive (bA p) z hz).ne'
  field_simp

/-! ### A partition of unity of `L'` by gauge-fixed frames -/

/-- **A finite smooth partition of unity of `L'` subordinate to gauge-fixed frames.** -/
theorem exists_serrePartition :
    ∃ P' : ComplexFibreFiniteFramePartition C₀ σ hSmooth Ls,
      ∀ j ∈ P'.frames, ∃ p, j = sA p := by
  classical
  letI := complexRationalPoint_compactSpace C₀ σ
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : ComplexRationalPoint C₀ σ => (χ' (sA p)).source)
    (fun p => (χ' (sA p)).open_source)
    (fun p _ => Set.mem_iUnion.mpr ⟨p, auxSerre_mem_source C σ L hL hSmooth Dat p⟩)
  let s : Finset (ComplexFibreLineFrameChartIndex C₀ σ Ls) := t.image sA
  have hs : ∀ p : ComplexRationalPoint C₀ σ, ∃ i ∈ s, p ∈ (χ' i).source := by
    intro p
    obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ p))
    obtain ⟨hqt, hp⟩ := Set.mem_iUnion.mp hq
    exact ⟨sA q, Finset.mem_image_of_mem _ hqt, hp⟩
  let U : s → Opens (ComplexRationalPoint C₀ σ) := fun i =>
    ⟨(χ' i.val).source, (χ' i.val).open_source⟩
  have hU : (⨆ i, U i) = ⊤ := by
    apply top_unique
    intro p _
    obtain ⟨i, hi, hp⟩ := hs p
    exact Opens.mem_iSup.mpr ⟨⟨i, hi⟩, hp⟩
  letI := complexFibreChartedSpace C₀ σ hSmooth
  obtain ⟨ρ, hρ⟩ := complexFibre_exists_smoothPartition C₀ σ hSmooth U hU
  refine ⟨⟨s, hs, fun i => ρ i, ?_, ρ.nonneg, ?_, hρ⟩, ?_⟩
  · intro i j
    exact complexFibre_contMDiff_frame_pullback C₀ σ hSmooth Ls (ρ i) (ρ i).contMDiff j
  · intro p
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ p)
  · intro j hj
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨p, rfl⟩

/-- A fixed partition of `L'` by gauge-fixed frames. -/
def serrePartition : ComplexFibreFiniteFramePartition C₀ σ hSmooth Ls :=
  (exists_serrePartition C σ L hL hSmooth Dat).choose

theorem serrePartition_frames (j : (serrePartition C σ L hL hSmooth Dat).frames) :
    ∃ p, j.val = sA p :=
  (exists_serrePartition C σ L hL hSmooth Dat).choose_spec j.val j.property

end ArithCoh.Jorgenson.DeligneSerreDual
