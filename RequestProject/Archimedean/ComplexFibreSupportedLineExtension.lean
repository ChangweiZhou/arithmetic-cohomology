module

public import RequestProject.Archimedean.ComplexFibreLineDescentSheaves
public import Mathlib.Topology.Algebra.Support

/-!
# Supported weighted zero-extension for actual line sections

A real scalar weight is smooth when its pullback through each actual inverse
frame chart is real C-infinity. If its topological support lies in V, multiplying
an actual degree-zero section on U intersect V and extending by zero constructs
an actual smooth line section on U. The boundary proof pulls local vanishing
back through the continuous inverse chart. No smooth section extension is an
input. The original frame coefficients and literal chart restrictions are used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance supportedLineExtensionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Real smoothness of a scalar on actual points, measured on the actual frame
charts. This is a smooth-weight hypothesis, not an extension hypothesis. -/
def ComplexFibreFrameSmoothWeight (ρ : ComplexRationalPoint C σ → ℝ) : Prop :=
  ∀ i : ComplexFibreLineFrameChartIndex C σ L,
    ContDiffOn ℝ ∞ (fun z => ρ ((complexFibreLineFrameChart C σ hSmooth L i).symm z))
      (complexFibreLineFrameChart C σ hSmooth L i).target

/-- On a chart, support contained in V makes the product smooth on U even when
the coefficient representative is smooth only over U intersect V. -/
theorem complexFibre_supported_weighted_representative_smooth
    (U V : ComplexFibreAnalyticOpen C σ) (ρ : ComplexRationalPoint C σ → ℝ)
    (hρ : ComplexFibreFrameSmoothWeight C σ hSmooth L ρ)
    (hs : tsupport ρ ⊆ (V : Set _))
    (i : ComplexFibreLineFrameChartIndex C σ L) (F : ℂ → ℂ)
    (hF : ContDiffOn ℝ ∞ F
      (complexFibreOpenLineFrameChart C σ hSmooth L (U ⊓ V) i).target) :
    ContDiffOn ℝ ∞ (fun z =>
      ρ ((complexFibreLineFrameChart C σ hSmooth L i).symm z) • F z)
      (complexFibreOpenLineFrameChart C σ hSmooth L U i).target := by
  let φ := complexFibreLineFrameChart C σ hSmooth L i
  intro z hz
  by_cases hp : φ.symm z ∈ tsupport ρ
  · have hzUV : z ∈
        (complexFibreOpenLineFrameChart C σ hSmooth L (U ⊓ V) i).target :=
      ⟨hz.1, hz.2, hs hp⟩
    exact ((hρ i).contDiffAt (φ.open_target.mem_nhds hz.1)).smul
      (hF.contDiffAt ((complexFibreOpenLineFrameChart C σ hSmooth L (U ⊓ V) i).open_target.mem_nhds
        hzUV)) |>.contDiffWithinAt
  · have hzero : ρ =ᶠ[𝓝 (φ.symm z)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hp
    have hpull : (fun y => ρ (φ.symm y)) =ᶠ[𝓝 z] 0 :=
      hzero.comp_tendsto (φ.continuousAt_symm hz.1)
    have hlocal : ContDiffAt ℝ ∞ (fun y => ρ (φ.symm y) • F y) z := by
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      exact hpull.mono (fun y hy => by
        change ρ (φ.symm y) • F y = 0
        change ρ (φ.symm y) = 0 at hy
        rw [hy, zero_smul])
    exact hlocal.contDiffWithinAt

/-- Literal weighted extension by zero of coefficients, with no representative
choice in its values. -/
def complexFibreLineZeroSupportedValues
    (U V : ComplexFibreAnalyticOpen C σ) (ρ : ComplexRationalPoint C σ → ℝ)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U ⊓ V)) :
    ComplexFibreOpenLineTargetScalarFamily C σ hSmooth L U := by
  classical
  exact fun i z =>
    if hp : (complexFibreLineFrameChart C σ hSmooth L i).symm z.val ∈ V then
      ρ ((complexFibreLineFrameChart C σ hSmooth L i).symm z.val) •
        f.val i ⟨z.val, z.property.1, z.property.2, hp⟩
    else 0

/-- The explicit coefficients admit genuine real smooth chart witnesses. -/
theorem complexFibreLineZeroSupportedValues_smooth
    (U V : ComplexFibreAnalyticOpen C σ) (ρ : ComplexRationalPoint C σ → ℝ)
    (hρ : ComplexFibreFrameSmoothWeight C σ hSmooth L ρ)
    (hs : tsupport ρ ⊆ (V : Set _))
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U ⊓ V))
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ∃ F : ℂ → ℂ,
      ContDiffOn ℝ ∞ F (complexFibreOpenLineFrameChart C σ hSmooth L U i).target ∧
      ∀ z : {z : ℂ // z ∈
        (complexFibreOpenLineFrameChart C σ hSmooth L U i).target},
        F z.val = complexFibreLineZeroSupportedValues C σ hSmooth L U V ρ f i z := by
  classical
  obtain ⟨F, hF, hFf⟩ := f.property.1 i
  refine ⟨fun z => ρ ((complexFibreLineFrameChart C σ hSmooth L i).symm z) • F z,
    complexFibre_supported_weighted_representative_smooth C σ hSmooth L U V ρ hρ hs i F hF,
    ?_⟩
  intro z
  by_cases hp : (complexFibreLineFrameChart C σ hSmooth L i).symm z.val ∈ V
  · simp only [complexFibreLineZeroSupportedValues, dif_pos hp]
    rw [hFf ⟨z.val, z.property.1, z.property.2, hp⟩]
  · have hzero : ρ ((complexFibreLineFrameChart C σ hSmooth L i).symm z.val) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hp (hs ht))
    simp only [complexFibreLineZeroSupportedValues, dif_neg hp, hzero, zero_smul]

/-- The weighted zero-extension obeys the original, evaluated frame descent law. -/
theorem complexFibreLineZeroSupportedValues_descent
    (U V : ComplexFibreAnalyticOpen C σ) (ρ : ComplexRationalPoint C σ → ℝ)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U ⊓ V))
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ ((complexFibreOpenLineFrameChart C σ hSmooth L U i).symm.trans
      (complexFibreOpenLineFrameChart C σ hSmooth L U j)).source) :
    complexFibreLineZeroSupportedValues C σ hSmooth L U V ρ f i ⟨z, hz.1⟩ =
      complexFibreLineFrameCoefficient C σ hSmooth L i j z *
        complexFibreLineZeroSupportedValues C σ hSmooth L U V ρ f j
          ⟨((complexFibreOpenLineFrameChart C σ hSmooth L U i).symm.trans
              (complexFibreOpenLineFrameChart C σ hSmooth L U j)) z,
            (complexFibreOpenLineFrameChart C σ hSmooth L U j).map_source hz.2⟩ := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  have hpoint : (complexFibreLineFrameChart C σ hSmooth L j).symm
      (((complexFibreOpenLineFrameChart C σ hSmooth L U i).symm.trans
        (complexFibreOpenLineFrameChart C σ hSmooth L U j)) z) = (φ i).symm z := by
    change (φ j).symm ((φ j) ((φ i).symm z)) = (φ i).symm z
    exact (φ j).left_inv hz.2.1
  by_cases hp : (φ i).symm z ∈ V
  · have hpj : (complexFibreLineFrameChart C σ hSmooth L j).symm
        (((complexFibreOpenLineFrameChart C σ hSmooth L U i).symm.trans
          (complexFibreOpenLineFrameChart C σ hSmooth L U j)) z) ∈ V := by
      rw [hpoint]; exact hp
    have hzUV : z ∈
        ((complexFibreOpenLineFrameChart C σ hSmooth L (U ⊓ V) i).symm.trans
          (complexFibreOpenLineFrameChart C σ hSmooth L (U ⊓ V) j)).source :=
      ⟨⟨hz.1.1, hz.1.2, hp⟩, ⟨hz.2.1, hz.2.2, hp⟩⟩
    dsimp only [complexFibreLineZeroSupportedValues]
    rw [dif_pos hp, dif_pos hpj, hpoint, f.property.2 i j z hzUV]
    exact (mul_smul_comm _ _ _).symm
  · have hpj : (complexFibreLineFrameChart C σ hSmooth L j).symm
        (((complexFibreOpenLineFrameChart C σ hSmooth L U i).symm.trans
          (complexFibreOpenLineFrameChart C σ hSmooth L U j)) z) ∉ V := by
      rw [hpoint]; exact hp
    dsimp only [complexFibreLineZeroSupportedValues]
    rw [dif_neg hp, dif_neg hpj, mul_zero]

/-- Construct weighted extension by zero as a complex-linear map between the
actual coefficient-section modules on U intersect V and U. -/
def complexFibreLineZeroSupportedExtend
    (U V : ComplexFibreAnalyticOpen C σ) (ρ : ComplexRationalPoint C σ → ℝ)
    (hρ : ComplexFibreFrameSmoothWeight C σ hSmooth L ρ)
    (hs : tsupport ρ ⊆ (V : Set _)) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U ⊓ V) →ₗ[ℂ]
      complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L U := by
  classical
  refine
    { toFun := fun f => ⟨complexFibreLineZeroSupportedValues C σ hSmooth L U V ρ f,
        complexFibreLineZeroSupportedValues_smooth C σ hSmooth L U V ρ hρ hs f,
        complexFibreLineZeroSupportedValues_descent C σ hSmooth L U V ρ f⟩
      map_add' := ?_
      map_smul' := ?_ }
  · intro f g
    apply Subtype.ext
    funext i z
    by_cases hp : (complexFibreLineFrameChart C σ hSmooth L i).symm z.val ∈ V
    · simp [complexFibreLineZeroSupportedValues, hp, smul_add]
    · simp [complexFibreLineZeroSupportedValues, hp]
  · intro a f
    apply Subtype.ext
    funext i z
    by_cases hp : (complexFibreLineFrameChart C σ hSmooth L i).symm z.val ∈ V
    · simp [complexFibreLineZeroSupportedValues, hp, mul_left_comm]
    · simp [complexFibreLineZeroSupportedValues, hp]

/-- The actual value over V is the weight times the original coefficient. -/
theorem complexFibreLineZeroSupportedExtend_apply_of_mem
    (U V : ComplexFibreAnalyticOpen C σ) (ρ : ComplexRationalPoint C σ → ℝ)
    (hρ : ComplexFibreFrameSmoothWeight C σ hSmooth L ρ) (hs : tsupport ρ ⊆ (V : Set _))
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U ⊓ V))
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L U i).target})
    (hp : (complexFibreLineFrameChart C σ hSmooth L i).symm z.val ∈ V) :
    (complexFibreLineZeroSupportedExtend C σ hSmooth L U V ρ hρ hs f).val i z =
      ρ ((complexFibreLineFrameChart C σ hSmooth L i).symm z.val) •
        f.val i ⟨z.val, z.property.1, z.property.2, hp⟩ := by
  classical
  exact dif_pos hp

/-- Outside V, the constructed coefficient is literally zero. -/
theorem complexFibreLineZeroSupportedExtend_apply_of_not_mem
    (U V : ComplexFibreAnalyticOpen C σ) (ρ : ComplexRationalPoint C σ → ℝ)
    (hρ : ComplexFibreFrameSmoothWeight C σ hSmooth L ρ) (hs : tsupport ρ ⊆ (V : Set _))
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U ⊓ V))
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L U i).target})
    (hp : (complexFibreLineFrameChart C σ hSmooth L i).symm z.val ∉ V) :
    (complexFibreLineZeroSupportedExtend C σ hSmooth L U V ρ hρ hs f).val i z = 0 := by
  classical
  exact dif_neg hp

/-- Restriction to the original overlap recovers precisely the weighted
original section, chart by chart. -/
theorem complexFibreLineZeroSupportedExtend_restrict_apply
    (U V : ComplexFibreAnalyticOpen C σ) (ρ : ComplexRationalPoint C σ → ℝ)
    (hρ : ComplexFibreFrameSmoothWeight C σ hSmooth L ρ) (hs : tsupport ρ ⊆ (V : Set _))
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U ⊓ V))
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L (U ⊓ V) i).target}) :
    (complexFibreOpenLineZeroRestrict C σ hSmooth L inf_le_left
      (complexFibreLineZeroSupportedExtend C σ hSmooth L U V ρ hρ hs f)).val i z =
      ρ ((complexFibreLineFrameChart C σ hSmooth L i).symm z.val) • f.val i z := by
  exact complexFibreLineZeroSupportedExtend_apply_of_mem C σ hSmooth L U V ρ hρ hs f i
    ⟨z.val, z.property.1, z.property.2.1⟩ z.property.2.2

/-- Weighted zero-extension commutes with restriction of its receiving open. -/
theorem complexFibreLineZeroSupportedExtend_restrict
    (U U' V : ComplexFibreAnalyticOpen C σ) (h : U' ≤ U)
    (ρ : ComplexRationalPoint C σ → ℝ)
    (hρ : ComplexFibreFrameSmoothWeight C σ hSmooth L ρ) (hs : tsupport ρ ⊆ (V : Set _))
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U ⊓ V)) :
    complexFibreOpenLineZeroRestrict C σ hSmooth L h
      (complexFibreLineZeroSupportedExtend C σ hSmooth L U V ρ hρ hs f) =
      complexFibreLineZeroSupportedExtend C σ hSmooth L U' V ρ hρ hs
        (complexFibreOpenLineZeroRestrict C σ hSmooth L (inf_le_inf h le_rfl) f) := by
  apply Subtype.ext
  funext i z
  rfl

/-- A zero scalar value forces the extended coefficient to vanish, including
at points inside V. -/
theorem complexFibreLineZeroSupportedExtend_apply_of_weight_zero
    (U V : ComplexFibreAnalyticOpen C σ) (ρ : ComplexRationalPoint C σ → ℝ)
    (hρ : ComplexFibreFrameSmoothWeight C σ hSmooth L ρ) (hs : tsupport ρ ⊆ (V : Set _))
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L (U ⊓ V))
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L U i).target})
    (hzero : ρ ((complexFibreLineFrameChart C σ hSmooth L i).symm z.val) = 0) :
    (complexFibreLineZeroSupportedExtend C σ hSmooth L U V ρ hρ hs f).val i z = 0 := by
  classical
  change complexFibreLineZeroSupportedValues C σ hSmooth L U V ρ f i z = 0
  by_cases hp : (complexFibreLineFrameChart C σ hSmooth L i).symm z.val ∈ V
  · simp only [complexFibreLineZeroSupportedValues, dif_pos hp, hzero, zero_smul]
  · simp only [complexFibreLineZeroSupportedValues, dif_neg hp]

end ArithCoh.Archimedean
