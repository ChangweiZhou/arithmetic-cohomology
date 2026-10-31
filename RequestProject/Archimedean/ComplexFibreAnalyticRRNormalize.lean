module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRPrincipal

/-!
# Normalisation of chart-meromorphic families into `L(E)` and `Ω(E)`

`complexFibreRRNormalize S E A F`: for a coefficient family `F` that is holomorphic and
transforms by the multiplier `A` (`1` for functions, the chart derivative for one-forms)
away from a finite set `S ⊇ supp E`, fill the removable singularities at the points of
`S` where `E = 0` and put `0` at the points of `supp E`. The result lies in `L(E)`
(`complexFibreRRNormalize_memL`) or `Ω(E)` (`complexFibreRRNormalize_memOmega`) as soon as
`F` satisfies the order bounds, and it agrees with `F` away from `S`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance analyticRRNormalizePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (S : Finset (ComplexRationalPoint C σ)) (E : ComplexFibreAnalyticDivisor C σ)
  (A : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf) → ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf) → ℂ → ℂ)
  (F : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf) → ℂ → ℂ)

open Classical in
/-- The normalised family. -/
def complexFibreRRNormalize (i : I) (z : ℂ) : ℂ :=
  if z ∈ (φ i).target then
    (if (φ i).symm z ∈ S then
      (if E ((φ i).symm z) = 0 then limUnder (𝓝[≠] z) (F i) else 0)
    else F i z)
  else 0

theorem complexFibreRRNormalize_of_not_mem {i : I} {z : ℂ} (hz : z ∈ (φ i).target)
    (hS : (φ i).symm z ∉ S) : complexFibreRRNormalize (hSmooth := hSmooth) S E F i z = F i z := by
  rw [complexFibreRRNormalize, if_pos hz, if_neg hS]

theorem complexFibreRRNormalize_of_ne {i : I} {z : ℂ} (hz : z ∈ (φ i).target)
    (hS : (φ i).symm z ∈ S) (hE : E ((φ i).symm z) ≠ 0) :
    complexFibreRRNormalize (hSmooth := hSmooth) S E F i z = 0 := by
  rw [complexFibreRRNormalize, if_pos hz, if_pos hS, if_neg hE]

theorem complexFibreRRNormalize_off {i : I} {z : ℂ} (hz : z ∉ (φ i).target) :
    complexFibreRRNormalize (hSmooth := hSmooth) S E F i z = 0 := by
  rw [complexFibreRRNormalize, if_neg hz]

theorem complexFibreRRNormalize_eventually {i : I} {z : ℂ} (hz : z ∈ (φ i).target) :
    complexFibreRRNormalize (hSmooth := hSmooth) S E F i =ᶠ[𝓝[≠] z] F i := by
  filter_upwards [complexFibreRR_eventually_ne_not_mem (S := S) hz] with w hw
  exact complexFibreRRNormalize_of_not_mem S E F hw.1 hw.2

variable (hF1 : ∀ (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (z : ℂ), z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
      i).target → (complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i).symm z ∉ S → AnalyticAt ℂ (F i) z)
  (hF2 : ∀ (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (z : ℂ), z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
      i).target → (complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i).symm z ∈ S →
      E ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
        i).symm z) = 0 → MeromorphicAt (F i) z ∧ 0 ≤ meromorphicOrderAt (F i) z)
include hF1 hF2

theorem complexFibreRRNormalize_analyticAt {i : I} {z : ℂ} (hz : z ∈ (φ i).target)
    (hE : (φ i).symm z ∉ S ∨ E ((φ i).symm z) = 0) :
    AnalyticAt ℂ (complexFibreRRNormalize (hSmooth := hSmooth) S E F i) z := by
  classical
  by_cases hS : (φ i).symm z ∈ S
  · have hE0 : E ((φ i).symm z) = 0 := hE.resolve_left (not_not.mpr hS)
    obtain ⟨hm, ho⟩ := hF2 i z hz hS hE0
    obtain ⟨V, hVsub, hVo, hzV⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (complexFibreRR_eventually_ne_not_mem (S := S) hz))
    obtain ⟨R, hR, hRF⟩ := complexFibreRR_removable hVo hzV
      (fun w hw hwz => hF1 i w (hVsub hw hwz).1 (hVsub hw hwz).2) hm ho
    have hlim : Tendsto (F i) (𝓝[≠] z) (𝓝 (R z)) := by
      refine ((hR z hzV).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hVo.mem_nhds hzV), self_mem_nhdsWithin] with w hw hwz
      exact hRF w hw hwz
    refine (hR z hzV).congr ?_
    filter_upwards [hVo.mem_nhds hzV] with w hw
    by_cases hwz : w = z
    · subst hwz
      rw [complexFibreRRNormalize, if_pos hz, if_pos hS, if_pos hE0, hlim.limUnder_eq]
    · rw [complexFibreRRNormalize_of_not_mem S E F (hVsub hw hwz).1 (hVsub hw hwz).2,
        hRF w hw hwz]
  · refine (hF1 i z hz hS).congr ?_
    filter_upwards [complexFibreRR_eventually_not_mem hz hS] with w hw
    exact (complexFibreRRNormalize_of_not_mem S E F hw.1 hw.2).symm

variable (hA : ∀ (i j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (z : ℂ), z ∈ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
      i).symm.trans (complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) j)).source → AnalyticAt ℂ (A i j) z)
  (hF3 : ∀ (i j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (z : ℂ), z ∈ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
      i).symm.trans (complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) j)).source →
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z ∉ S →
      F i z = F j (((complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) i).symm.trans (complexFibreLineFrameChart C σ hSmooth
          (SheafOfModules.unit C.X.ringCatSheaf) j)) z) * A i j z)
include hA hF3

theorem complexFibreRRNormalize_transition (i j : I) {z : ℂ}
    (hz : z ∈ ((φ i).symm.trans (φ j)).source) :
    complexFibreRRNormalize (hSmooth := hSmooth) S E F i z =
      complexFibreRRNormalize (hSmooth := hSmooth) S E F j (((φ i).symm.trans (φ j)) z) *
        A i j z := by
  have hkinv : (φ j).symm (((φ i).symm.trans (φ j)) z) = (φ i).symm z := (φ j).left_inv hz.2
  have hzt : z ∈ (φ i).target := hz.1
  have hTt : ((φ i).symm.trans (φ j)) z ∈ (φ j).target := (φ j).map_source hz.2
  by_cases hS : (φ i).symm z ∈ S
  · by_cases hE : E ((φ i).symm z) = 0
    · have hL := complexFibreRRNormalize_analyticAt S E F hF1 hF2 hzt (Or.inr hE)
      have hRj := complexFibreRRNormalize_analyticAt S E F hF1 hF2 hTt
        (Or.inr (by rw [hkinv]; exact hE))
      have hT := complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O i j z hz
      have hR : AnalyticAt ℂ (fun w => complexFibreRRNormalize (hSmooth := hSmooth) S E F j
          (((φ i).symm.trans (φ j)) w) * A i j w) z :=
        (AnalyticAt.comp (f := ⇑((φ i).symm.trans (φ j))) hRj hT).mul (hA i j z hz)
      apply complexFibreML_eq_of_nhdsNE hL.continuousAt hR.continuousAt
      filter_upwards [nhdsWithin_le_nhds (((φ i).symm.trans (φ j)).open_source.mem_nhds hz),
        complexFibreRR_eventually_ne_not_mem (S := S) hzt] with w hw hwS
      have hkw : (φ j).symm (((φ i).symm.trans (φ j)) w) = (φ i).symm w := (φ j).left_inv hw.2
      rw [complexFibreRRNormalize_of_not_mem S E F hwS.1 hwS.2,
        complexFibreRRNormalize_of_not_mem S E F
          (show ((φ i).symm.trans (φ j)) w ∈ (φ j).target from (φ j).map_source hw.2)
          (show (φ j).symm (((φ i).symm.trans (φ j)) w) ∉ S by rw [hkw]; exact hwS.2),
        hF3 i j w hw hwS.2]
    · rw [complexFibreRRNormalize_of_ne S E F hzt hS hE,
        complexFibreRRNormalize_of_ne S E F hTt (by rw [hkinv]; exact hS) (by rw [hkinv]; exact hE),
        zero_mul]
  · rw [complexFibreRRNormalize_of_not_mem S E F hzt hS,
      complexFibreRRNormalize_of_not_mem S E F hTt (by rw [hkinv]; exact hS), hF3 i j z hz hS]

omit hA hF3 in
theorem complexFibreRRNormalize_order (hord : ∀ (i : I) (z : ℂ), z ∈ (φ i).target →
      E ((φ i).symm z) ≠ 0 → MeromorphicAt (F i) z) {i : I} {z : ℂ} (hz : z ∈ (φ i).target)
    (hE : E ((φ i).symm z) ≠ 0) :
    MeromorphicAt (complexFibreRRNormalize (hSmooth := hSmooth) S E F i) z ∧
      meromorphicOrderAt (complexFibreRRNormalize (hSmooth := hSmooth) S E F i) z =
        meromorphicOrderAt (F i) z :=
  ⟨(hord i z hz hE).congr (complexFibreRRNormalize_eventually S E F hz).symm,
    meromorphicOrderAt_congr (complexFibreRRNormalize_eventually S E F hz)⟩

end ArithCoh.Archimedean
