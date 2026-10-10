module

public import RequestProject.Archimedean.ComplexFibreCutoffLocalCountedComparison
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Archimedean.HeatFiniteSupportSchur
public import RequestProject.Archimedean.ChartCompactSchurColumns

/-! The literal source-localized global counted entry acts on the genuine
single-chart source insertion. The source cutoff is used once; the actual
local cutoff cancels because it is one on its support. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

private theorem countedKernel_strip_entry_fixed
    {I : Type*} [TopologicalSpace I] (K₀ : ℝ → I × ℂ → I × ℂ → ℂ)
    {T t : ℝ} (hK : HeatKernelStripContinuous K₀ T) (ht : 0 < t) (htT : t ≤ T)
    (i j : I) : Continuous (fun p : ℂ × ℂ => K₀ t (i,p.1) (j,p.2)) :=
  (hK t ht).comp_continuous (f := fun p : ℂ × ℂ => (t,(i,p.1),(j,p.2)))
    (by fun_prop) (fun _ => ⟨le_rfl,htT⟩)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance cutoffLocalKernelEntryPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance cutoffLocalKernelEntryIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance cutoffLocalKernelEntryIndexTopology : TopologicalSpace P.frames := ⊥
local instance cutoffLocalKernelEntryIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩
local instance cutoffLocalKernelEntryIndexDecidable : DecidableEq P.frames := Classical.decEq _

local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "Hk" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "Schur" => complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H
local notation "τg" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "Spt" => complexFibreFrozenResidualPlaneSupport C σ hSmooth L P

variable (i j : P.frames)
  (ψ β : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1) (hβ : ∀ z, ‖β z‖ ≤ 1)

local notation "Bop" => chartCutoffL2Multiplier β ψ hβ hψ

theorem exists_complexFibreCutoffLocalGlobalKernelEntry
    (hflat : ∀ y ∈ tsupport β, ψ y = 1)
    {t : ℝ} (ht : 0 < t) (htg : t ≤ τg) :
    ∃ G : L2SchurKernel (volume : Measure ℂ) volume,
      (∀ x y, G.kernel x y = Hk t (i,x) (j,y) * (β y : ℂ)) ∧
      Continuous (Function.uncurry G.kernel) ∧
      MemLp (Function.uncurry G.kernel) 2 ((volume : Measure ℂ).prod volume) ∧
      ∀ u : ChartL2, G.operator u =
        V ((Schur t ht htg).operator (U (Pi.single j (Bop u)))) i := by
  classical
  let F : ℂ → ℂ → ℂ := fun x y => Hk t (i,x) (j,y) * (β y : ℂ)
  have hc : Continuous (Function.uncurry F) := by
    have hh : Continuous (fun p : ℂ × ℂ => Hk t (i,p.1) (j,p.2)) :=
      countedKernel_strip_entry_fixed Hk
        (complexFibreFrozenCorrectedCountedKernel_stripContinuous C σ hSmooth L P A H) ht htg i j
    exact hh.mul (Complex.continuous_ofReal.comp (β.contDiff.continuous.comp continuous_snd))
  have hS := complexFibreFrozenResidualPlaneSupport_isCompact C σ hSmooth L P
  have htarget : ∀ x y, x ∉ Spt → F x y = 0 := by
    intro x y hx
    simp only [F,complexFibreFrozenCorrectedCountedKernel_target_zero_of_notMem_planeSupport
      C σ hSmooth L P A H i j t hx y,zero_mul]
  have hsource : ∀ x y, y ∉ tsupport β → F x y = 0 := by
    intro x y hy
    simp only [F,image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,mul_zero]
  obtain ⟨B,hB,hbound⟩ := exists_bound_compact_kernel F Spt (tsupport β) hS β.hasCompactSupport
    hc htarget hsource
  let G := finiteSupportSchurKernel volume volume F hc.measurable Spt (tsupport β)
    hS.measurableSet β.hasCompactSupport.measurableSet hS.measure_ne_top
    β.hasCompactSupport.measure_ne_top B hB hbound htarget hsource
  refine ⟨G,fun _ _ => rfl,hc,?_,?_⟩
  · exact finiteSupportSchurKernel_memLp volume volume F hc.measurable Spt (tsupport β)
      hS.measurableSet β.hasCompactSupport.measurableSet hS.measure_ne_top
      β.hasCompactSupport.measure_ne_top B hB hbound htarget hsource
  intro u
  let E := finiteChartSchurKernelEntry P.frames (Schur t ht htg) i j
  have hw : (Bop u : ℂ → ℂ) =ᵐ[volume] fun y => (β y : ℂ) * u y := by
    filter_upwards [chartCutoffL2Multiplier_ae_eq β ψ hβ hψ u] with y hy
    rw [hy]
    by_cases hyβ : y ∈ tsupport β
    · rw [hflat y hyβ,Complex.ofReal_one,mul_one]
    · simp only [image_eq_zero_of_notMem_tsupport hyβ,Complex.ofReal_zero,zero_mul]
  have hop : G.operator u = E.operator (Bop u) := by
    apply Lp.ext
    filter_upwards [G.coeFn_toL2 u,E.coeFn_toL2 (Bop u)] with x hg he
    change G.operator u x = ∫ y, G.kernel x y * u y at hg
    change E.operator (Bop u) x = ∫ y, E.kernel x y * Bop u y at he
    rw [hg,he]
    apply integral_congr_ae
    filter_upwards [hw] with y hy
    change (Hk t (i,x) (j,y) * (β y : ℂ)) * u y =
      (Schur t ht htg).kernel (i,x) (j,y) * Bop u y
    rw [complexFibreFrozenCorrectedCountedSchur_kernel,hy,mul_assoc]
  rw [hop]
  symm
  rw [← finiteChartSchurOperator_counted_factorization]
  change finiteChartSchurMatrix (finiteChartSchurKernelEntry P.frames (Schur t ht htg))
    (Pi.single j (Bop u)) i = E.operator (Bop u)
  rw [finiteChartSchurMatrix_apply]
  simp only [Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]
    rfl
  · intro k hk hkj
    simp only [if_neg hkj,map_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

end ArithCoh.Archimedean
