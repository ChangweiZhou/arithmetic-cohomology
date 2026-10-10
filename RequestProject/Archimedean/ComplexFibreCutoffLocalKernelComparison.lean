module

public import RequestProject.Archimedean.ComplexFibreCutoffLocalColumnComparison
public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectHeatIntegral
public import RequestProject.Archimedean.ComplexFibreReceivedLocalCorrectedRegularity
public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectConvolutionContinuity
public import RequestProject.Archimedean.ComplexFibreCutoffLocalKernelEntry
public import RequestProject.Archimedean.ChartCompactKernelColumnEquality

/-! The actual local/global operator identity determines the literal
source-localized kernels at every point. The proof first identifies the
Bochner column operators, then uses joint L2 kernel uniqueness and spatial
continuity. No almost-everywhere equality is restricted to the diagonal. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

private theorem counted_slice_column_ae
    {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (u : Lp ℂ 2 (finiteChartPlaneMeasure I)) (k : I × ℂ → ℂ)
    (hu : (u : I × ℂ → ℂ) =ᵐ[finiteChartPlaneMeasure I] k) (i : I) :
    (finiteChartPlaneL2SliceCLM I i u : ℂ → ℂ) =ᵐ[volume] fun x => k (i,x) :=
  (finiteChartPlaneL2Slice_ae I u i).trans
    (Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod hu) i)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance cutoffLocalKernelComparisonPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (β : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hβ : ∀ z, ‖β z‖ ≤ 1)

local instance cutoffLocalKernelComparisonIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance cutoffLocalKernelComparisonIndexDecidable : DecidableEq P.frames := Classical.decEq _
local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Z" => P.frames × ℂ
local notation "μ₀" => finiteChartPlaneMeasure P.frames
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "Co" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "UC" => ContinuousLinearMap.comp (finiteChartPlaneL2FromArray P.frames)
  (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H)
local notation "R" => complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H
local notation "Hk" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "Schur" => complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H
local notation "τg" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "τl" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "ζ" => complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j
local notation "ψg" => complexFibrePartitionTargetCutoff C σ hSmooth L P j
local notation "Kr" => complexFibreReceivedLocalCorrectedKernel C σ hSmooth L P A H j ψ
local notation "Kcol" => complexFibreReceivedLocalCorrectedColumn C σ hSmooth L P A H j ψ hψ
local notation "Fcol" => chartHeatLocalDefectColumnTotal (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ
local notation "Fk" => complexFibreReceivedLocalDefectKernel C σ hSmooth L P A H j ψ
local notation "Spt" => complexFibreFrozenResidualPlaneSupport C σ hSmooth L P
local notation "Bop" => chartCutoffL2Multiplier β ψ hβ hψ

local instance cutoffLocalKernelComparisonReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X

include hβ in
theorem exists_complexFibreCutoffLocalKernelComparison
    (hψsupport : tsupport ψ ⊆ tsupport ψg)
    (hglobal : ∀ y ∈ tsupport β, ψg y = 1)
    {d : ℝ} (hd : 0 < d) (hflat : ∀ y ∈ tsupport β, ∀ z ∈ ball y d, ψ z = 1) :
    ∃ T > 0, T ≤ τl ∧ ∀ t > 0, t ≤ T → t ≤ τg → ∀ (i : P.frames) (x y : ℂ),
      Kr t (i,x) y * (β y : ℂ) = Hk t (i,x) (j,y) * (β y : ℂ) +
        ∫ s in Ioo 0 t, ∫ z, Hk (t-s) (i,x) z * (Fk s z y * (β y : ℂ)) ∂μ₀ := by
  classical
  obtain ⟨Tc,hTc,hTcl,hcmp⟩ := exists_complexFibreCutoffLocalColumnComparison
    C σ hSmooth L P A H j ψ hψ β hβ hψsupport hglobal hd hflat
  obtain ⟨Ti,hTi,hTil,hint⟩ := exists_complexFibreReceivedLocalDefectHeatIntegral_ae
    C σ hSmooth L P A H j ψ hψ β hβ hd hflat
  obtain ⟨Ts,hTs,hTs1,hcont⟩ := exists_complexFibreReceivedLocalDefect_convolution_continuous
    C σ hSmooth L P A H j ψ hψ β hβ hd hflat
  obtain ⟨Tf,hTf,hTfl,hfub⟩ := exists_complexFibreReceivedLocalDefectHeatFubini
    C σ hSmooth L P A H j ψ hψ hd
  let T := min Tc (min Ti (min Ts Tf))
  have hT : 0 < T := lt_min hTc (lt_min hTi (lt_min hTs hTf))
  have hTle : T ≤ τl := (min_le_left _ _).trans hTcl
  refine ⟨T,hT,hTle,?_⟩
  intro t ht htT htg i
  have htc : t ≤ Tc := htT.trans (min_le_left _ _)
  have hti : t ≤ Ti := htT.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hts : t ≤ Ts := htT.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htf : t ≤ Tf := htT.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htl : t ≤ τl := htT.trans hTle
  have hlocal : ∀ y ∈ tsupport β, ψ y = 1 := fun y hy => hflat y hy y (mem_ball_self hd)
  let E₀ := finiteChartPlaneL2SliceCLM P.frames i
  let J : ℂ → X := fun y => ∫ s in Ioo 0 t, (β y : ℂ) • Heat (t-s) (R (Fcol s y))
  let K₀ : ℂ → ℂ → ℂ := fun x y => Kr t (i,x) y * (β y : ℂ)
  let F₀ : ℂ → ℂ → ℂ := fun x y =>
    ∫ s in Ioo 0 t, ∫ z, Hk (t-s) (i,x) z * (Fk s z y * (β y : ℂ)) ∂μ₀
  let kc : ℂ → ChartL2 := fun y => E₀ ((β y : ℂ) • Kcol t ht htl y)
  let fc : ℂ → ChartL2 := fun y => E₀ (UC (J y))
  let S := Spt ∪ complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ
  have hS : IsCompact S := (complexFibreFrozenResidualPlaneSupport_isCompact C σ hSmooth L P).union
    (complexFibreReceivingOverlapCompact_isCompact C σ hSmooth L P i j ζ)
  have hKc : Continuous (Function.uncurry K₀) :=
    (continuous_complexFibreReceivedLocalCorrectedKernel_entry C σ hSmooth L P A H j ψ hψ i ht htl).mul
      (Complex.continuous_ofReal.comp (β.contDiff.continuous.comp continuous_snd))
  have hFc : Continuous (Function.uncurry F₀) := hcont t ht hts htl htg i
  have hKt : ∀ x y, x ∉ S → K₀ x y = 0 := by
    intro x y hx
    have hx' : x ∉ complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ :=
      fun h => hx (Or.inr h)
    simp only [K₀,complexFibreReceivedLocalCorrectedKernel_target_zero
      C σ hSmooth L P A H j ψ i t y hx',zero_mul]
  have hKs : ∀ x y, y ∉ tsupport β → K₀ x y = 0 := by
    intro x y hy
    simp only [K₀,image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,mul_zero]
  have hFt : ∀ x y, x ∉ S → F₀ x y = 0 := by
    intro x y hx
    have hx' : x ∉ Spt := fun h => hx (Or.inl h)
    have hz : ∀ (s : ℝ) (z : Z), Hk (t-s) (i,x) z = 0 := fun s z =>
      complexFibreFrozenCorrectedCountedKernel_target_zero_of_notMem_planeSupport
        C σ hSmooth L P A H i z.1 (t-s) hx' z.2
    simp only [F₀,hz,zero_mul,integral_zero]
  have hFs : ∀ x y, y ∉ tsupport β → F₀ x y = 0 := by
    intro x y hy
    simp only [F₀,image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,mul_zero,integral_zero]
  have hkcol : ∀ y, (kc y : ℂ → ℂ) =ᵐ[volume] fun x => K₀ x y := by
    intro y
    have hwhole : (((β y : ℂ) • Kcol t ht htl y : Lp ℂ 2 μ₀) : Z → ℂ) =ᵐ[μ₀]
        fun z => Kr t z y * (β y : ℂ) := by
      filter_upwards [complexFibreReceivedLocalCorrectedColumn_ae_eq
        C σ hSmooth L P A H j ψ hψ t ht htl y,Lp.coeFn_smul (β y : ℂ) (Kcol t ht htl y)]
        with x hx hsm
      rw [hsm,Pi.smul_apply,smul_eq_mul,hx,mul_comm]
    exact counted_slice_column_ae ((β y : ℂ) • Kcol t ht htl y)
      (fun z : Z => Kr t z y * (β y : ℂ)) hwhole i
  have hfcol : ∀ y, (fc y : ℂ → ℂ) =ᵐ[volume] fun x => F₀ x y := by
    intro y
    exact counted_slice_column_ae _ _ (hint t ht hti htg y) i
  obtain ⟨G,hGk,hGc,hGLp,hGop⟩ := exists_complexFibreCutoffLocalGlobalKernelEntry
    C σ hSmooth L P A H i j ψ β hψ hβ hlocal ht htg
  have heq (u : ChartL2) : (∫ y : ℂ, u y • kc y) = G.operator u + ∫ y : ℂ, u y • fc y := by
    have hw : (Bop u : ℂ → ℂ) =ᵐ[volume] fun y => (β y : ℂ) * u y := by
      filter_upwards [chartCutoffL2Multiplier_ae_eq β ψ hβ hψ u] with y hy
      rw [hy]
      by_cases hyβ : y ∈ tsupport β
      · rw [hlocal y hyβ,Complex.ofReal_one,mul_one]
      · simp only [image_eq_zero_of_notMem_tsupport hyβ,Complex.ofReal_zero,zero_mul]
    have hws : ∀ᵐ y ∂volume, y ∉ tsupport β → Bop u y = 0 := by
      filter_upwards [hw] with y hy
      intro hyβ
      rw [hy,image_eq_zero_of_notMem_tsupport hyβ,Complex.ofReal_zero,zero_mul]
    have hki : Integrable (fun y : ℂ => u y • ((β y : ℂ) • Kcol t ht htl y)) := by
      apply (complexFibreReceivedLocalCorrectedColumn_integrable C σ hSmooth L P A H j ψ hψ
        ht htl (Bop u)).congr
      filter_upwards [hw] with y hy
      rw [hy,smul_smul,mul_comm]
    have hj : Integrable (fun y : ℂ => u y • J y) := by
      have hi := (hfub (tsupport β) β.hasCompactSupport hflat (Bop u) hws t ht htf).1.integral_prod_right
      apply hi.congr
      filter_upwards [hw] with y hy
      change (∫ s in Ioo 0 t, Bop u y • Heat (t-s) (R (Fcol s y))) = u y • J y
      rw [integral_smul,hy]
      dsimp only [J]
      rw [integral_smul,smul_smul,mul_comm]
    have hkcomm : (∫ y : ℂ, u y • kc y) =
        E₀ (∫ y : ℂ, u y • ((β y : ℂ) • Kcol t ht htl y)) := by
      calc
        _ = ∫ y : ℂ, E₀ (u y • ((β y : ℂ) • Kcol t ht htl y)) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun y => (map_smul E₀ (u y) _).symm
        _ = _ := E₀.integral_comp_comm hki
    let L₀ := E₀.comp UC
    have hfcomm : (∫ y : ℂ, u y • fc y) = E₀ (UC (∫ y : ℂ, u y • J y)) := by
      calc
        _ = ∫ y : ℂ, L₀ (u y • J y) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun y => (map_smul L₀ (u y) _).symm
        _ = _ := L₀.integral_comp_comm hj
    rw [hkcomm,hfcomm]
    have hc := congrArg E₀ (hcmp t ht htc htg u)
    change E₀ (∫ y : ℂ, u y • ((β y : ℂ) • Kcol t ht htl y)) =
      E₀ ((Schur t ht htg).operator (U (Pi.single j (Bop u))) + UC (∫ y : ℂ, u y • J y)) at hc
    rw [map_add] at hc
    have hg : E₀ ((Schur t ht htg).operator (U (Pi.single j (Bop u)))) = G.operator u :=
      (hGop u).symm
    rw [hg] at hc
    exact hc
  have he := compactKernel_eq_add_of_column_integrals K₀ F₀ S (tsupport β) hS β.hasCompactSupport
    hKc hFc hKt hKs hFt hFs kc fc hkcol hfcol G hGc hGLp heq
  intro x y
  simpa only [hGk] using he x y

end ArithCoh.Archimedean
