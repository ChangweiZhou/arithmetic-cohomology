module

public import RequestProject.Archimedean.ComplexFibreCanonicalUnitMetric
public import RequestProject.Archimedean.ComplexFibreArakelovAreaDensityFinite
public import RequestProject.Theta.Core.Sections

/-!
# The frame atlas of a line on `X_σ`, its theta cocycle, and one area density for every line

For a line `L : C.X.Modules` and a finite frame partition `P` of `L` on `X_σ`:

* `xSigmaLineHolAtlas C σ hSmooth L P`: the `FiniteHolAtlas` on the complex points of `X_σ`
  whose charts are the frame charts of `P` (the `L`-analogue of `complexFibrePartitionHolAtlas`,
  which is the case `L = O`);
* `xSigmaLineCocycle C σ hSmooth L P`: the theta package's `LineCocycle` on that atlas whose
  coefficients are the actual algebraic frame transitions of `L`
  (`complexFibreLineFrameCoefficient`), so that `(xSigmaLineCocycle …).h0` is the analytic
  `h⁰(X_σ, L)` and the spin package (`SpinData`, `IsSpinCharacteristic`) applies to `L`;
* `xSigmaAreaToLine C σ hSmooth L A`: an area density `A` of `X_σ` (given on the frame charts
  of `O`) read on the frame charts of `L`. Every frame chart is the restriction of the fixed global
  chart at its center, and so is the canonical unit-frame chart of `O` at that center
  (`complexFibreCanonicalUnitFrameChart`, frame open `⊤`); the weight of the `L`-chart `j` is the
  weight of `A` on the unit chart at `j.center`. The transition law is that of `A` (the two
  transition maps are literally the same function, `xSigmaLineTransition_coe`). This is how one
  conformal metric serves both the `O`- and the `L`-determinant.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance xSigmaLineHolAtlasTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Every frame transition of `L` lies in the holomorphic groupoid. -/
theorem xSigmaLineFrameChart_transition_mem_complexGroupoid
    (i j : ComplexFibreLineFrameChartIndex C σ L) :
    ArithCoh.Jorgenson.Degeneration.Conformal.transition
        (complexFibreLineFrameChart C σ hSmooth L) i j ∈
      ArithCoh.Jorgenson.Degeneration.Plumbing.complexGroupoid := by
  obtain ⟨h1, h2⟩ := complexFibreLineFrameChart_transition_analyticOnNhd_both C σ hSmooth L i j
  apply mem_groupoid_of_pregroupoid.mpr
  refine ⟨?_, ?_⟩
  · simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
      using h1.contDiffOn_of_completeSpace (n := ∞)
  · simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
      using h2.contDiffOn_of_completeSpace (n := ∞)

section Atlas

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

/-- The finite holomorphic atlas of `X_σ` formed by the frame charts of a partition of `L`. -/
def xSigmaLineHolAtlas :
    ArithCoh.Jorgenson.Surface.FiniteHolAtlas (ComplexRationalPoint C σ) where
  ι := P.frames
  fintype := inferInstance
  chart k := complexFibreLineFrameChart C σ hSmooth L k.val
  cover p := by
    obtain ⟨i, hi, hp⟩ := P.cover p
    exact ⟨⟨i, hi⟩, hp⟩
  holo k l := xSigmaLineFrameChart_transition_mem_complexGroupoid C σ hSmooth L k.val l.val

theorem xSigmaLineHolAtlas_chart (k : (xSigmaLineHolAtlas C σ hSmooth L P).ι) :
    (xSigmaLineHolAtlas C σ hSmooth L P).chart k = complexFibreLineFrameChart C σ hSmooth L k.val :=
  rfl

/-- The line cocycle of `L` on its frame atlas: the actual algebraic frame transitions. -/
def xSigmaLineCocycle : ArithCoh.Theta.LineCocycle (xSigmaLineHolAtlas C σ hSmooth L P) where
  coeff k l := complexFibreLineFrameCoefficient C σ hSmooth L k.val l.val
  coeff_zero k l z hz :=
    complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L k.val l.val z hz
  coeff_analytic k l := complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L k.val l.val
  coeff_self k z hz := complexFibreLineFrameCoefficient_self C σ hSmooth L k.val z hz
  coeff_comp k l n z hz hn :=
    complexFibreLineFrameCoefficient_comp_transport C σ hSmooth L k.val l.val n.val z hz hn

theorem xSigmaLineCocycle_coeff (k l : (xSigmaLineHolAtlas C σ hSmooth L P).ι) :
    (xSigmaLineCocycle C σ hSmooth L P).coeff k l =
      complexFibreLineFrameCoefficient C σ hSmooth L k.val l.val := rfl

end Atlas

/-! ### One area density for every line -/

/-- The canonical unit-frame chart of `O` at the center of a frame chart of `L`. -/
abbrev xSigmaUnitChartAt (j : ComplexFibreLineFrameChartIndex C σ L) :
    ComplexFibreLineFrameChartIndex C σ O :=
  complexFibreCanonicalUnitFrameChart C σ j.center

theorem xSigmaLineTarget_subset (j : ComplexFibreLineFrameChartIndex C σ L) :
    (complexFibreLineFrameChart C σ hSmooth L j).target ⊆
      (complexFibreLineFrameChart C σ hSmooth O (xSigmaUnitChartAt C σ L j)).target :=
  fun _ hz => ⟨hz.1, by trivial⟩

theorem xSigmaLineTransition_source_subset (j k : ComplexFibreLineFrameChartIndex C σ L) :
    ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L k)).source ⊆
      ((complexFibreLineFrameChart C σ hSmooth O (xSigmaUnitChartAt C σ L j)).symm.trans
        (complexFibreLineFrameChart C σ hSmooth O (xSigmaUnitChartAt C σ L k))).source :=
  fun _ hz => ⟨⟨hz.1.1, by trivial⟩, ⟨hz.2.1, by trivial⟩⟩

/-- A transition of `L`-frame charts is literally the transition of the unit charts at the same
centers (both are restrictions of the same global charts). -/
theorem xSigmaLineTransition_coe (j k : ComplexFibreLineFrameChartIndex C σ L) :
    (⇑((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L k)) : ℂ → ℂ) =
      ⇑((complexFibreLineFrameChart C σ hSmooth O (xSigmaUnitChartAt C σ L j)).symm.trans
        (complexFibreLineFrameChart C σ hSmooth O (xSigmaUnitChartAt C σ L k))) := rfl

/-- **The area density `A` of `X_σ` read on the frame charts of `L`.** -/
def xSigmaAreaToLine (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) :
    ComplexFibreSmoothAreaDensity C σ hSmooth L where
  weight j := A.weight (xSigmaUnitChartAt C σ L j)
  smooth j := (A.smooth (xSigmaUnitChartAt C σ L j)).mono (xSigmaLineTarget_subset C σ hSmooth L j)
  positive j z hz := A.positive _ z (xSigmaLineTarget_subset C σ hSmooth L j hz)
  transition j k z hz :=
    A.transition (xSigmaUnitChartAt C σ L j) (xSigmaUnitChartAt C σ L k) z
      (xSigmaLineTransition_source_subset C σ hSmooth L j k hz)

theorem xSigmaAreaToLine_weight (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
    (j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    (xSigmaAreaToLine C σ hSmooth L A).weight j z = A.weight (xSigmaUnitChartAt C σ L j) z := rfl

/-- Reading `A` back on the unit line changes nothing on the unit charts. -/
theorem xSigmaAreaToLine_unit (A : ComplexFibreSmoothAreaDensity C σ hSmooth O) (p) (z : ℂ) :
    (xSigmaAreaToLine C σ hSmooth O A).weight (complexFibreCanonicalUnitFrameChart C σ p) z =
      A.weight (complexFibreCanonicalUnitFrameChart C σ p) z := rfl

end ArithCoh.Archimedean
