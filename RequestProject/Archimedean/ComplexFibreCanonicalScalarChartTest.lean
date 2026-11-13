module

public import RequestProject.Archimedean.ComplexFibreCanonicalScalarPairing
public import RequestProject.Archimedean.ComplexFibreGlobalChartTests

/-!
# Original global scalar extension of a genuine compact unit-chart test

The actual canonical unit frame has coefficient one. Consequently the existing
original line-valued chart-test extension, transported through the proved scalar
core equivalence, extends the literal scalar test. Its values and physical
compact support are proved, without a supplied extension or gluing assumption.
This is the attachment needed for a smooth chart residual in a Green parametrix.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set TopologicalSpace
open ArithCoh.Curves
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance canonicalScalarChartPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance canonicalScalarChartPointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "e" => complexFibreScalarOpenUnitCoreEquiv C σ hSmooth

/-- A compact scalar test is extended into the unchanged original smooth scalar carrier. -/
def complexFibreCanonicalScalarChartTest (q : ComplexRationalPoint C σ)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q), ℂ)) :
    complexFibreSmoothScalarSubmodule C σ hSmooth :=
  (e).symm (complexFibreGlobalChartTest C σ hSmooth O
    (complexFibreCanonicalUnitFrameChart C σ q) t)

/-- The inverse-chart values are literally the supplied compact scalar test. -/
theorem complexFibreCanonicalScalarChartTest_in_chart
    (q : ComplexRationalPoint C σ)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q), ℂ))
    (z : ℂ) (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q)).target) :
    (complexFibreCanonicalScalarChartTest C σ hSmooth q t).val
      ((complexFibreLineFrameChart C σ hSmooth O
        (complexFibreCanonicalUnitFrameChart C σ q)).symm z) = t z := by
  let j := complexFibreCanonicalUnitFrameChart C σ q
  let s := complexFibreGlobalChartTest C σ hSmooth O j t
  have h := complexFibreScalarOpenUnitCore_coefficient C σ hSmooth
    ((e).symm s) j z hz
  rw [LinearEquiv.apply_symm_apply,
    complexFibreCanonicalUnitCoefficient_unitFrame C σ hSmooth q z hz, one_mul] at h
  have hs : complexFibreOriginalLineCoefficient C σ hSmooth O s j z = t z := by
    rw [complexFibreOriginalLineCoefficient, dif_pos hz]
    exact complexFibreGlobalChartTest_apply_self C σ hSmooth O j t z hz
  exact h.symm.trans hs

/-- The global scalar is zero outside the actual inverse-chart compact support. -/
theorem complexFibreCanonicalScalarChartTest_zero_off_compact
    (q : ComplexRationalPoint C σ)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q), ℂ))
    (p : ComplexRationalPoint C σ)
    (hp : p ∉ complexFibreGlobalChartTestCompact C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q) t) :
    (complexFibreCanonicalScalarChartTest C σ hSmooth q t).val p = 0 := by
  let j := complexFibreCanonicalUnitFrameChart C σ q
  let i := complexFibreCanonicalUnitFrameChart C σ p
  let φ := complexFibreLineFrameChart C σ hSmooth O i
  let s := complexFibreGlobalChartTest C σ hSmooth O j t
  have hip : p ∈ φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  have h := complexFibreScalarOpenUnitCore_coefficient C σ hSmooth
    ((e).symm s) i (φ p) (φ.map_source hip)
  rw [LinearEquiv.apply_symm_apply,
    complexFibreCanonicalUnitCoefficient_unitFrame C σ hSmooth p (φ p)
      (φ.map_source hip), one_mul, φ.left_inv hip] at h
  have hs : complexFibreOriginalLineCoefficient C σ hSmooth O s i (φ p) = 0 := by
    rw [complexFibreOriginalLineCoefficient, dif_pos (φ.map_source hip)]
    apply complexFibreGlobalChartTest_zero_off_compact C σ hSmooth O j t i
    change φ.symm (φ p) ∉ complexFibreGlobalChartTestCompact C σ hSmooth O j t
    rw [φ.left_inv hip]
    exact hp
  exact h.symm.trans hs

/-- Support control is in the original geometric point carrier. -/
theorem complexFibreCanonicalScalarChartTest_tsupport_subset
    (q : ComplexRationalPoint C σ)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q), ℂ)) :
    tsupport (complexFibreCanonicalScalarChartTest C σ hSmooth q t).val ⊆
      complexFibreGlobalChartTestCompact C σ hSmooth O
        (complexFibreCanonicalUnitFrameChart C σ q) t := by
  apply closure_minimal _
    (complexFibreGlobalChartTestCompact_isCompact C σ hSmooth O _ t).isClosed
  intro p hp
  by_contra hn
  exact (Function.mem_support.mp hp)
    (complexFibreCanonicalScalarChartTest_zero_off_compact C σ hSmooth q t p hn)

/-- In particular the extended scalar is supported inside the selected original chart. -/
theorem complexFibreCanonicalScalarChartTest_tsupport_subset_source
    (q : ComplexRationalPoint C σ)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q), ℂ)) :
    tsupport (complexFibreCanonicalScalarChartTest C σ hSmooth q t).val ⊆
      (complexFibreLineFrameChart C σ hSmooth O
        (complexFibreCanonicalUnitFrameChart C σ q)).source :=
  (complexFibreCanonicalScalarChartTest_tsupport_subset C σ hSmooth q t).trans
    (complexFibreGlobalChartTestCompact_subset C σ hSmooth O _ t)

end ArithCoh.Archimedean
