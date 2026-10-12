module

public import RequestProject.Archimedean.ComplexFibreScalarClosedGraph
public import RequestProject.Archimedean.ComplexFibreSmoothScalarRealEnergy
public import RequestProject.Archimedean.ComplexFibreSmoothScalarCircleTraceContinuity

set_option autoImplicit false

/-!
# Dense original smooth scalar core of the genuine closed Dolbeault graph

The original scalar closed graph was *independently* defined as the closure
of its literal smooth input/dbar pairs. This file exposes that core as a
complex-linear map, proves dense range in the genuine closed scalar graph,
and identifies its graph norm with original scalar L² plus the original
integrated scalar dbar energy. No Sobolev trace theorem or DtN input occurs.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance scalarGraphSmoothCoreTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The exact original smooth scalar pair, with both coordinates in the
existing genuine closed scalar graph, as a complex-linear map. -/
def complexFibreScalarSmoothGraphCore
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)) :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℂ] (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  (complexFibreScalarGraphCoordinates C σ hSmooth P A).codRestrict (complexFibreScalarClosedGraph C σ hSmooth P A) (by
    intro f
    exact (LinearMap.range (complexFibreScalarGraphCoordinates
      C σ hSmooth P A)).le_topologicalClosure
        (LinearMap.mem_range_self _ f))

/-- The scalar smooth graph core is dense in the *entire actual*
completed scalar Dolbeault graph, not merely in an auxiliary closure. -/
theorem complexFibreScalarSmoothGraphCore_denseRange
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)) :
    DenseRange (complexFibreScalarSmoothGraphCore C σ hSmooth P A) := by
  rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
  change closure (Set.range (complexFibreScalarGraphCoordinates C σ hSmooth P A)) ⊆
    closure (Set.range (complexFibreScalarGraphCoordinates C σ hSmooth P A))
  exact subset_rfl

/-- The first coordinate is precisely the original scalar-area L² class. -/
theorem complexFibreScalarSmoothGraphCore_input
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (WithLp.fstL 2 ℂ
      (Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A))
      (ComplexFibreScalarFormL2 C σ hSmooth P))
      (complexFibreScalarSmoothGraphCore C σ hSmooth P A f).val =
        complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f := rfl

/-- Its second coordinate is the exact actual smooth scalar dbar class. -/
theorem complexFibreScalarSmoothGraphCore_derivative
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (WithLp.sndL 2 ℂ
      (Lp ℂ 2 (complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A))
      (ComplexFibreScalarFormL2 C σ hSmooth P))
      (complexFibreScalarSmoothGraphCore C σ hSmooth P A f).val =
        complexFibreSmoothScalarFormToL2 C σ hSmooth P
          (complexFibreGlobalScalarDbar C σ hSmooth f) := rfl

/-- The actual independently defined scalar dbar energy is the squared
norm of its original scalar-form completion image. -/
theorem complexFibreScalarSmoothFormDbar_norm_sq
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖complexFibreSmoothScalarFormToL2 C σ hSmooth P
      (complexFibreGlobalScalarDbar C σ hSmooth f)‖ ^ 2 =
        complexFibreScalarDbarEnergy C σ hSmooth P f := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),
    complexFibreSmoothScalarFormToL2_inner,
    complexFibreIntegratedScalarFormPairing_dbar_self]
  rfl

/-- Exact Hilbert graph norm identity on the original smooth scalar core.
This is the missing normalization for extending genuine circle estimates
along graph completion. -/
theorem complexFibreScalarSmoothGraphCore_norm_sq
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ ^ 2 =
      ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ ^ 2 +
        complexFibreScalarDbarEnergy C σ hSmooth P f := by
  calc
    ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ ^ 2 =
        ‖complexFibreScalarGraphCoordinates C σ hSmooth P A f‖ ^ 2 := rfl
    _ = ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ ^ 2 +
        ‖complexFibreSmoothScalarFormToL2 C σ hSmooth P
          (complexFibreGlobalScalarDbar C σ hSmooth f)‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 _
    _ = _ := by
      rw [complexFibreScalarSmoothFormDbar_norm_sq C σ hSmooth P f]

/-- The derivative seminorm is bounded by the actual full graph norm on
every smooth scalar, with no extra compactness or elliptic hypothesis. -/
theorem complexFibreScalarSmoothFormDbar_norm_le_graph
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖complexFibreSmoothScalarFormToL2 C σ hSmooth P
      (complexFibreGlobalScalarDbar C σ hSmooth f)‖ ≤
        ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ := by
  have h := complexFibreScalarSmoothGraphCore_norm_sq C σ hSmooth P A f
  rw [← complexFibreScalarSmoothFormDbar_norm_sq C σ hSmooth P f] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    nlinarith [sq_nonneg ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖])

end ArithCoh.Archimedean
end
