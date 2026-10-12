module

public import RequestProject.Archimedean.ComplexFibreScalarCompletedTraceDifference
public import RequestProject.Archimedean.ComplexFibreScalarDirichletVariation

set_option autoImplicit false

/-!
# Genuine completed circle trace differences on the original unit-line graph

The scalar closed graph and the original integrated unit-line graph were
constructed independently and proved isometrically equivalent. We restrict
that *proved* scalar/unit product isometry to the actual graph submodules
and transport the already constructed real trace-difference operator.
No metric/PDE compatibility is postulated; it is inherited from the
established equality of the original closed graphs.

This supplies the exact bounded two-circle trace-difference operator on
the same Hilbert graph in which the actual Dirichlet minimizers live.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance integratedRealTraceDifferenceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ


local instance integratedTraceLineSourceRealModule
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : Module ℝ (ComplexFibreLineEnergySection C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  Submodule.module' (S := ℝ) (complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) ⊤)
local instance integratedTraceLineSourceRealSMul
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : SMul ℝ (ComplexFibreLineEnergySection C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  (integratedTraceLineSourceRealModule C σ hSmooth P A).toSMul
local instance integratedTraceLineSourceRealTower
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : IsScalarTower ℝ ℂ (ComplexFibreLineEnergySection C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  Submodule.isScalarTower (S := ℝ) (complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) ⊤)
local instance integratedTraceLineSourceRealNormed
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : NormedSpace ℝ (ComplexFibreLineEnergySection C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexFibreLineEnergySection C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth))
local instance integratedTraceLineCompletionTower
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : IsScalarTower ℝ ℂ (ComplexFibreLineL2 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  UniformSpace.Completion.instIsScalarTower ℝ ℂ
    (ComplexFibreLineEnergySection C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth))

local instance integratedTraceFormFamilyTower : IsScalarTower ℝ ℂ
    (ComplexFibreLineTargetFormFamily C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)) := ⟨by
  intro r c v
  funext i z
  apply ContinuousLinearMap.ext
  intro w
  exact smul_assoc r c (v i z w)⟩

local instance integratedTraceFormSourceRealModule
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
 : Module ℝ (ComplexFibreLineOneL2PreHilbert C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  Submodule.module' (S := ℝ) (complexFibreSmoothLineOneSubmodule C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
local instance integratedTraceFormSourceRealSMul
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
 : SMul ℝ (ComplexFibreLineOneL2PreHilbert C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  (integratedTraceFormSourceRealModule C σ hSmooth P).toSMul
local instance integratedTraceFormSourceRealTower
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
 : IsScalarTower ℝ ℂ (ComplexFibreLineOneL2PreHilbert C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
by
  letI : IsScalarTower ℝ ℂ
      (ComplexFibreLineTargetFormFamily C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)) := ⟨by
    intro r c v
    funext i z
    apply ContinuousLinearMap.ext
    intro w
    exact smul_assoc r c (v i z w)⟩
  exact Submodule.isScalarTower (S := ℝ)
    (complexFibreSmoothLineOneSubmodule C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
local instance integratedTraceFormSourceRealNormed
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
 : NormedSpace ℝ (ComplexFibreLineOneL2PreHilbert C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  NormedSpace.restrictScalars ℝ ℂ (ComplexFibreLineOneL2PreHilbert C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreCanonicalUnitMetric C σ hSmooth))
local instance integratedTraceFormCompletionTower
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
 : IsScalarTower ℝ ℂ (ComplexFibreFormL2 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  UniformSpace.Completion.instIsScalarTower ℝ ℂ
    (ComplexFibreLineOneL2PreHilbert C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreCanonicalUnitMetric C σ hSmooth))

local instance integratedRealTraceAmbientComplexNormed
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : NormedSpace ℂ (ComplexFibreIntegratedGraphAmbient C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  inferInstanceAs (NormedSpace ℂ (WithLp 2 (ComplexFibreLineL2 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth) × ComplexFibreFormL2 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreCanonicalUnitMetric C σ hSmooth))))
local instance integratedRealTraceAmbientBoundedSMul
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : IsBoundedSMul ℂ (ComplexFibreIntegratedGraphAmbient C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  IsBoundedSMul.of_norm_smul_le
    (NormedSpace.norm_smul_le (𝕜 := ℂ) (E := (ComplexFibreIntegratedGraphAmbient C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth))))
local instance integratedRealTraceAmbientContinuousSMul
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : ContinuousSMul ℂ (ComplexFibreIntegratedGraphAmbient C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  IsBoundedSMul.continuousSMul

local instance integratedRealTraceAmbientRealModule
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : Module ℝ (ComplexFibreIntegratedGraphAmbient C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  inferInstanceAs (Module ℝ (WithLp 2 (ComplexFibreLineL2 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth) × ComplexFibreFormL2 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreCanonicalUnitMetric C σ hSmooth))))
local instance integratedRealTraceAmbientRealSMul
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : SMul ℝ (ComplexFibreIntegratedGraphAmbient C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  (integratedRealTraceAmbientRealModule C σ hSmooth P A).toSMul
local instance integratedRealTraceAmbientRealTower
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : IsScalarTower ℝ ℂ (ComplexFibreIntegratedGraphAmbient C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
by
  letI : IsScalarTower ℝ ℂ (ComplexFibreLineL2 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth) × ComplexFibreFormL2 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreCanonicalUnitMetric C σ hSmooth)) := ⟨by
    intro r c v
    exact Prod.ext (smul_assoc r c v.1) (smul_assoc r c v.2)⟩
  exact WithLp.instIsScalarTower (K := ℝ) (V := (ComplexFibreLineL2 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth) × ComplexFibreFormL2 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreCanonicalUnitMetric C σ hSmooth))) 2 ℂ
local instance integratedRealTraceAmbientRealNormed
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : NormedSpace ℝ (ComplexFibreIntegratedGraphAmbient C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  inferInstanceAs (NormedSpace ℝ (WithLp 2 (ComplexFibreLineL2 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth) × ComplexFibreFormL2 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P (complexFibreCanonicalUnitMetric C σ hSmooth))))

local instance integratedRealTraceDifferenceGraphNormed
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : NormedSpace ℂ (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  Submodule.normedSpace (𝕜 := ℂ) (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth))
local instance integratedRealTraceDifferenceScalarNormed
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : NormedSpace ℂ (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  Submodule.normedSpace (𝕜 := ℂ) (complexFibreScalarClosedGraph C σ hSmooth P A)

local instance integratedRealTraceDifferenceGraphRealModule
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : Module ℝ (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  Submodule.module' (S := ℝ) (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth))
local instance integratedRealTraceDifferenceGraphRealSMul
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : SMul ℝ (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  (integratedRealTraceDifferenceGraphRealModule C σ hSmooth P A).toSMul
local instance integratedRealTraceDifferenceGraphRealTower
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : IsScalarTower ℝ ℂ (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  Submodule.isScalarTower (S := ℝ) (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth))
local instance integratedRealTraceAmbientRealSelfTower
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : IsScalarTower ℝ ℝ (ComplexFibreIntegratedGraphAmbient C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  IsScalarTower.left ℝ

local instance integratedRealTraceDifferenceGraphRealNormed
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : NormedSpace ℝ (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) :=
  Submodule.normedSpace (𝕜 := ℝ) ((complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)).restrictScalars ℝ)

local instance integratedRealTraceDifferenceScalarRealModule
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : Module ℝ (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  Submodule.module' (S := ℝ) (complexFibreScalarClosedGraph C σ hSmooth P A)
local instance integratedRealTraceDifferenceScalarRealSMul
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : SMul ℝ (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  (integratedRealTraceDifferenceScalarRealModule C σ hSmooth P A).toSMul
local instance integratedRealTraceDifferenceScalarRealTower
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : IsScalarTower ℝ ℂ (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  Submodule.isScalarTower (S := ℝ) (complexFibreScalarClosedGraph C σ hSmooth P A)
local instance integratedRealTraceDifferenceScalarRealNormed
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : NormedSpace ℝ (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  Submodule.normedSpace (𝕜 := ℝ) ((complexFibreScalarClosedGraph C σ hSmooth P A).restrictScalars ℝ)

/-- Exact canonical unit-to-scalar graph map. Its image lies in the
independently closed scalar graph because the earlier source proved equality
of the two original closed graphs under the true coefficient isometry. -/
theorem complexFibreUnitGraph_inverse_mem_scalarGraph
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (g : (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth))) :
    (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm g.val ∈
      complexFibreScalarClosedGraph C σ hSmooth P A := by
  apply (complexFibreScalarUnitGraphAmbientEquiv_mem_iff C σ hSmooth P A
    ((complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm g.val)).mp
  simpa only [LinearIsometryEquiv.apply_symm_apply] using g.property

def complexFibreUnitGraphToScalarGraph
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) →L[ℂ] (complexFibreScalarClosedGraph C σ hSmooth P A) :=
  { toFun := fun g => ⟨(complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm g.val, complexFibreUnitGraph_inverse_mem_scalarGraph C σ hSmooth P A g⟩
    map_add' := fun g h => Subtype.ext
      ((complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm.map_add g.val h.val)
    map_smul' := fun c g => Subtype.ext
      ((complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm.map_smul c g.val)
    cont := by
      have hc : Continuous (fun g : (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) =>
          (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm g.val) :=
        (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm.continuous.comp
          continuous_subtype_val
      exact hc.subtype_mk (fun g => complexFibreUnitGraph_inverse_mem_scalarGraph C σ hSmooth P A g) }

/-- The transport is isometric because it is literally the restriction
of the previously constructed product isometry, not an invented graph norm. -/
theorem complexFibreUnitGraphToScalarGraph_norm
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (g : (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth))) :
    ‖complexFibreUnitGraphToScalarGraph C σ hSmooth P A g‖ = ‖g‖ := by
  change ‖(complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm g.val‖ = ‖g.val‖
  exact (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm.norm_map g.val

/-- Compatibility on every original smooth scalar, identifying exactly
the two previously constructed literal smooth graph embeddings. -/
theorem complexFibreUnitGraphToScalarGraph_ofSmooth
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreUnitGraphToScalarGraph C σ hSmooth P A
      (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f) =
        complexFibreScalarSmoothGraphCore C σ hSmooth P A f := by
  apply Subtype.ext
  apply (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).injective
  change (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A)
      ((complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm
        (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)
          ((complexFibreScalarUnitEnergyCoreEquiv C σ hSmooth P A) f))) =
    (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A)
      (complexFibreScalarGraphCoordinates C σ hSmooth P A f)
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (complexFibreScalarUnitGraphAmbientEquiv_ofSmooth C σ hSmooth P A f).symm

/-- The canonical two-radius real trace-difference operator on the
*original completed integrated unit-line graph* used by the genuine
Dirichlet minimizers. Real-linearity is essential here. -/
def complexFibreIntegratedRealCircleTraceDifference
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
    (a : ℝ) : (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth)) →L[ℝ] WentworthCircle.H :=
  (complexFibreScalarCompletedRealCircleTraceDifference
    C σ hSmooth P A j b hBj a).comp
      ((complexFibreUnitGraphToScalarGraph C σ hSmooth P A).restrictScalars ℝ)

/-- On the original smooth core, the transported completed operator
equals the literal difference of the two genuine geometric circle traces. -/
theorem complexFibreIntegratedRealCircleTraceDifference_ofSmooth
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreIntegratedRealCircleTraceDifference
        C σ hSmooth P A j b hBj a
        (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f) =
      complexFibreSmoothScalarRealCircleTraceDifference
        C σ hSmooth j b hBj a f := by
  change complexFibreScalarCompletedRealCircleTraceDifference
    C σ hSmooth P A j b hBj a
    (complexFibreUnitGraphToScalarGraph C σ hSmooth P A
      (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)) = _
  rw [complexFibreUnitGraphToScalarGraph_ofSmooth]
  exact complexFibreScalarCompletedRealCircleTraceDifference_ofSmooth
    C σ hSmooth P A j a b hab hBj f

/-- The uniform O(sqrt(b-a)) trace-difference estimate applies to every
point of the actual completed graph with no supplied boundary trace. -/
theorem complexFibreIntegratedRealCircleTraceDifference_norm_le
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
    (g : (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth))) :
    ‖complexFibreIntegratedRealCircleTraceDifference
        C σ hSmooth P A j b hBj a g‖ ≤
      complexFibreRealCircleTraceDifferenceConstant a b * ‖g‖ := by
  have h := complexFibreScalarCompletedRealCircleTraceDifference_norm_le
    C σ hSmooth P A j a b hab hBj
    (complexFibreUnitGraphToScalarGraph C σ hSmooth P A g)
  change ‖complexFibreScalarCompletedRealCircleTraceDifference
    C σ hSmooth P A j b hBj a
      (complexFibreUnitGraphToScalarGraph C σ hSmooth P A g)‖ ≤ _
  rw [complexFibreUnitGraphToScalarGraph_norm] at h
  exact h

/-- Strong continuity of two-radius geometric trace differences for every
actual completed Dirichlet graph input as the inner circle approaches the
fixed outer circle. This does not assume a single-circle trace exists. -/
theorem complexFibreIntegratedRealCircleTraceDifference_tendsto_zero
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
    (g : (complexFibreIntegratedGlobalGraph C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A (complexFibreCanonicalUnitMetric C σ hSmooth))) :
    Tendsto (fun a : ℝ =>
      complexFibreIntegratedRealCircleTraceDifference
        C σ hSmooth P A j b hBj a g) (𝓝[<] b) (𝓝 0) :=
  complexFibreScalarCompletedRealCircleTraceDifference_tendsto_zero
    C σ hSmooth P A j b hBj
      (complexFibreUnitGraphToScalarGraph C σ hSmooth P A g)

end ArithCoh.Archimedean
end
