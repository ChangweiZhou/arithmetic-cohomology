module

public import RequestProject.Archimedean.ThetaFamily.AbelRealPrimitiveLocal

/-!
# Actual base-path-normalized local Abel lifts

The local lift is the integral of an actual path from the base point to the
chart center, plus the checked primitive increment within the disk. It is
therefore the integral of a genuine path to the variable endpoint. Its
later overlap differences are actual periods, rather than arbitrary
primitive constants.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance abelAnchoredLiftPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The actual inverse-chart point at the center of a subordinate disk. -/
def AbelChartDisk.centerPoint (D : AbelChartDisk C σ hSmooth) : ComplexRationalPoint C σ :=
  (φ D.chart).symm D.center

theorem AbelChartDisk.centerPoint_mem (D : AbelChartDisk C σ hSmooth) :
    D.centerPoint C σ hSmooth ∈ D.domain C σ hSmooth := by
  have ht := D.subordinate (mem_ball_self D.positive)
  refine ⟨(φ D.chart).map_target ht, ?_⟩
  change (φ D.chart) ((φ D.chart).symm D.center) ∈ ball D.center D.radius
  rw [(φ D.chart).right_inv ht]
  exact mem_ball_self D.positive

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- A chosen actual path to the disk center; connectedness is used explicitly. -/
def AbelChartDisk.basePath (p : ComplexRationalPoint C σ) (D : AbelChartDisk C σ hSmooth) :
    Path p (D.centerPoint C σ hSmooth) :=
  letI := connectedComplexFibre_pathConnectedSpace C σ hSmooth
  PathConnectedSpace.somePath p (D.centerPoint C σ hSmooth)

/-- The actual locally defined Abel lift normalized by the center's base path. -/
def anchoredLocalAbelLift (p : ComplexRationalPoint C σ) (D : AbelChartDisk C σ hSmooth)
    (q : D.domain C σ hSmooth) : Forms →ₗ[ℂ] ℂ :=
  abelPathIntegral C σ hSmooth (D.basePath C σ hSmooth p) +
    localAbelChartIncrement C σ hSmooth D.chart D.positive D.subordinate
      (D.centerPoint_mem C σ hSmooth) q.property

/-- Any genuine center-to-endpoint path within the disk computes this lift. -/
theorem anchoredLocalAbelLift_eq_integral (p : ComplexRationalPoint C σ)
    (D : AbelChartDisk C σ hSmooth) (q : D.domain C σ hSmooth)
    (γ : Path (D.centerPoint C σ hSmooth) q.val)
    (hγ : range γ ⊆ D.domain C σ hSmooth) :
    anchoredLocalAbelLift C σ hSmooth p D q =
      abelPathIntegral C σ hSmooth ((D.basePath C σ hSmooth p).trans γ) := by
  rw [abelPathIntegral_trans, abelPathIntegral_eq_chartIncrement C σ hSmooth γ D hγ]
  rfl

/-- A literal path witnessing the normalized local lift's endpoint value. -/
def AbelChartDisk.anchoredPath (p : ComplexRationalPoint C σ) (D : AbelChartDisk C σ hSmooth)
    (q : D.domain C σ hSmooth) : Path p q.val :=
  (D.basePath C σ hSmooth p).trans
    ((D.isPathConnected_domain C σ hSmooth).joinedIn
      (D.centerPoint C σ hSmooth) (D.centerPoint_mem C σ hSmooth) q.val q.property).somePath

theorem anchoredLocalAbelLift_eq_anchoredPath (p : ComplexRationalPoint C σ)
    (D : AbelChartDisk C σ hSmooth) (q : D.domain C σ hSmooth) :
    anchoredLocalAbelLift C σ hSmooth p D q =
      abelPathIntegral C σ hSmooth (D.anchoredPath C σ hSmooth p q) := by
  apply anchoredLocalAbelLift_eq_integral
  rintro _ ⟨t, rfl⟩
  exact ((D.isPathConnected_domain C σ hSmooth).joinedIn
    (D.centerPoint C σ hSmooth) (D.centerPoint_mem C σ hSmooth) q.val q.property).somePath_mem t

end ArithCoh.Archimedean.ThetaFamily
