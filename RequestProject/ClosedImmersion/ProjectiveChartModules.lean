module

public import RequestProject.ClosedImmersion.ChartModules
public import RequestProject.Round4E.ProjectiveCurve
public import Mathlib.AlgebraicGeometry.Noetherian

/-! Actual finite-presentation modules on the canonical standard projective charts. -/

@[expose] public section
set_option synthInstance.maxHeartbeats 2000
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)

/-- The already constructed projective space is locally Noetherian over a Noetherian base. -/
theorem projectiveSpace_isLocallyNoetherian [IsNoetherianRing R] :
    IsLocallyNoetherian (space R N) := by
  haveI := structureMap_isProper R N
  exact LocallyOfFiniteType.isLocallyNoetherian (structureMap R N)

variable {R N} {X : Scheme} (i : X ⟶ space R N) [IsClosedImmersion i]
  (L : X.Modules)

/-- The actual module on the canonical standard affine coordinate chart. -/
def standardChartModule (j : Fin (N + 1)) :
    ModuleCat Γ(space R N, standardOpen R N j) :=
  affineChartModule i L (standardOpen R N j) (standardOpen_isAffine R N j)

/-- The actual standard-chart module is finite, without a Noetherian hypothesis. -/
theorem standardChartModule_finite [X.IsSeparated]
    {𝔘 : FiniteAffineCover X} (A : LineBundleAtlas L 𝔘) (j : Fin (N + 1)) :
    Module.Finite Γ(space R N, standardOpen R N j) (standardChartModule i L j) :=
  affineChartModule_finite i L _ _ A

/-- CI7 on each actual standard chart, from genuine local frames and Noetherian geometry. -/
theorem standardChartModule_finitePresentation [IsNoetherianRing R] [X.IsSeparated]
    {𝔘 : FiniteAffineCover X} (A : LineBundleAtlas L 𝔘) (j : Fin (N + 1)) :
    Module.FinitePresentation Γ(space R N, standardOpen R N j) (standardChartModule i L j) := by
  haveI := projectiveSpace_isLocallyNoetherian R N
  haveI : IsNoetherianRing Γ(space R N, standardOpen R N j) :=
    IsLocallyNoetherian.component_noetherian
      ⟨standardOpen R N j, standardOpen_isAffine R N j⟩
  exact affineChartModule_finitePresentation i L _ _ A

end ArithCoh.ClosedImmersion
