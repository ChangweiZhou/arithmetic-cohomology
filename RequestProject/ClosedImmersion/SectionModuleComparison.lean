module

public import RequestProject.ClosedImmersion.ChartModules
public import RequestProject.ClosedImmersion.AffineOpenSectionsCore

/-! Linear comparison of the canonical affine chart modules with actual sections.
The coefficient action is the one induced by the structure-sheaf maps. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace ArithCoh.ClosedImmersion
variable {X : Scheme.{u}} (L : X.Modules) (V : X.Opens) (hV : IsAffineOpen V)

/-! The original affine section comparison is re-exported from the narrow core. -/

variable {Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (U : Y.Opens) (hU : IsAffineOpen U)

/-- Raw inverse-image sections with the actual target-coordinate-ring action. -/
def rawChartSectionModule : ModuleCat.{u} Γ(Y, U) :=
  (ModuleCat.restrictScalars (i.app U).hom).obj
    (ModuleCat.of Γ(X, i ⁻¹ᵁ U) Γ(L, i ⁻¹ᵁ U))

/-- The constructed chart module is linearly isomorphic to the raw inverse-image sections. -/
def affineChartModuleSectionsIso :
    affineChartModule i L U hU ≅ rawChartSectionModule L i U :=
  (ModuleCat.restrictScalars (i.app U).hom).mapIso
    (affineOpenSectionsLinearIso L (i ⁻¹ᵁ U) (hU.preimage i))

omit [IsClosedImmersion i] in
/-- The raw section action is literally restriction of scalars along `i.app U`. -/
lemma rawChartSectionModule_smul (r : Γ(Y, U)) (s : rawChartSectionModule L i U) :
    r • s = (i.app U r) • (show Γ(L, i ⁻¹ᵁ U) from s) := rfl

variable [X.IsSeparated] {𝔘 : ArithCoh.Curves.FiniteAffineCover X}

include hU in
/-- Finiteness of raw sections follows from the proved finite chart model. -/
theorem rawChartSectionModule_finite (A : ArithCoh.Curves.LineBundleAtlas L 𝔘) :
    Module.Finite Γ(Y, U) (rawChartSectionModule L i U) := by
  haveI := affineChartModule_finite i L U hU A
  exact Module.Finite.equiv (affineChartModuleSectionsIso L i U hU).toLinearEquiv

include hU in
/-- Raw inverse-image sections are finitely presented over a Noetherian coordinate ring. -/
theorem rawChartSectionModule_finitePresentation [IsNoetherianRing Γ(Y, U)]
    (A : ArithCoh.Curves.LineBundleAtlas L 𝔘) :
    Module.FinitePresentation Γ(Y, U) (rawChartSectionModule L i U) := by
  haveI := rawChartSectionModule_finite L i U hU A
  exact Module.finitePresentation_of_finite Γ(Y, U) _

end ArithCoh.ClosedImmersion
