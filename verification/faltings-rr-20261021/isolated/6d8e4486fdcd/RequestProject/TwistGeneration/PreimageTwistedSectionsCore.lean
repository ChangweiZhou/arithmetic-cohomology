module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.TwistGeneration.PreimageChartCocycleCore
public import RequestProject.TwistGeneration.TwistedModuleCore


/-! Compatible coefficients of the genuine pushforward give an actual section
on the source scheme. The specified chart coordinate is retained literally. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.Geom
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type u}
  (U : ι → Y.Opens) (g : ChartCocycle U) (L : X.Modules)
  (t : ∀ i, Γ((Scheme.Modules.pushforward f).obj L, U i))
  (ht : ∀ i j,
    moduleRes ((Scheme.Modules.pushforward f).obj L) inf_le_left (t i) =
      g.transition i j •
        moduleRes ((Scheme.Modules.pushforward f).obj L) inf_le_right (t j))

include ht in
lemma pushforwardCoefficients_preimage_compatible (i j : ι) :
    moduleRes L inf_le_left (t i) =
      (g.comap f).transition i j • moduleRes L inf_le_right (t j) := by
  have hh := congrArg
    (moduleRes L (show (f ⁻¹ᵁ U i) ⊓ (f ⁻¹ᵁ U j) ≤ f ⁻¹ᵁ (U i ⊓ U j)
      from le_rfl)) (ht i j)
  change moduleRes L _ (moduleRes L _ (t i) : Γ(L, f ⁻¹ᵁ (U i ⊓ U j))) =
    moduleRes L _ ((f.app (U i ⊓ U j)) (g.transition i j) •
      (moduleRes L _ (t j) : Γ(L, f ⁻¹ᵁ (U i ⊓ U j)))) at hh
  simpa only [moduleRes_comp, moduleRes_smul, ChartCocycle.comap,
    Scheme.Hom.appLE, CommRingCat.comp_apply] using hh

/-- An actual global section of the source line twisted by the inverse-image cocycle. -/
def preimageTwistedGlobalOfCompatible :
    Γ(moduleChartModule (fun i => f ⁻¹ᵁ U i) (g.comap f) L, ⊤) :=
  moduleChartGlobalOfCompatible (fun i => f ⁻¹ᵁ U i) (g.comap f) L t
    (pushforwardCoefficients_preimage_compatible f U g L t ht)

@[simp] lemma preimageTwistedGlobalOfCompatible_coordinate (i : ι) :
    moduleChartSections (g.comap f) L i le_rfl
      (moduleRes (moduleChartModule (fun i => f ⁻¹ᵁ U i) (g.comap f) L)
        (le_top : f ⁻¹ᵁ U i ≤ ⊤)
        (preimageTwistedGlobalOfCompatible f U g L t ht)) = t i :=
  moduleChartGlobalOfCompatible_coordinate (fun i => f ⁻¹ᵁ U i)
    (g.comap f) L t (pushforwardCoefficients_preimage_compatible f U g L t ht) i

/-- The original nonzero anchor cannot vanish in the constructed global section. -/
lemma preimageTwistedGlobalOfCompatible_ne_zero (i : ι) (hi : t i ≠ 0) :
    preimageTwistedGlobalOfCompatible f U g L t ht ≠ 0 := by
  intro hz
  have h := preimageTwistedGlobalOfCompatible_coordinate f U g L t ht i
  rw [hz, map_zero, map_zero] at h
  exact hi h.symm

end ArithCoh.Geom
