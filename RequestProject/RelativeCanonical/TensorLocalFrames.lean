module
public import RequestProject.RelativeCanonical.LineRepresentation
public import RequestProject.RelativeCanonical.ChartTensor

/-! Genuine local freeness of the actual sheaf tensor product of two lines. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Curves ArithCoh.Geom
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}

def productChartCocycle (g h : ChartCocycle U) : ChartCocycle U where
  transition i j := g.transition i j * h.transition i j
  identity i W hi := by rw [map_mul, g.identity i W hi, h.identity i W hi, mul_one]
  composition i j k W hi hj hk := by
    simp only [map_mul]
    calc
      _ = (resO (le_inf hi hj) (g.transition i j) * resO (le_inf hj hk) (g.transition j k)) *
          (resO (le_inf hi hj) (h.transition i j) * resO (le_inf hj hk) (h.transition j k)) := by ring
      _ = _ := by rw [g.composition i j k W hi hj hk, h.composition i j k W hi hj hk]

theorem chartModule_locallyRankOne (g : ChartCocycle U) (hU : (⨆ i,U i) = ⊤) :
    LocallyRankOne (chartModule U g) := by
  intro x
  have hx : x ∈ ⨆ i,U i := by rw [hU]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨U i, hi, ⟨chartRestrictIso g i⟩⟩

/-- Tensoring genuine invertible module sheaves preserves genuine local rank one. -/
theorem sheafTensor_locallyRankOne (F G : X.Modules)
    (hF : LocallyRankOne F) (hG : LocallyRankOne G) :
    LocallyRankOne (sheafTensor F G) := by
  choose UF hxF tF using hF
  choose UG hxG tG using hG
  let U : X → X.Opens := fun x => UF x ⊓ UG x
  have hU : (⨆ x, U x) = ⊤ := by
    apply top_unique
    intro x hx
    exact Opens.mem_iSup.mpr ⟨x, hxF x, hxG x⟩
  let A : ∀ x, ModuleTrivialOn F (U x) := fun x =>
    (lineCoordinatesOfRestrictionIso (tF x).some).mono inf_le_left
  let B : ∀ x, ModuleTrivialOn G (U x) := fun x =>
    (lineCoordinatesOfRestrictionIso (tG x).some).mono inf_le_right
  let e : sheafTensor F G ≅ chartModule U
      (productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B)) :=
    sheafTensorIso (lineFrameIso U A hU).symm (lineFrameIso U B hU).symm ≪≫
      chartTensorIso (fun _ _ => rfl) hU
  exact locallyRankOne_of_iso e (chartModule_locallyRankOne _ hU)
end ArithCoh.RelativeCanonical
