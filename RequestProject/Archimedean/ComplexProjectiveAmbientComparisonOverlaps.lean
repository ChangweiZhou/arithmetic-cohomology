import RequestProject.Archimedean.ComplexProjectiveAmbientComparisonCharts
import RequestProject.TwistGeneration.CoordinateBasicOpen

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Actual ambient coordinate overlap laws and cover

SOURCE-ONLY: this file has not been compiled or exposed to any import overlay.
Every coordinate is pulled back along the actual pullback projection. The
identities below do not assume a global comparison or an overlap comparison.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.Geom

namespace ArithCoh.Archimedean

private theorem ambientComparison_appLE_resO {X Y : Scheme} (f : X ⟶ Y)
    {U V : Y.Opens} (h : V ≤ U) {W : X.Opens} (e : W ≤ f ⁻¹ᵁ V)
    (s : Γ(Y, U)) :
    f.appLE V W e (resO h s) =
      f.appLE U W (e.trans ((Opens.map f.base).map (homOfLE h)).le) s := by
  exact congrArg (fun g : Γ(Y, U) ⟶ Γ(X, W) => g s)
    (f.map_appLE e (homOfLE h).op)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual ratio on the actual ambient chart. -/
def complexProjectiveAmbientCoordinateSection (i j : Fin (C.dimension + 1)) :
    Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) :=
  (complexProjectiveAmbientProjection C σ).app (standardOpen (𝓞 K) C.dimension i)
    (coordinateSection (𝓞 K) C.dimension i j)

/-- The diagonal ratio is the unit section. -/
theorem complexProjectiveAmbientCoordinateSection_self (i : Fin (C.dimension + 1)) :
    complexProjectiveAmbientCoordinateSection C σ i i = 1 := by
  have h := coordinateSection_self (𝓞 K) C.dimension i le_rfl
  rw [resO_refl] at h
  rw [complexProjectiveAmbientCoordinateSection, h, map_one]

/-- Nonvanishing is precisely the intersection of the actual ambient charts. -/
theorem complexProjectiveAmbientCoordinateSection_basicOpen
    (i j : Fin (C.dimension + 1)) :
    (complexProjectiveAmbient C σ).basicOpen
        (complexProjectiveAmbientCoordinateSection C σ i j) =
      complexProjectiveAmbientChartOpen C σ i ⊓ complexProjectiveAmbientChartOpen C σ j := by
  rw [complexProjectiveAmbientCoordinateSection, ← Scheme.preimage_basicOpen,
    coordinateSection_basicOpen]
  rfl

/-- The same nonvanishing identity on an arbitrary subopen. -/
theorem complexProjectiveAmbientCoordinateSection_basicOpen_res
    (i j : Fin (C.dimension + 1)) {W : (complexProjectiveAmbient C σ).Opens}
    (hi : W ≤ complexProjectiveAmbientChartOpen C σ i) :
    (complexProjectiveAmbient C σ).basicOpen
        (resO hi (complexProjectiveAmbientCoordinateSection C σ i j)) =
      W ⊓ complexProjectiveAmbientChartOpen C σ j := by
  change (complexProjectiveAmbient C σ).basicOpen
    ((complexProjectiveAmbient C σ).presheaf.map (homOfLE hi).op
      (complexProjectiveAmbientCoordinateSection C σ i j)) = _
  rw [Scheme.basicOpen_res, complexProjectiveAmbientCoordinateSection_basicOpen,
    ← inf_assoc, inf_eq_left.mpr hi]

/-- The product identity only needs the two denominator charts. In particular
coordinate `k` need not be invertible. -/
theorem complexProjectiveAmbientCoordinateSection_comp_of_le
    (i j k : Fin (C.dimension + 1)) {W : (complexProjectiveAmbient C σ).Opens}
    (hi : W ≤ complexProjectiveAmbientChartOpen C σ i)
    (hj : W ≤ complexProjectiveAmbientChartOpen C σ j) :
    resO hi (complexProjectiveAmbientCoordinateSection C σ i j) *
        resO hj (complexProjectiveAmbientCoordinateSection C σ j k) =
      resO hi (complexProjectiveAmbientCoordinateSection C σ i k) := by
  let f := complexProjectiveAmbientProjection C σ
  let U := standardOpen (𝓞 K) C.dimension i ⊓ standardOpen (𝓞 K) C.dimension j
  have hW : W ≤ f ⁻¹ᵁ U := le_inf hi hj
  have h := congrArg (f.appLE U W hW)
    (coordinateSection_comp_of_le (𝓞 K) C.dimension i j k
      (W := U) inf_le_left inf_le_right)
  simp only [map_mul, ambientComparison_appLE_resO] at h
  simpa only [f, Scheme.Hom.appLE, CommRingCat.comp_apply,
    complexProjectiveAmbientCoordinateSection, resO] using h

/-- The actual pulled-back standard opens cover the actual pullback ambient. -/
theorem complexProjectiveAmbientChart_covers :
    (⨆ i, complexProjectiveAmbientChartOpen C σ i) = ⊤ :=
  (complexProjectiveAmbientProjection C σ).iSup_preimage_eq_top
    (standardOpen_covers (𝓞 K) C.dimension)

/-- The genuine open cover used by the future gluing, with no cover supplied
as a hypothesis. -/
def complexProjectiveAmbientComparisonCover : (complexProjectiveAmbient C σ).OpenCover :=
  (complexProjectiveAmbient C σ).openCoverOfIsOpenCover
    (complexProjectiveAmbientChartOpen C σ) (complexProjectiveAmbientChart_covers C σ)

end ArithCoh.Archimedean
