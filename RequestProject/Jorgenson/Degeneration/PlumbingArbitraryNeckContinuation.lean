module

public import RequestProject.Jorgenson.Degeneration.PlumbingArbitraryNeckMatching
public import RequestProject.Jorgenson.Degeneration.HolomorphicOpenGluing
public import RequestProject.Jorgenson.Degeneration.AnnularSewingDecomposition

/-! # Actual regular disk decomposition for every global plumbing one-form

The neck coefficient is continued through both boundary circles using its
actual exterior chart coefficients and the global covector law. Thus the
closed-annulus hypothesis in the contour decomposition is proved for every
global form, rather than imposed as additional analytic data.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
variable (ω : Differential (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ℂ)

def outerContinuedCoefficient (e : S.ι) : ℂ → ℂ :=
  glueFunctions τ.neck (coefficient ω (Sum.inr ())) (coefficient ω (Sum.inl e))

def continuedNeckCoefficient (e₁ e₂ : S.ι) : ℂ → ℂ :=
  glueFunctions ((τ.neck : Set ℂ) ∪ exteriorCoordinateTarget B S e₁)
    (outerContinuedCoefficient B τ S hcharts hfirst hsecond ω e₁)
    (reflectedExteriorCoefficient B τ S hcharts hfirst hsecond ω e₂)

theorem outerContinuedCoefficient_holomorphic (e : S.ι) (he : S.chart e = B.first) :
    DifferentiableOn ℂ (outerContinuedCoefficient B τ S hcharts hfirst hsecond ω e)
      ((τ.neck : Set ℂ) ∪ exteriorCoordinateTarget B S e) :=
  glueFunctions_holomorphic τ.neck.isOpen (exteriorCoordinateTarget_isOpen B S e)
    (arbitrary_neck_holomorphic B τ S hcharts hfirst hsecond ω)
    (arbitrary_exterior_holomorphic B τ S hcharts hfirst hsecond ω e)
    (arbitrary_first_coordinate_match B τ S hcharts hfirst hsecond ω e he)

theorem continuedNeckCoefficient_holomorphic (e₁ e₂ : S.ι)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) :
    DifferentiableOn ℂ (continuedNeckCoefficient B τ S hcharts hfirst hsecond ω e₁ e₂)
      (((τ.neck : Set ℂ) ∪ exteriorCoordinateTarget B S e₁) ∪
        reflectedCoordinateDomain τ (exteriorCoordinateTarget B S e₂)) := by
  apply glueFunctions_holomorphic
    (τ.neck.isOpen.union (exteriorCoordinateTarget_isOpen B S e₁))
    (reflectedCoordinateDomain_isOpen τ (exteriorCoordinateTarget_isOpen B S e₂))
    (outerContinuedCoefficient_holomorphic B τ S hcharts hfirst hsecond ω e₁ he₁)
    (reflectedExteriorCoefficient_holomorphic B τ S hcharts hfirst hsecond ω e₂)
  intro z hz
  rcases hz.1 with hn | ho
  · rw [outerContinuedCoefficient, glueFunctions_left _ _ hn]
    exact arbitrary_second_coordinate_match B τ S hcharts hfirst hsecond ω e₂ he₂ ⟨hn, hz.2⟩
  · exact False.elim (Set.disjoint_left.mp
      (exteriorCoordinateDomains_disjoint B τ S e₁ e₂ he₁ he₂) ho hz.2)

theorem continuedNeckCoefficient_eq (e₁ e₂ : S.ι) {z : ℂ} (hz : z ∈ τ.neck) :
    continuedNeckCoefficient B τ S hcharts hfirst hsecond ω e₁ e₂ z =
      coefficient ω (Sum.inr ()) z := by
  unfold continuedNeckCoefficient
  rw [glueFunctions_left _ _ (Or.inl hz), outerContinuedCoefficient,
    glueFunctions_left _ _ hz]

theorem continuedNeckCoefficient_holomorphic_closed (e₁ e₂ : S.ι)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) :
    DifferentiableOn ℂ (continuedNeckCoefficient B τ S hcharts hfirst hsecond ω e₁ e₂)
      (ComplexAnnulus.closedAnnulus ‖τ.value‖ 1) :=
  (continuedNeckCoefficient_holomorphic B τ S hcharts hfirst hsecond ω e₁ e₂ he₁ he₂).mono
    (closed_neck_coordinate_cover B τ S e₁ e₂ he₁ he₂)

/-- Every actual global holomorphic one-form has the regular Laurent sewing
shape on the full neck, with both regular functions holomorphic on the unit disk. -/
theorem arbitrary_neck_regular_decomposition (e₁ e₂ : S.ι)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) :
    ∃ (a b : ℂ → ℂ) (c : ℂ),
      DifferentiableOn ℂ a (Metric.ball 0 1) ∧
      DifferentiableOn ℂ b (Metric.ball 0 1) ∧
      ∀ z ∈ τ.neck, coefficient ω (Sum.inr ()) z =
        c / z + a z - τ.value / z ^ 2 * b (τ.value / z) := by
  obtain ⟨a, b, c, ha, hb, heq⟩ := ComplexAnnulus.unit_neck_decomposition τ.nonzero
    (lt_trans τ.small (by norm_num : (1 / 16 : ℝ) < 1))
    (continuedNeckCoefficient_holomorphic_closed B τ S hcharts hfirst hsecond ω e₁ e₂ he₁ he₂)
  refine ⟨a, b, c, ha, hb, ?_⟩
  intro z hz
  rw [← continuedNeckCoefficient_eq B τ S hcharts hfirst hsecond ω e₁ e₂ hz]
  exact heq z (ComplexAnnulus.mem_openAnnulus.mpr hz)

end ArithCoh.Jorgenson.Degeneration.Plumbing
