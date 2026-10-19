import RequestProject.Archimedean.ThetaFamily.TwoFrameFibreSectionSheaf
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalFibreCoordinates
import RequestProject.Archimedean.ThetaFamily.OriginalPointDivisorFibreCoordinates
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalPhysicalTransition

/-!
# Actual two-frame data on the original physical product cover

The base retains the original complex-rational-point topology and an open
parameter disk. Both fibre families are independently the genuine geometric
point pullbacks. One diagonal generator supplies the actual whole-open
frames, and their proved transition laws give the same logarithmic scalar.
The existential endpoint constructs the frame and radius once.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite Set Metric TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance physicalDataPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The open parameter disk carries its usual complex subtype topology. -/
abbrev OriginalDivisorPhysicalParameterDisk (r : ℝ) := {a : ℂ // ‖a‖ < r / 4}

/-- The original point topology, not an independently chosen chart topology. -/
def originalDivisorPhysicalBase (r : ℝ) : TopCat.{0} :=
  TopCat.of (ComplexRationalPoint C σ × OriginalDivisorPhysicalParameterDisk r)

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "T" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ p
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O i

/-- Actual pair-point fibres of the genuine original global divisor family. -/
def originalDivisorPhysicalFamilyFibres (r : ℝ)
    (x : originalDivisorPhysicalBase C σ r) : ModuleCat.{0} ℂ :=
  originalDivisorFamilyFibre C σ p x.1 (originalChartPoint C σ hSmooth p x.2.val)

/-- Independently the original point-divisor line, pulled back at the original point. -/
def originalDivisorPhysicalPointFibres (r : ℝ)
    (x : originalDivisorPhysicalBase C σ r) : ModuleCat.{0} ℂ :=
  GeometricComplexPointFibre
    (originalPointDivisorLine C σ p (originalChartPoint C σ hSmooth p x.2.val)) x.1.val

/-- Products of the original physical inner/outer opens with the whole parameter disk. -/
def originalDivisorPhysicalCover (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (d).chart.target) :
    Bool → Opens (originalDivisorPhysicalBase C σ r) := fun j =>
  ⟨Prod.fst ⁻¹' (movingDivisorPotentialCover C σ hSmooth p r hr hsub j),
    (movingDivisorPotentialCover C σ hSmooth p r hr hsub j).isOpen.preimage continuous_fst⟩

theorem originalDivisorPhysicalCover_covers (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (x : originalDivisorPhysicalBase C σ r) :
    x ∈ originalDivisorPhysicalCover C σ hSmooth p r hr hsub false ∨
      x ∈ originalDivisorPhysicalCover C σ hSmooth p r hr hsub true := by
  have h := movingDivisorPotentialCover_top C σ hSmooth p r hr hsub
    (show x.1 ∈ (⊤ : ComplexFibreAnalyticOpen C σ) from trivial)
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp h
  cases j with
  | false => exact Or.inl hj
  | true => exact Or.inr hj

/-- The shared scalar is the original logarithmic transition on this product overlap. -/
def originalDivisorPhysicalTransition (r : ℝ) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (x : (originalDivisorPhysicalCover C σ hSmooth p r hr hsub false ⊓
      originalDivisorPhysicalCover C σ hSmooth p r hr hsub true :
        Opens (originalDivisorPhysicalBase C σ r))) : ℂ :=
  Complex.exp (((2 : ℂ) * Real.pi * Complex.I) * divisorLogCocycle x.val.2.val ((φ) x.val.1))

/-- The literal whole-open global-family coordinates, with their actual
pair-point membership proofs. -/
def physicalFamilyCoordinates
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (hfamilyinner : ∀ (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ),
      x ∈ movingDivisorInnerOpen C σ hSmooth p r hr hsub →
        originalDivisorPairPoint C σ x (originalChartPoint C σ hSmooth p a.val) default ∈
          originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v))
    (hfamilyouter : ∀ (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ),
      x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub →
        originalDivisorPairPoint C σ x (originalChartPoint C σ hSmooth p a.val) default ∈
          originalGlobalDivisorOuterOpen C σ p) :
    ∀ j (x : originalDivisorPhysicalCover C σ hSmooth p r hr hsub j),
      originalDivisorPhysicalFamilyFibres C σ hSmooth p r x.val ≃ₗ[ℂ] ℂ := by
  classical
  let W := (T).basicOpen v
  let U := originalDivisorPhysicalCover C σ hSmooth p r hr hsub
  let familyCoord : ∀ j (x : U j),
      originalDivisorPhysicalFamilyFibres C σ hSmooth p r x.val ≃ₗ[ℂ] ℂ := by
    intro j x
    cases j with
    | false =>
        exact originalGlobalDivisorFrameCoordinates C σ p
          (originalGlobalDivisorInnerOpen C σ hSmooth p W)
          (originalGlobalDivisorInnerFrame C σ hSmooth p W τ hτ)
          (originalGlobalDivisorInnerFrame_isFrame C σ hSmooth p W τ hτ)
          x.val.1 (originalChartPoint C σ hSmooth p x.val.2.val)
          (hfamilyinner x.val.2 x.val.1 x.property)
    | true =>
        exact originalGlobalDivisorFrameCoordinates C σ p
          (originalGlobalDivisorOuterOpen C σ p)
          (originalGlobalDivisorOuterSection C σ p)
          (originalGlobalDivisorOuterSection_isFrame C σ p hSmooth)
          x.val.1 (originalChartPoint C σ hSmooth p x.val.2.val)
          (hfamilyouter x.val.2 x.val.1 x.property)
  exact familyCoord

/-- The change law at the same named coordinate origin; only the scalar is
transported from the actual global-family physical overlap calculation. -/
theorem physicalFamilyCoordinates_change
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (hι : (I).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (htensor : ∀ w ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r,
      productPoint C σ hSmooth p w default ∈
        divisorInnerOpen C σ hSmooth p ((T).basicOpen v))
    (hfamilyinner : ∀ (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ),
      x ∈ movingDivisorInnerOpen C σ hSmooth p r hr hsub →
        originalDivisorPairPoint C σ x (originalChartPoint C σ hSmooth p a.val) default ∈
          originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v))
    (hfamilyouter : ∀ (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ),
      x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub →
        originalDivisorPairPoint C σ x (originalChartPoint C σ hSmooth p a.val) default ∈
          originalGlobalDivisorOuterOpen C σ p)
    (x : (originalDivisorPhysicalCover C σ hSmooth p r hr hsub false ⊓
      originalDivisorPhysicalCover C σ hSmooth p r hr hsub true :
        Opens (originalDivisorPhysicalBase C σ r)))
    (ξ : originalDivisorPhysicalFamilyFibres C σ hSmooth p r x.val) :
    physicalFamilyCoordinates C σ hSmooth p b v τ hτ r hr hsub
        hfamilyinner hfamilyouter false ⟨x.val, x.property.1⟩ ξ =
      originalDivisorPhysicalTransition C σ hSmooth p r hr hsub x *
        physicalFamilyCoordinates C σ hSmooth p b v τ hτ r hr hsub
          hfamilyinner hfamilyouter true ⟨x.val, x.property.2⟩ ξ := by
  let c := physicalFamilyCoordinates C σ hSmooth p b v τ hτ r hr hsub
    hfamilyinner hfamilyouter
  obtain ⟨Q, hQ, hvalue⟩ := originalGlobalDivisor_physicalOverlap C σ hSmooth p
    b v τ hτ hι r hr hsub htensor x.val.2.val x.val.2.property x.val.1 x.property
  have hcoordinate : c false ⟨x.val, x.property.1⟩ ξ =
      originalGlobalDivisorTransitionValue C σ hSmooth p ((T).basicOpen v) τ hτ Q *
        c true ⟨x.val, x.property.2⟩ ξ :=
    originalGlobalDivisorFrameCoordinates_change C σ hSmooth p ((T).basicOpen v) τ hτ
      x.val.1 (originalChartPoint C σ hSmooth p x.val.2.val)
      (hfamilyinner x.val.2 x.val.1 x.property.1)
      (hfamilyouter x.val.2 x.val.1 x.property.2) Q hQ ξ
  have hscalar : originalGlobalDivisorTransitionValue C σ hSmooth p
      ((T).basicOpen v) τ hτ Q =
        originalDivisorPhysicalTransition C σ hSmooth p r hr hsub x := hvalue
  exact hcoordinate.trans
    (congrArg (fun k : ℂ => k * c true ⟨x.val, x.property.2⟩ ξ) hscalar)

private theorem physicalOriginalCoordinate_change
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (hι : (I).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (h0 : 0 ∈ (d).chart.target) (a : ℂ) (ha : a ∈ (d).chart.target)
    (hab : ‖a‖ < r / 4)
    (hi : ∀ z ∈ ball (0 : ℂ) r, (originalChartPoint C σ hSmooth p z).val default ∈
      pointIdealCommonFrameOpen C σ hSmooth p a ((T).basicOpen v))
    (x : ComplexRationalPoint C σ)
    (hx : x ∈ movingDivisorLogOverlap C σ hSmooth p r hr hsub)
    (hxU : x.val default ∈ pointIdealCommonFrameOpen C σ hSmooth p a ((T).basicOpen v))
    (hxO : x.val default ∈ originalPointDivisorOuterOpen C σ p
      (originalChartPoint C σ hSmooth p a))
    (ξ : GeometricComplexPointFibre
      (originalPointDivisorLine C σ p (originalChartPoint C σ hSmooth p a)) x.val) :
    originalPointDivisorFrameCoordinates C σ p (originalChartPoint C σ hSmooth p a)
        (pointIdealCommonFrameOpen C σ hSmooth p a ((T).basicOpen v))
        (originalPointDivisorInnerSection C σ p (originalChartPoint C σ hSmooth p a)
          (originalPointCommonFrame C σ hSmooth p a ha ((T).basicOpen v) τ hτ)
          (originalFixedCommonFrame C σ hSmooth p a h0 ((T).basicOpen v) τ hτ)
          (originalPointCommonFrame_isFrame C σ hSmooth p a ha ((T).basicOpen v) τ hτ))
        (originalPointDivisorInnerSection_isFrame C σ hSmooth p
          (originalChartPoint C σ hSmooth p a) _ _
          (originalPointCommonFrame_isFrame C σ hSmooth p a ha ((T).basicOpen v) τ hτ)
          (originalFixedCommonFrame_isFrame C σ hSmooth p a h0 ((T).basicOpen v) τ hτ)) x hxU ξ =
      Complex.exp (((2 : ℂ) * Real.pi * Complex.I) * divisorLogCocycle a ((φ) x)) *
        originalPointDivisorFrameCoordinates C σ p (originalChartPoint C σ hSmooth p a)
          (originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a))
          (originalPointDivisorOuterSection C σ p (originalChartPoint C σ hSmooth p a))
          (originalPointDivisorOuterSection_isFrame C σ hSmooth p
            (originalChartPoint C σ hSmooth p a)) x hxO ξ := by
  obtain ⟨_, _, Q, hQ, hvalue⟩ := originalPointDivisor_physicalOverlap C σ hSmooth p
    b v τ hτ hι r hr hsub h0 a ha hab hi x hx
  have h := originalPointDivisorFrameCoordinates_change C σ hSmooth p
    a ha h0 ((T).basicOpen v) τ hτ x hxU hxO Q hQ ξ
  rw [hvalue] at h
  exact h

/-- The literal original point-frame coordinates, using the actual inner and
outer membership proofs. -/
private def physicalOriginalCoordinates
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (h0 : 0 ∈ (d).chart.target)
    (ha : ∀ a : OriginalDivisorPhysicalParameterDisk r, a.val ∈ (d).chart.target)
    (horiginalinner : ∀ (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ),
      x ∈ movingDivisorInnerOpen C σ hSmooth p r hr hsub →
        x.val default ∈ pointIdealCommonFrameOpen C σ hSmooth p a.val ((T).basicOpen v))
    (horiginalouter : ∀ (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ),
      x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub →
        x.val default ∈ originalPointDivisorOuterOpen C σ p
          (originalChartPoint C σ hSmooth p a.val)) :
    ∀ j (x : originalDivisorPhysicalCover C σ hSmooth p r hr hsub j),
      originalDivisorPhysicalPointFibres C σ hSmooth p r x.val ≃ₗ[ℂ] ℂ := by
  classical
  let W := (T).basicOpen v
  let U := originalDivisorPhysicalCover C σ hSmooth p r hr hsub
  let originalCoord : ∀ j (x : U j),
      originalDivisorPhysicalPointFibres C σ hSmooth p r x.val ≃ₗ[ℂ] ℂ := by
    intro j x
    cases j with
    | false =>
        exact originalPointDivisorFrameCoordinates C σ p
          (originalChartPoint C σ hSmooth p x.val.2.val)
          (pointIdealCommonFrameOpen C σ hSmooth p x.val.2.val W)
          (originalPointDivisorInnerSection C σ p (originalChartPoint C σ hSmooth p x.val.2.val)
            (originalPointCommonFrame C σ hSmooth p x.val.2.val (ha x.val.2) W τ hτ)
            (originalFixedCommonFrame C σ hSmooth p x.val.2.val h0 W τ hτ)
            (originalPointCommonFrame_isFrame C σ hSmooth p x.val.2.val (ha x.val.2) W τ hτ))
          (originalPointDivisorInnerSection_isFrame C σ hSmooth p
            (originalChartPoint C σ hSmooth p x.val.2.val) _ _
            (originalPointCommonFrame_isFrame C σ hSmooth p x.val.2.val (ha x.val.2) W τ hτ)
            (originalFixedCommonFrame_isFrame C σ hSmooth p x.val.2.val h0 W τ hτ))
          x.val.1 (horiginalinner x.val.2 x.val.1 x.property)
    | true =>
        exact originalPointDivisorFrameCoordinates C σ p
          (originalChartPoint C σ hSmooth p x.val.2.val)
          (originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p x.val.2.val))
          (originalPointDivisorOuterSection C σ p (originalChartPoint C σ hSmooth p x.val.2.val))
          (originalPointDivisorOuterSection_isFrame C σ hSmooth p
            (originalChartPoint C σ hSmooth p x.val.2.val))
          x.val.1 (horiginalouter x.val.2 x.val.1 x.property)
  exact originalCoord

/-- The original whole-open coordinates and their actual change law are packaged
once, with the same canonical frames and actual membership proofs. -/
def physicalOriginalCoordinateData
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (hι : (I).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (h0 : 0 ∈ (d).chart.target)
    (ha : ∀ a : OriginalDivisorPhysicalParameterDisk r, a.val ∈ (d).chart.target)
    (hpointinner : ∀ (a : OriginalDivisorPhysicalParameterDisk r) (z : ℂ),
      z ∈ ball (0 : ℂ) r →
        (originalChartPoint C σ hSmooth p z).val default ∈
          pointIdealCommonFrameOpen C σ hSmooth p a.val ((T).basicOpen v))
    (horiginalinner : ∀ (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ),
      x ∈ movingDivisorInnerOpen C σ hSmooth p r hr hsub →
        x.val default ∈ pointIdealCommonFrameOpen C σ hSmooth p a.val ((T).basicOpen v))
    (horiginalouter : ∀ (a : OriginalDivisorPhysicalParameterDisk r)
      (x : ComplexRationalPoint C σ),
      x ∈ movingDivisorOuterOpen C σ hSmooth p r hr hsub →
        x.val default ∈ originalPointDivisorOuterOpen C σ p
          (originalChartPoint C σ hSmooth p a.val)) :
    { c : ∀ j (x : originalDivisorPhysicalCover C σ hSmooth p r hr hsub j),
        originalDivisorPhysicalPointFibres C σ hSmooth p r x.val ≃ₗ[ℂ] ℂ //
      ∀ (x : (originalDivisorPhysicalCover C σ hSmooth p r hr hsub false ⊓
          originalDivisorPhysicalCover C σ hSmooth p r hr hsub true :
            Opens (originalDivisorPhysicalBase C σ r)))
        (ξ : originalDivisorPhysicalPointFibres C σ hSmooth p r x.val),
        c false ⟨x.val, x.property.1⟩ ξ =
          originalDivisorPhysicalTransition C σ hSmooth p r hr hsub x *
            c true ⟨x.val, x.property.2⟩ ξ } := by
  refine ⟨physicalOriginalCoordinates C σ hSmooth p
    b v τ hτ r hr hsub h0 ha horiginalinner horiginalouter, ?_⟩
  intro x ξ
  dsimp only [physicalOriginalCoordinates, originalDivisorPhysicalTransition]
  exact physicalOriginalCoordinate_change C σ hSmooth p
    b v τ hτ hι r hr hsub h0 x.val.2.val (ha x.val.2) x.val.2.property
    (hpointinner x.val.2) x.val.1 x.property
    (horiginalinner x.val.2 x.val.1 x.property.1)
    (horiginalouter x.val.2 x.val.1 x.property.2) ξ

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
