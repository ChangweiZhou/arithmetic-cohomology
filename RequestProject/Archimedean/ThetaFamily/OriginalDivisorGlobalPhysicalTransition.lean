import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalTransitionEvaluation
import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalOuterMembership
import RequestProject.Archimedean.ThetaFamily.OriginalPointDivisorLogarithmicPresentation

/-!
# The actual family transition on the physical product cover

The same one diagonal frame supplies every parameter in a fixed disk.
Both lifted points are constructed from that frame and the actual support
complement. The final existential has no supplied frame, normalization or
point lift, and uses the same physical chart and logarithm as the original
point-divisor presentation.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local instance physicalFamilyPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "T" => tensorScheme C σ hSmooth p
local notation "Y" => oneGraphTotal (complexFibreMap C σ)
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ p
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O i

/-- The actual physical overlap constructs both genuine point lifts and
computes the original global-family transition through that same point. -/
theorem originalGlobalDivisor_physicalOverlap
    (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
    (τ : Γ((I).toModules, (T).basicOpen v))
    (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v))
    (hι : (I).toModulesι.app ((T).basicOpen v) τ =
      coordinateFrameSection C σ hSmooth p b v)
    (r : ℝ) (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target)
    (hinner : ∀ w ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r,
      productPoint C σ hSmooth p w default ∈
        divisorInnerOpen C σ hSmooth p ((T).basicOpen v))
    (a : ℂ) (ha : ‖a‖ < r / 4) (x : ComplexRationalPoint C σ)
    (hx : x ∈ movingDivisorLogOverlap C σ hSmooth p r hr hsub) :
    ∃ Q : Spec (CommRingCat.of ℂ) ⟶
        (originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v) ⊓
          originalGlobalDivisorOuterOpen C σ p).toScheme,
      Q ≫ (originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v) ⊓
          originalGlobalDivisorOuterOpen C σ p).ι =
        originalDivisorPairPoint C σ x (originalChartPoint C σ hSmooth p a) ∧
      originalGlobalDivisorTransitionValue C σ hSmooth p ((T).basicOpen v) τ hτ Q =
        Complex.exp (((2 : ℂ) * Real.pi * Complex.I) * divisorLogCocycle a ((φ) x)) := by
  let W := (T).basicOpen v
  let z : ℂ := (φ) x
  obtain ⟨hzball, hzx⟩ := movingDivisorInnerOpen_originalCoordinate
    C σ hSmooth p r hr hsub hx.1
  have hxsource : x ∈ (φ).source := hx.1.1
  have hzlower : r / 2 < ‖z‖ :=
    (movingDivisorOuterOpen_mem_symm_iff C σ hSmooth p r hr hsub
      ((φ).map_source hxsource)).mp
      (by simpa only [z, (φ).left_inv hxsource] using hx.2)
  have hzupper : ‖z‖ < r := by
    simpa only [mem_ball, dist_zero_right] using hzball
  have haball : a ∈ ball (0 : ℂ) r := by
    simp only [mem_ball, dist_zero_right]
    linarith
  have hpinner := hinner (z, a) ⟨hzball, haball⟩
  obtain ⟨L, hL⟩ := exists_affineSchemePoint_of_mem (tensorStructure C σ hSmooth p)
    (divisorInnerOpen C σ hSmooth p W) (productPoint C σ hSmooth p (z, a))
    (productPoint_over C σ hSmooth p (z, a)) hpinner
  let q := originalChartPoint C σ hSmooth p a
  let P := originalDivisorPairPoint C σ x q
  let V : (Y).Opens := originalGlobalDivisorInnerOpen C σ hSmooth p W ⊓
    originalGlobalDivisorOuterOpen C σ p
  have hPinner : P default ∈ originalGlobalDivisorInnerOpen C σ hSmooth p W := by
    have h := originalPairPoint_mem_globalDivisorInnerOpen C σ hSmooth p W (z, a) hpinner
    rw [hzx] at h
    exact h
  have hPouter : P default ∈ originalGlobalDivisorOuterOpen C σ p :=
    movingDivisorOuterOpen_range_subset_globalDivisorOuterOpen C σ hSmooth p
      r hr hsub ha hx.2 ⟨default, rfl⟩
  let fY := oneGraphProjection (complexFibreMap C σ) ≫ complexFibreMap C σ
  have hPover : P ≫ fY = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    change originalDivisorPairPoint C σ x q ≫
      oneGraphProjection (complexFibreMap C σ) ≫ complexFibreMap C σ = _
    rw [← Category.assoc, originalDivisorPairPoint_projection]
    exact q.property
  obtain ⟨Q, hQ⟩ := exists_affineSchemePoint_of_mem fY V P hPover ⟨hPinner, hPouter⟩
  refine ⟨Q.val, hQ, ?_⟩
  have hQz : Q.val ≫ V.ι = originalDivisorPairPoint C σ
      (originalChartPoint C σ hSmooth p z) (originalChartPoint C σ hSmooth p a) := by
    rw [hzx]
    exact hQ
  exact originalGlobalDivisorTransitionValue_eq_exp C σ hSmooth p
    b v τ hτ hι r hr hsub a z ha hzlower hzupper L.val hL Q.val hQz

/-- One constructed original frame realizes the same logarithmic transition
on the entire fixed physical two-open product cover, uniformly in parameter. -/
theorem exists_originalGlobalDivisor_logarithmicTransition :
    ∃ (b : Γ(T, ⊤)) (v : Γ(T, (T).basicOpen b))
      (τ : Γ((I).toModules, (T).basicOpen v))
      (hτ : Scheme.Modules.IsFrameOn τ ((T).basicOpen v)) (r : ℝ),
      (I).toModulesι.app ((T).basicOpen v) τ =
        coordinateFrameSection C σ hSmooth p b v ∧
      ∃ (hr : 0 < r) (hsub : ball (0 : ℂ) r ⊆ (d).chart.target),
        ∀ (a : ℂ), ‖a‖ < r / 4 → ∀ (x : ComplexRationalPoint C σ),
          x ∈ movingDivisorLogOverlap C σ hSmooth p r hr hsub →
          ∃ Q : Spec (CommRingCat.of ℂ) ⟶
              (originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v) ⊓
                originalGlobalDivisorOuterOpen C σ p).toScheme,
            Q ≫ (originalGlobalDivisorInnerOpen C σ hSmooth p ((T).basicOpen v) ⊓
                originalGlobalDivisorOuterOpen C σ p).ι =
              originalDivisorPairPoint C σ x (originalChartPoint C σ hSmooth p a) ∧
            originalGlobalDivisorTransitionValue C σ hSmooth p ((T).basicOpen v) τ hτ Q =
              Complex.exp (((2 : ℂ) * Real.pi * Complex.I) *
                divisorLogCocycle a ((φ) x)) := by
  obtain ⟨b, v, _, τ, hτ, hι, r, hr, hdom, hmem⟩ :=
    tensorDiagonal_exists_moduleFrame C σ hSmooth p
  have hsub : ball (0 : ℂ) r ⊆ (d).chart.target := by
    intro z hz
    exact (hdom (show (z, (0 : ℂ)) ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r from
      ⟨hz, mem_ball_self hr⟩)).1.1
  refine ⟨b, v, τ, hτ, r, hι, hr, hsub, ?_⟩
  intro a ha x hx
  apply originalGlobalDivisor_physicalOverlap C σ hSmooth p b v τ hτ hι r hr hsub
    (fun w hw => productDisk_mem_frame_and_reset C σ hSmooth p b v r hr hmem w hw)
    a ha x hx

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
