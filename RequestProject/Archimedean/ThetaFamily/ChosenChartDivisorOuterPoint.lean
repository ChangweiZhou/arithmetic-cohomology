import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorOuterOpen
import RequestProject.Archimedean.ThetaFamily.ComplexPointUnitOpen
import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorPointEvaluation

/-!
# Actual product points on the moving-divisor outer open

The two nonzero evaluations first give membership in the literal basic opens.
The existing open-immersion factorization then constructs the genuine point.
For the final annular family, the ideal frame and its common product disk are
constructed, and separation from both zero sets follows from the radius bounds.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Metric
open ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local instance outerPointSectionAlgebra : Algebra ℂ (SectionRing C σ hSmooth p) :=
  affineSectionAlgebra (complexFibreMap C σ) (d).affineOpen
local notation "X" => tensorScheme C σ hSmooth p
local notation "f" => tensorStructure C σ hSmooth p
local notation "I" => Scheme.Hom.ker (tensorDiagonal C σ hSmooth p)

/-- A genuine inner point with nonzero original inclusion coefficients lifts
to the actual outer open. The lift retains its structure morphism over ℂ. -/
theorem divisorOuterPoint_exists_of_ne
    (W : (X).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W)
    (ℓ : AffineSchemePoint f (divisorInnerOpen C σ hSmooth p W))
    (hm : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (ℓ.val.appTop (divisorMovingCoefficient C σ hSmooth p W τ hτ)) ≠ 0)
    (h0 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (ℓ.val.appTop (divisorFixedCoefficient C σ hSmooth p W τ hτ)) ≠ 0) :
    ∃ q : AffineSchemePoint ((divisorInnerOpen C σ hSmooth p W).ι ≫ f)
        (divisorOuterOpen C σ hSmooth p W τ hτ),
      q.val ≫ (divisorOuterOpen C σ hSmooth p W τ hτ).ι = ℓ.val := by
  exact exists_affineSchemePoint_of_mem
    ((divisorInnerOpen C σ hSmooth p W).ι ≫ f)
    (divisorOuterOpen C σ hSmooth p W τ hτ) ℓ.val ℓ.property
    ⟨complexPoint_mem_basicOpen_of_ne ℓ.val _ hm,
      complexPoint_mem_basicOpen_of_ne ℓ.val _ h0⟩

/-- The actual product point lifts to the outer open of a genuine coordinate
frame. Neither an inner nor an outer lifted point is supplied as an input. -/
theorem productPoint_exists_divisorOuterPoint
    (W : (X).Opens) (τ : Γ((I).toModules, W))
    (hτ : Scheme.Modules.IsFrameOn τ W)
    (hH : (I).toModulesι.app W τ =
      (X).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
        (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)))
    (w : ℂ × ℂ)
    (hw : productPoint C σ hSmooth p w default ∈ divisorInnerOpen C σ hSmooth p W)
    (hz : w.1 ∈ (d).chart.target) (hq : w.2 ∈ (d).chart.target)
    (hz0 : w.1 ≠ 0) (hzq : w.1 - w.2 ≠ 0) :
    ∃ q : AffineSchemePoint ((divisorInnerOpen C σ hSmooth p W).ι ≫ f)
        (divisorOuterOpen C σ hSmooth p W τ hτ),
      q.val ≫ (divisorOuterOpen C σ hSmooth p W τ hτ).ι ≫
        (divisorInnerOpen C σ hSmooth p W).ι = productPoint C σ hSmooth p w := by
  obtain ⟨ℓ, hℓ⟩ := exists_affineSchemePoint_of_mem f
    (divisorInnerOpen C σ hSmooth p W) (productPoint C σ hSmooth p w)
    (productPoint_over C σ hSmooth p w) hw
  have hm : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (ℓ.val.appTop (divisorMovingCoefficient C σ hSmooth p W τ hτ)) ≠ 0 := by
    rw [divisorMovingCoefficient_eq C σ hSmooth p W τ hτ _ hH,
      divisorMovingMap_diagonalEquation_pointEvaluation C σ hSmooth p W w
        ℓ.val hℓ hz hq]
    exact hzq
  have h0 : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (ℓ.val.appTop (divisorFixedCoefficient C σ hSmooth p W τ hτ)) ≠ 0 := by
    rw [divisorFixedCoefficient_eq C σ hSmooth p W τ hτ _ hH,
      divisorFixedMap_diagonalEquation_pointEvaluation C σ hSmooth p W w
        ℓ.val hℓ hz]
    exact hz0
  obtain ⟨q, hq⟩ := divisorOuterPoint_exists_of_ne C σ hSmooth p W τ hτ ℓ hm h0
  exact ⟨q, by rw [← Category.assoc, hq, hℓ]⟩

/-- A uniform annulus for the constructed actual divisor family. The radius
bounds produce separation from both divisors; no lifted point, Cartier frame,
or nonvanishing coefficient is assumed in this existential statement. -/
theorem tensorDiagonal_exists_annularOuterPoints :
    ∃ (W : (X).Opens) (τ : Γ((I).toModules, W))
      (hτ : Scheme.Modules.IsFrameOn τ W) (ε : ℝ),
      (I).toModulesι.app W τ =
        (X).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
          (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)) ∧
      0 < ε ∧
      ∀ w : ℂ × ℂ, ‖w.2‖ < ε / 2 → ε / 2 < ‖w.1‖ → ‖w.1‖ < ε →
        ∃ q : AffineSchemePoint ((divisorInnerOpen C σ hSmooth p W).ι ≫ f)
            (divisorOuterOpen C σ hSmooth p W τ hτ),
          q.val ≫ (divisorOuterOpen C σ hSmooth p W τ hτ).ι ≫
            (divisorInnerOpen C σ hSmooth p W).ι = productPoint C σ hSmooth p w := by
  obtain ⟨a, v, _, τ, hτ, hEq, ε, hε, hdom, hmem⟩ :=
    tensorDiagonal_exists_moduleFrame C σ hSmooth p
  let W : (X).Opens := (X).basicOpen v
  have hH : (I).toModulesι.app W τ =
      (X).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
        (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)) := by
    simpa only [coordinateFrameSection, affineSectionRestriction] using hEq
  refine ⟨W, τ, hτ, ε, hH, hε, ?_⟩
  intro w hq hzinner hzouter
  have hqouter : ‖w.2‖ < ε := by linarith
  have hw : w ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε := by
    exact ⟨by simpa only [mem_ball, dist_zero_right] using hzouter,
      by simpa only [mem_ball, dist_zero_right] using hqouter⟩
  have hwInner : productPoint C σ hSmooth p w default ∈
      divisorInnerOpen C σ hSmooth p W :=
    productDisk_mem_frame_and_reset C σ hSmooth p a v ε hε hmem w hw
  have hz0 : w.1 ≠ 0 := by
    intro hz
    have hn : ‖w.1‖ = 0 := by rw [hz, norm_zero]
    linarith
  have hzq : w.1 - w.2 ≠ 0 := by
    intro hzero
    have hn : ‖w.1‖ = ‖w.2‖ := congrArg norm (sub_eq_zero.mp hzero)
    linarith
  exact productPoint_exists_divisorOuterPoint C σ hSmooth p W τ hτ hH w
    hwInner (hdom hw).1.1 (hdom hw).1.2 hz0 hzq

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
