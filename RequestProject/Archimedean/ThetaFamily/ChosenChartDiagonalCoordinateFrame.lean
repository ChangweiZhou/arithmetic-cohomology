import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalNormalization

/-!
# The literal coordinate difference as an actual diagonal frame

The multiplier supplied by the joint normalization is a genuine section.
On its scheme basic open its restriction is a unit. Consequently the
restricted coordinate difference itself is a regular generator of the
actual diagonal ideal. The same product disk maps into this smaller open.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Metric
open ArithCoh.Curves
open scoped TensorProduct Topology

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local instance coordinateFrameSectionAlgebra_ChosenChartDiagonalCoordinateFrame : Algebra ℂ (SectionRing C σ hSmooth p) :=
  affineSectionAlgebra (complexFibreMap C σ) (d).affineOpen
local notation "X" => tensorScheme C σ hSmooth p
local notation "f" => tensorStructure C σ hSmooth p

/-- The original tensor coordinate difference restricted to the smaller
scheme basic open. This is a genuine structure-sheaf section. -/
def coordinateFrameSection (a : Γ(X, ⊤))
    (v : Γ(X, (X).basicOpen a)) : Γ(X, (X).basicOpen v) :=
  affineSectionRestriction (((X).basicOpen_le v).trans ((X).basicOpen_le a))
    (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p))

/-- Restricting to the multiplier's basic open makes the literal coordinate
difference a regular generator of the actual diagonal ideal. -/
theorem coordinateFrameSection_regular_generator (a : Γ(X, ⊤))
    (t v : Γ(X, (X).basicOpen a))
    (ht : t ∈ nonZeroDivisors Γ(X, (X).basicOpen a))
    (hI : (tensorDiagonal C σ hSmooth p).ker.ideal
      ((X).affineBasicOpen (U := ⟨⊤, isAffineOpen_top X⟩) a) = Ideal.span {t})
    (hv : affineSectionRestriction ((X).basicOpen_le a)
      (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)) = v * t) :
    coordinateFrameSection C σ hSmooth p a v ∈
        nonZeroDivisors Γ(X, (X).basicOpen v) ∧
      (tensorDiagonal C σ hSmooth p).ker.ideal
        ((X).affineBasicOpen
          (U := (X).affineBasicOpen (U := ⟨⊤, isAffineOpen_top X⟩) a) v) =
        Ideal.span {coordinateFrameSection C σ hSmooth p a v} := by
  let U : (X).affineOpens :=
    (X).affineBasicOpen (U := ⟨⊤, isAffineOpen_top X⟩) a
  let W : (X).affineOpens := (X).affineBasicOpen (U := U) v
  let ρ : Γ(X, (X).basicOpen a) →+* Γ(X, (X).basicOpen v) :=
    (affineSectionRestriction ((X).basicOpen_le v)).hom
  have hunit : IsUnit (ρ v) := (X).toRingedSpace.isUnit_res_basicOpen v
  have htW : ρ t ∈ nonZeroDivisors Γ(X, (X).basicOpen v) :=
    VasiuICM.affineRestriction_mem_nonZeroDivisors U W ((X).basicOpen_le v) ht
  have hcomp :
      ρ (affineSectionRestriction ((X).basicOpen_le a)
        (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p))) =
      coordinateFrameSection C σ hSmooth p a v := by
    dsimp only [ρ, coordinateFrameSection, affineSectionRestriction]
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hframe : coordinateFrameSection C σ hSmooth p a v = ρ v * ρ t := by
    rw [← hcomp, hv, map_mul]
  refine ⟨?_, ?_⟩
  · rw [hframe]
    exact (nonZeroDivisors Γ(X, (X).basicOpen v)).mul_mem
      hunit.mem_nonZeroDivisors htW
  · calc
      (tensorDiagonal C σ hSmooth p).ker.ideal W =
          ((tensorDiagonal C σ hSmooth p).ker.ideal U).map ρ :=
        ((tensorDiagonal C σ hSmooth p).ker.map_ideal
          (U := W) (V := U) ((X).basicOpen_le v)).symm
      _ = (Ideal.span {t}).map ρ := by rw [hI]
      _ = Ideal.span {ρ t} := by
        rw [Ideal.map_span, Set.image_singleton]
      _ = Ideal.span {coordinateFrameSection C σ hSmooth p a v} := by
        rw [hframe, Ideal.span_singleton_mul_left_unit hunit]

/-- A constructed scheme neighborhood of the actual diagonal center carries
the literal coordinate-difference frame, and contains every point of one
fixed product-coordinate disk. No Cartier generator is supplied as input. -/
theorem tensorDiagonal_exists_coordinateFrame :
    ∃ a : Γ(X, ⊤), ∃ v : Γ(X, (X).basicOpen a),
      tensorDiagonal C σ hSmooth p (affineCenter C σ hSmooth p) ∈
        (X).basicOpen v ∧
      coordinateFrameSection C σ hSmooth p a v ∈
        nonZeroDivisors Γ(X, (X).basicOpen v) ∧
      (tensorDiagonal C σ hSmooth p).ker.ideal
        ((X).affineBasicOpen
          (U := (X).affineBasicOpen (U := ⟨⊤, isAffineOpen_top X⟩) a) v) =
        Ideal.span {coordinateFrameSection C σ hSmooth p a v} ∧
      ∃ ε : ℝ, 0 < ε ∧
        ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε ⊆ principalDomain C σ hSmooth p a ∧
        ∀ w ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε,
          productPoint C σ hSmooth p w default ∈ (X).basicOpen v := by
  obtain ⟨a, ha, t, ht, hI, v, hv, ε, hε, hdom, hV, hT, hne, heq⟩ :=
    tensorDiagonal_exists_normalizedEquation C σ hSmooth p
  have hmem : ∀ w ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε,
      productPoint C σ hSmooth p w default ∈ (X).basicOpen v := by
    intro w hw
    have hn := hne w hw
    rw [principalEvaluation_of_ne C σ hSmooth p a w (hdom hw).2] at hn
    have hm := (AffineSchemePoint.sectionEvaluation_ne_zero_iff_mem_basicOpen f
      (principalPoint C σ hSmooth p a w (hdom hw).2) v).mp hn
    rw [principalPoint_comp] at hm
    exact hm
  have hcenter := hmem (0, 0) ⟨mem_ball_self hε, mem_ball_self hε⟩
  rw [productPoint_zero] at hcenter
  obtain ⟨hregular, hideal⟩ :=
    coordinateFrameSection_regular_generator C σ hSmooth p a t v ht hI hv
  exact ⟨a, v, hcenter, hregular, hideal, ε, hε, hdom, hmem⟩

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
