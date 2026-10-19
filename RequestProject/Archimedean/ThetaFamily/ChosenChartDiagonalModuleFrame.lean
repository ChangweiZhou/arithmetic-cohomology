import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalCoordinateFrame

/-!
# The actual diagonal ideal-module frame

The constructed coordinate generator is converted by the existing regular-equation
frame theorem into a frame of the original ideal module. Its inclusion is the
literal restricted tensor coordinate difference. This is the frame consumed by
the subsequent inverse/tensor divisor-line transition.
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
local instance moduleFrameSectionAlgebra : Algebra ℂ (SectionRing C σ hSmooth p) :=
  affineSectionAlgebra (complexFibreMap C σ) (d).affineOpen
local notation "X" => tensorScheme C σ hSmooth p
local notation "f" => tensorStructure C σ hSmooth p

/-- The coordinate generator gives a genuine frame in the original diagonal
ideal module, with its inclusion fixed to the literal coordinate difference. -/
theorem tensorDiagonal_exists_moduleFrame :
    ∃ a : Γ(X, ⊤), ∃ v : Γ(X, (X).basicOpen a),
      tensorDiagonal C σ hSmooth p (affineCenter C σ hSmooth p) ∈ (X).basicOpen v ∧
      ∃ τ : Γ((tensorDiagonal C σ hSmooth p).ker.toModules, (X).basicOpen v),
        Scheme.Modules.IsFrameOn τ ((X).basicOpen v) ∧
        Scheme.Modules.Hom.app (tensorDiagonal C σ hSmooth p).ker.toModulesι
          ((X).basicOpen v) τ = coordinateFrameSection C σ hSmooth p a v ∧
        ∃ ε : ℝ, 0 < ε ∧
          ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε ⊆ principalDomain C σ hSmooth p a ∧
          ∀ w ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε,
            productPoint C σ hSmooth p w default ∈ (X).basicOpen v := by
  obtain ⟨a, v, hc, ht, hI, ε, hε, hdom, hmem⟩ :=
    tensorDiagonal_exists_coordinateFrame C σ hSmooth p
  let W : (X).affineOpens := (X).affineBasicOpen
    (U := (X).affineBasicOpen (U := ⟨⊤, isAffineOpen_top X⟩) a) v
  let I := (tensorDiagonal C σ hSmooth p).ker
  exact ⟨a, v, hc, I.regularEquationSection W
      (coordinateFrameSection C σ hSmooth p a v) hI,
    I.isFrameOn_regularEquationSection W ht hI,
    I.toModulesι_regularEquationSection W
      (coordinateFrameSection C σ hSmooth p a v) hI,
    ε, hε, hdom, hmem⟩

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
