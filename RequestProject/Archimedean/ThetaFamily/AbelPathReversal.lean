module

public import RequestProject.Archimedean.ThetaFamily.AbelPathConcatenation

/-!
# Zero and reversal for the actual Abel path integral

The constant path has zero integral by an actual chart disk. Reversal follows
from the proved concatenation formula and the actual path-contraction homotopy.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelReversalPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

@[simp] theorem abelPathIntegral_refl (p : ComplexRationalPoint C σ) :
    abelPathIntegral C σ hSmooth (Path.refl p) = 0 := by
  exact abelPathIntegral_eq_zero_of_constant C σ hSmooth (Path.refl p) p (fun _ => rfl)

@[simp] theorem abelPathIntegral_symm {p q : ComplexRationalPoint C σ} (γ : Path p q) :
    abelPathIntegral C σ hSmooth γ.symm = -abelPathIntegral C σ hSmooth γ := by
  have h := abelPathIntegral_eq_of_homotopic C σ hSmooth (Path.Homotopic.trans_symm γ)
  rw [abelPathIntegral_trans, abelPathIntegral_refl] at h
  exact eq_neg_of_add_eq_zero_right h

end ArithCoh.Archimedean.ThetaFamily
