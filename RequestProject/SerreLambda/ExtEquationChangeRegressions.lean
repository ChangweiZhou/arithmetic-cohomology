module

public import RequestProject.SerreLambda.ExtEquationChangeFundamentalClass

/-! Small-codimension checks of the actual adapter and fundamental class.
The two-equation sign check distinguishes the recursive and ordered wedges. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian

namespace ArithCoh.SerreLambda.ExtEquationChange

open ArithCoh.RelativeCanonical

universe u
variable (B : Type u) [CommRing B]

theorem emptyEquation_top_normalization :
    (equationExteriorEquiv B 0 0 (equationTopGenerator B 0) :
      ExteriorAlgebra B (Fin 0 → B)) = 1 := by
  simpa using equationExteriorEquiv_top B 0

theorem hypersurface_top_normalization :
    (equationExteriorEquiv B 1 1 (equationTopGenerator B 1) :
      ExteriorAlgebra B (Fin 1 → B)) = ExteriorAlgebra.ι B (Pi.basisFun B (Fin 1) 0) := by
  simpa [ExteriorAlgebra.ιMulti_succ_apply] using equationExteriorEquiv_top B 1

theorem twoEquation_top_reversal :
    (equationExteriorEquiv B 2 2 (equationTopGenerator B 2) :
      ExteriorAlgebra B (Fin 2 → B)) =
        -ExteriorAlgebra.ιMulti B 2 (Pi.basisFun B (Fin 2)) := by
  simpa using equationExteriorEquiv_top B 2

variable {B}

/-- In codimension one the actual arbitrary-matrix fundamental-class law
is multiplication by the single coefficient, with no extra sign. -/
theorem hypersurface_fundamentalClass (f g : Fin 1 → B) (r : B)
    (ha : ∀ i, g i = ∑ j : Fin 1, r * f j)
    (hf : RegularEquationFamily 1 f) (hg : RegularEquationFamily 1 g) :
    (Ext.mk₀ (equationQuotientMap f g (fun _ _ => r) ha)).comp
        (equationTopExtGenerator f hf) (zero_add 1) =
      r • equationTopExtGenerator g hg := by
  simpa using equationTopExtGenerator_matrix f g (fun _ _ => r) ha hf hg

end ArithCoh.SerreLambda.ExtEquationChange
