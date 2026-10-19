import RequestProject.Archimedean.ThetaFamily.OriginalEquationUnitOpen

/-! The complement of two literal equations, with a fixed Scheme carrier. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.ThetaFamily
variable {X : Scheme.{0}}
def originalEquationPairOpen (H H₀ : Γ(X, ⊤)) : X.Opens :=
  X.basicOpen (U := ⊤) H ⊓ X.basicOpen (U := ⊤) H₀

def originalEquationPairLeftUnit (H H₀ : Γ(X, ⊤)) :
    (Γ(X, originalEquationPairOpen H H₀))ˣ :=
  originalEquationUnit H _ inf_le_left

def originalEquationPairRightUnit (H H₀ : Γ(X, ⊤)) :
    (Γ(X, originalEquationPairOpen H H₀))ˣ :=
  originalEquationUnit H₀ _ inf_le_right
end ArithCoh.Archimedean.ThetaFamily
