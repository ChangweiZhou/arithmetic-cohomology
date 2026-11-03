module

public import RequestProject.BaseLinear.SchemeActionCore

@[expose] public section
noncomputable section
universe u
namespace ArithCoh.Curves
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh
variable {X : Scheme.{u}} {R : Type u} [CommRing R]
variable (φ : R →+* Γ(X, ⊤))

/-- `Γ(W, 𝒪_X)` as an `R`-module through `φ`. -/
def ΓR (_φ : R →+* Γ(X, ⊤)) (W : X.Opens) : Type u := Γ(X, W)

instance (W : X.Opens) : CommRing (ΓR φ W) := inferInstanceAs (CommRing Γ(X, W))
instance (W : X.Opens) : Algebra R (ΓR φ W) := (baseSecHom φ W).toAlgebra

lemma ΓR_smul_def {W : X.Opens} (r : R) (a : ΓR φ W) :
    r • a = (@HMul.hMul _ _ _ instHMul (baseSec φ W r) a : Γ(X, W)) := rfl


end ArithCoh.Curves
