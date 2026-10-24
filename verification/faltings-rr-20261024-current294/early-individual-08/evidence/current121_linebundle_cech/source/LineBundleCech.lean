module

public import RequestProject.Curves.FiniteAffineCover

@[expose] public section
noncomputable section
universe u
namespace ArithCoh.Curves
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom ArithCoh.SheafCoh
variable {X : Scheme.{u}} {κ : Type u} {W : κ → X.Opens}

variable (W) in
/-- Coordinate `0`-cochains `∏ Γ(Wᵢ, 𝒪)`. -/
abbrev CoordC0 : Type u := ∀ i, Γ(X, W i)

variable {L : X.Modules} (A : ∀ i, ModuleTrivialOn L (W i))

/-- `0`-cochains of `L` written in the local frames. -/
def frameC0 : CechC0 (X := X.toTopCat) (modAb L) W ≃+ CoordC0 W :=
  AddEquiv.piCongrRight fun i => ((A i).e (W i) le_rfl).toAddEquiv


end ArithCoh.Curves
