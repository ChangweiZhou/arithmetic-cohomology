module

public import RequestProject.BaseLinear.SchemeAction
public import RequestProject.ClosedImmersion.PushforwardSectionsCore

/-! Actual module-sheaf pushforward sections and restriction compatibility.
These identities apply to every scheme morphism, hence to closed immersions. -/

@[expose] public section

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
namespace ArithCoh.ClosedImmersion
variable {X Y : Scheme.{u}} (i : X ⟶ Y) (M : X.Modules)

open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.Geom

variable {R : Type u} [CommRing R]

end ArithCoh.ClosedImmersion
