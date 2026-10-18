import RequestProject.Archimedean.H1BaseChange.AffinePullbackSections
import RequestProject.Archimedean.AffineModuleSectionComparison
import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-! Named actual sheaf objects in the canonical affine-open pullback square.
These definitions only fix the representation of the six original objects;
they introduce no module, map, or compatibility assumption. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
universe u

def source {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
    (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    (Spec Γ(X, f ⁻¹ᵁ U)).Modules :=
  ((Scheme.Modules.pullback f).obj N).restrict hV.fromSpec

def localPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
    (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    (Spec Γ(X, f ⁻¹ᵁ U)).Modules :=
  (Scheme.Modules.pullback hV.fromSpec).obj ((Scheme.Modules.pullback f).obj N)

def compositePullback {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
    (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    (Spec Γ(X, f ⁻¹ᵁ U)).Modules :=
  (Scheme.Modules.pullback (hV.fromSpec ≫ f)).obj N

def affineCompositePullback {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
    (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    (Spec Γ(X, f ⁻¹ᵁ U)).Modules :=
  (Scheme.Modules.pullback (Spec.map (f.app U) ≫ hU.fromSpec)).obj N

def affineIteratedPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
    (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    (Spec Γ(X, f ⁻¹ᵁ U)).Modules :=
  (Scheme.Modules.pullback (Spec.map (f.app U))).obj
    ((Scheme.Modules.pullback hU.fromSpec).obj N)

def target {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
    (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) :
    (Spec Γ(X, f ⁻¹ᵁ U)).Modules :=
  (Scheme.Modules.pullback (Spec.map (f.app U))).obj (N.restrict hU.fromSpec)

end ArithCoh.Archimedean.H1BaseChange.AffineOpenPullbackStages
