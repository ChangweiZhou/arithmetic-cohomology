import RequestProject.RelativeCanonical.GeometricComplexPointDualMorphism
import RequestProject.RelativeCanonical.CartierPointInclusion

/-! The canonical section of the actual dual ideal sheaf and its genuine
point-fibre value. Its comparison with the original ideal inclusion is proved,
so a later Green norm formula concerns the original O(D) section. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules
namespace ArithCoh.RelativeCanonical
variable {X : Scheme.{0}} (I : X.IdealSheafData)

/-- The actual original ideal inclusion is a global section of its dual. -/
def cartierCanonicalDualSection : Γ(dual I.toModules, ⊤) :=
  originalModuleHomSection I.toModulesι ⊤

/-- Its value belongs to the actual point pullback of the original dual sheaf. -/
def cartierCanonicalDualPoint (p : Spec (CommRingCat.of ℂ) ⟶ X) :
    GeometricComplexPointFibre (dual I.toModules) p :=
  geometricComplexPointSection (dual I.toModules) p ⊤
    (fun _ _ => trivial) (cartierCanonicalDualSection I)

/-- The canonical global section has the same literal point value as its
restriction to any original neighbourhood. -/
theorem cartierCanonicalDualPoint_local (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (U : X.Opens) (hp : Set.range p ⊆ (U : Set X)) :
    cartierCanonicalDualPoint I p =
      geometricComplexPointSection (dual I.toModules) p U hp
        (originalModuleHomSection I.toModulesι U) := by
  have h := geometricComplexPointSection_restrict (dual I.toModules) p ⊤ U le_top hp
    (cartierCanonicalDualSection I)
  rw [cartierCanonicalDualSection] at h
  unfold dual at h
  rw [originalModuleHomSection_restrict] at h
  exact h.symm

/-- Under the evaluation-preserving comparison, the actual canonical O(D)
section becomes precisely the independently constructed point ideal inclusion. -/
theorem cartierCanonicalDualPoint_comparison
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (U : X.affineOpens) (t : Γ(X, U.1))
    (ht : t ∈ nonZeroDivisors Γ(X, U.1)) (hI : I.ideal U = Ideal.span {t})
    (hp : Set.range p ⊆ (U.1 : Set X)) :
    geometricComplexPointDualComparisonOfFrame I.toModules p U.1
      (cartierPointLift U p hp) (cartierPointLift_fac U p hp)
      (I.regularEquationSection U t hI) (I.isFrameOn_regularEquationSection U ht hI)
      (cartierCanonicalDualPoint I p) = cartierGeometricPointInclusion I p := by
  rw [cartierCanonicalDualPoint_local I p U.1 hp]
  exact geometricComplexPointDualComparisonOfFrame_morphism I.toModules p U.1
    (cartierPointLift U p hp) (cartierPointLift_fac U p hp) hp
    (I.regularEquationSection U t hI) (I.isFrameOn_regularEquationSection U ht hI)
    I.toModulesι

end ArithCoh.RelativeCanonical
