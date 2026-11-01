import RequestProject.RelativeCanonical.CartierCanonicalDualCoordinates

/-!
# The original canonical O(p) section vanishes at the original point

The canonical section is already the GLOBAL section supplied by the original
ideal inclusion.  Its value in the genuine point pullback of the dual
sheaf vanishes at the divisor point, by the original scheme-valued
kernel ideal.  This is not the false statement that the original
ideal point fibre vanishes: its frame is still nonzero.

This source ports and narrows the retained
`docs/Faltings/unverified-work-20261012/.../CartierCanonicalDualAtPole.lean.txt`
draft.  Its compilation status remains unverified by request.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (U : X.affineOpens) (t : Γ(X, U.1))
  (ht : t ∈ nonZeroDivisors Γ(X, U.1))
  (hI : p.ker.ideal U = Ideal.span {t})
  (hp : Set.range p ⊆ (U.1 : Set X))

include hI in
/-- An original Cartier generator belonging to the original point's
kernel has literally zero value under the original point-scheme map. -/
theorem cartierPointKernelEquation_evaluation_zero :
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
      (p.appLE U.1 ⊤ (fun x _ => hp ⟨x, rfl⟩) t) = 0 := by
  have hm : t ∈ p.ker.ideal U := by
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton t)
  have hz : p.app U.1 t = 0 := p.ideal_ker_le U hm
  change (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    ((Spec (CommRingCat.of ℂ)).presheaf.map
      (homOfLE (show ⊤ ≤ p ⁻¹ᵁ U.1 from fun x _ => hp ⟨x, rfl⟩)).op
      (p.app U.1 t)) = 0
  rw [hz, map_zero, map_zero]

include U t ht hI hp in
/-- Vanishing in the ACTUAL original dual-sheaf point fibre. The ideal
fibre itself remains a nonzero one-dimensional line. -/
theorem cartierCanonicalDualPoint_at_pole :
    cartierCanonicalDualPoint p.ker p = 0 := by
  let c := geometricComplexPointDualFrameCoordinates p.ker.toModules p U.1
    (cartierPointLift U p hp) (cartierPointLift_fac U p hp)
    (p.ker.regularEquationSection U t hI)
    (p.ker.isFrameOn_regularEquationSection U ht hI)
  apply c.injective
  rw [c.map_zero]
  exact (cartierCanonicalDualPoint_coordinates p.ker p U t ht hI hp).trans
    (cartierPointKernelEquation_evaluation_zero p U t hI hp)

end ArithCoh.RelativeCanonical
