import RequestProject.RelativeCanonical.SectionCartierDualOffPole
import RequestProject.RelativeCanonical.CartierCanonicalDualAtPole
import RequestProject.RelativeCanonical.SectionCartierGeometricPointAt

/-!
# The original global canonical O(p) section has exactly the pole as zero set

The point-wise divisor assertion is established on the ACTUAL original
dual ideal sheaf, with no abstract chosen section, chosen zero locus, or
independent scalar coordinate. Off p, the already proved intrinsic
dual coordinate sends the canonical section to 1, hence it is nonzero.
At p, the original geometric Cartier equation is produced from the
smooth separated curve, and the original kernel calculation makes the
same global dual section zero in its genuine point pullback.

This supplies the geometric zero set required for defining the
off-pole Green quotient and patching it across p. It does not by
itself show that its full Cartier zero *scheme* has multiplicity one:
the local regular equation/simple-zero sources supply that separately.
No Lean compilation has been performed in this iteration.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}}
  (f : X ⟶ Spec (CommRingCat.of ℂ))
  [IsSeparated f] [SmoothOfRelativeDimension 1 f]
  (p q : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _)

include f hp hq in
/-- The global O(p) canonical section is nonzero in the true
point pullback at every point distinct from its original pole. -/
theorem sectionCartierCanonicalDualPoint_ne_zero_of_ne
    (hne : q ≠ p) :
    cartierCanonicalDualPoint p.ker q ≠ 0 := by
  intro hs
  have hunit :=
    sectionCartierDualOffPoleCoordinate_canonical f p q hp hq hne
  rw [hs, map_zero] at hunit
  exact zero_ne_one hunit

include f hp hq in
/-- An intrinsic, equation-free characterization of the original
canonical dual section's zero set on all complex-valued points.
The geometric point-ideal frame, not a hypothetical global parameter,
supplies its vanishing at p. -/
theorem sectionCartierCanonicalDualPoint_eq_zero_iff :
    cartierCanonicalDualPoint p.ker q = 0 ↔ q = p := by
  constructor
  · intro h
    by_contra hne
    exact (sectionCartierCanonicalDualPoint_ne_zero_of_ne
      f p q hp hq hne) h
  · intro h
    subst q
    obtain ⟨V, hV, hpV, _⟩ := exists_isAffineOpen_mem_and_subset
      (U := (⊤ : X.Opens)) (x := p default) (by simp)
    obtain ⟨a, t, ht, hI, hpOpen, _⟩ :=
      sectionCartierGeometricPointFrame_exists_at
        f p hp p ⟨V, hV⟩ hpV
    exact cartierCanonicalDualPoint_at_pole p
      (X.affineBasicOpen a) t ht hI hpOpen

end ArithCoh.RelativeCanonical
