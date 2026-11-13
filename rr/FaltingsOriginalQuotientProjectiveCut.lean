import FaltingsRiemannRochBaseChange
import RequestProject.DRR.Divisor.RelativeCartierCore
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.EquationalCriterion
import RequestProject.DRR.Divisor.NormLineProjectiveGeometricCore
/- Narrow accepted NormLineProjective prefix through H0_projective.
Imports narrowed; source-only, not yet compiled. No new general theorem.
Only H0_projective uses the existing Mathlib finite-presentation and flat-projective
lemmas directly in place of its unavailable convenience helper. -/
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom

namespace ArithCoh.DRR.Divisor

variable {R : Type} [CommRing R] [IsDomain R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  (E : RelEffCartierDivisor p)

variable [IsDedekindDomain R]

end ArithCoh.DRR.Divisor

