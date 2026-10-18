import RequestProject.Archimedean.ComplexFibreOriginalGreenSwapFibreIsometry
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleDiagonalSwap

/-!
# Original Green point-fibre transposition: involution and uniqueness

The original off-diagonal isometry O(p)|_q ≃ O(q)|_p was
constructed with genuine dual Cartier fibres and actual global
Green reciprocity. The *group-action* descent of determinant
insertions also requires coherence of this map with a second
transposition. An arbitrary isometry between one-dimensional
fibres is not canonical until its value on the genuine
Cartier canonical section is fixed.

This source establishes:
* reversing p,q gives exactly the inverse linear equivalence,
  not just a scalar multiple;
* any complex-linear map between the ORIGINAL two fibres
  mapping the genuine canonical section to the genuine
  canonical section is this same equivalence.

The proof uses the independently constructed actual
off-pole Cartier coordinates, their canonical-section
coordinate 1 and the previously proved fact that that
section spans its true original geometric fibre.

The diagonal branch of the original universal double has
a separate scheme-theoretic swap-equals-identity theorem
(ComplexFibreOriginalOrderedUniversalDoubleDiagonalSwap).
Its analytic jet/residue norm comparison is still missing:
the present off-diagonal coherence alone is not theta
or determinant insertion descent. Source U, no Lean build.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The actual original Green swap is INVOLUTIVE as a linear
equivalence of the two distinct O(p) point-fibre carriers.
There is no unidentified unit scalar in the composite. -/
theorem complexFibreOriginalGreenOffPoleSwapEquiv_symm
    (p q : ComplexRationalPoint C σ) (hne : p ≠ q) :
    (complexFibreOriginalGreenOffPoleSwapEquiv
      C σ hSmooth P A hConnected p q hne).symm =
    complexFibreOriginalGreenOffPoleSwapEquiv
      C σ hSmooth P A hConnected q p (Ne.symm hne) := by
  letI : IsProper (complexFibreMap C σ) :=
    complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let cpq := sectionCartierDualOffPoleCoordinate
    (complexFibreMap C σ) p.val q.val p.property q.property
    (fun h => hne (Subtype.ext h).symm)
  let cqp := sectionCartierDualOffPoleCoordinate
    (complexFibreMap C σ) q.val p.val q.property p.property
    (fun h => hne (Subtype.ext h))
  apply LinearEquiv.ext
  intro v
  change (cpq.trans cqp.symm).symm v =
    (cqp.trans cpq.symm) v
  simp

/-- The canonical section uniquely determines the ORIGINAL
Green transposition on every fibre vector. The condition on
the canonical section is not a chosen frame normalization:
it is the actual global Cartier inclusion evaluated at
the two distinct original complex points. -/
theorem complexFibreOriginalGreenOffPoleSwapEquiv_unique
    (p q : ComplexRationalPoint C σ) (hne : p ≠ q)
    (u : GeometricComplexPointFibre
      (dual p.val.ker.toModules) q.val →ₗ[ℂ]
        GeometricComplexPointFibre (dual q.val.ker.toModules) p.val)
    (hSection : u (cartierCanonicalDualPoint p.val.ker q.val) =
      cartierCanonicalDualPoint q.val.ker p.val) :
    u = (complexFibreOriginalGreenOffPoleSwapEquiv
      C σ hSmooth P A hConnected p q hne).toLinearMap := by
  letI : IsProper (complexFibreMap C σ) :=
    complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let cpq := sectionCartierDualOffPoleCoordinate
    (complexFibreMap C σ) p.val q.val p.property q.property
    (fun h => hne (Subtype.ext h).symm)
  let s := cartierCanonicalDualPoint p.val.ker q.val
  let e := complexFibreOriginalGreenOffPoleSwapEquiv
    C σ hSmooth P A hConnected p q hne
  have he : e s = cartierCanonicalDualPoint q.val.ker p.val :=
    complexFibreOriginalGreenOffPoleSwapEquiv_canonical
      C σ hSmooth P A hConnected p q hne
  apply LinearMap.ext
  intro v
  have hv : v = cpq v • s :=
    complexFibreOriginalDualOffPole_canonical_spans
      C σ hSmooth P A hConnected p q (Ne.symm hne) v
  calc
    u v = u (cpq v • s) := by rw [hv]
    _ = cpq v • u s := u.map_smul (cpq v) s
    _ = cpq v • e s := by rw [hSection, he]
    _ = e (cpq v • s) := (e.map_smul (cpq v) s).symm
    _ = e v := by rw [← hv]

end ArithCoh.Archimedean
