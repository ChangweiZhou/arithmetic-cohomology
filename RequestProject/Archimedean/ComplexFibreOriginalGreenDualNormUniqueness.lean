import RequestProject.Archimedean.ComplexFibreOriginalOffPoleGreenDualMetric
import RequestProject.RelativeCanonical.SectionCartierDualOffPole
import Mathlib.Analysis.Normed.Module.Basic

/-!
# The original O(p) Green metric is UNIQUELY forced on every off-pole fibre

The true original dual ideal fibre O(p)|_q has an intrinsic canonical
section when q != p. The already-constructed geometric dual-coordinate
linear equivalence identifies that section with 1 in ℂ; it therefore
spans the WHOLE original fibre. The original normalized global Green
function G(p,q) is strictly positive off the pole.

Previously one specific positive Hermitian core with canonical-section
norm G(p,q) was constructed, and its Cartier-frame transition laws were
proved. Here we establish uniqueness: ANY scalar-compatible norm
function on the SAME original fibre which assigns the genuine global
Green value to the actual canonical section is forced to agree on
EVERY fibre vector with the coordinate formula
    N(v) = ||coordinate(v)|| * G(p,q).

This is a geometric original-object theorem; neither a new fibre
carrier nor a second normalization is supplied. It uses only
the genuine original dual evaluation equivalence and its existing
canonical-section coordinate theorem.

The theorem does NOT construct a new global smooth Hermitian
line-bundle atlas or identify the supplied area with Faltings's
canonical Bergman/Hodge form. Pole continuation uniqueness was
proved separately in iteration 79.

Source candidate U; no Lean/Lake/CI/kernel certification.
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

local instance greenDualNormUniquenessPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The ACTUAL original O(p)|_q canonical dual point section spans
its true geometric complex fibre off the pole, with coefficient
given by the previously constructed intrinsic Cartier coordinate.
This is not an abstract rank-one line chosen for convenience. -/
theorem complexFibreOriginalDualOffPole_canonical_spans
    (p q : ComplexRationalPoint C σ) (hne : q ≠ p)
    (v : GeometricComplexPointFibre (dual p.val.ker.toModules) q.val) :
    letI : IsProper (complexFibreMap C σ) :=
      complexFibreMap_isProper C σ
    letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
      complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
    v =
      (sectionCartierDualOffPoleCoordinate
        (complexFibreMap C σ) p.val q.val p.property q.property
        (fun h => hne (Subtype.ext h)) v) •
        cartierCanonicalDualPoint p.val.ker q.val := by
  letI : IsProper (complexFibreMap C σ) :=
    complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let c := sectionCartierDualOffPoleCoordinate
    (complexFibreMap C σ) p.val q.val p.property q.property
    (fun h => hne (Subtype.ext h))
  let s := cartierCanonicalDualPoint p.val.ker q.val
  have hs : c s = (1 : ℂ) :=
    sectionCartierDualOffPoleCoordinate_canonical
      (complexFibreMap C σ) p.val q.val p.property q.property
      (fun h => hne (Subtype.ext h))
  apply c.injective
  change c v = c ((c v) • s)
  rw [c.map_smul, hs, smul_eq_mul, mul_one]

/-- The original globally normalized Green value fixes the ENTIRE
O(p)|_q norm, once scalar compatibility and its value on the
ACTUAL canonical section are given.

All vectors are in the original sheaf-pullback fibre; the Green
value is produced by the existing original complex curve, and
the coordinate is the independently constructed Cartier isomorphism.
No curvature or determinant insertion hypothesis is assumed. -/
theorem complexFibreOriginalOffPoleGreenNorm_forced
    (p q : ComplexRationalPoint C σ) (hne : q ≠ p)
    (N : GeometricComplexPointFibre (dual p.val.ker.toModules) q.val → ℝ)
    (hScalar : ∀ (a : ℂ)
      (v : GeometricComplexPointFibre (dual p.val.ker.toModules) q.val),
        N (a • v) = ‖a‖ * N v)
    (hCanonical :
      N (cartierCanonicalDualPoint p.val.ker q.val) =
        complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q)
    (v : GeometricComplexPointFibre (dual p.val.ker.toModules) q.val) :
    letI : IsProper (complexFibreMap C σ) :=
      complexFibreMap_isProper C σ
    letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
      complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
    N v =
      ‖sectionCartierDualOffPoleCoordinate
        (complexFibreMap C σ) p.val q.val p.property q.property
        (fun h => hne (Subtype.ext h)) v‖ *
        complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q := by
  letI : IsProper (complexFibreMap C σ) :=
    complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let c := sectionCartierDualOffPoleCoordinate
    (complexFibreMap C σ) p.val q.val p.property q.property
    (fun h => hne (Subtype.ext h))
  let s := cartierCanonicalDualPoint p.val.ker q.val
  have hv : v = c v • s :=
    complexFibreOriginalDualOffPole_canonical_spans C σ hSmooth
      p q hne v
  calc
    N v = N (c v • s) := congrArg N hv
    _ = ‖c v‖ * N s := hScalar (c v) s
    _ = ‖c v‖ *
        complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q := by
      rw [hCanonical]

end ArithCoh.Archimedean
