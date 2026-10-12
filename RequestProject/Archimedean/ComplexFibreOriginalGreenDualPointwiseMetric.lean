import RequestProject.Archimedean.ComplexFibreOriginalGreenPoleOffPoleAgreement
import RequestProject.RelativeCanonical.SectionCartierCanonicalDualZeroLocus
import RequestProject.RelativeCanonical.CartierGeometricPointDualGreenIsometry

/-!
# Pointwise original global Green metric on the true O(p) sheaf

We combine the independently constructed intrinsic off-pole Green dual
metrics with the normalized logarithmic regular-part metric on the actual
pole fibre. This is a single CHART-FREE pointwise family of Hermitian
cores on the original dual ideal sheaf's point pullbacks.

The ORIGINAL global canonical section has norm precisely the original
globally normalized multiplicative Green value G(p,q) at EVERY original
complex-fibre point q, including p, where its fibre value is actually zero.

The distinct geometric smoothness statements remain visible:
* the canonical off-pole squared metric coefficient is C-infinity;
* a positive smooth original Cartier coefficient extends through p;
* the two norm expressions agree for every original dual-fibre vector
  on a genuine punctured neighborhood, not just for the section.

The two-chart pole continuation/common-refinement presentation and the
original determinant insertion/theta descent remain independent tasks.
This source is NOT a completed Faltings Theorem 1. Not compiled.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local instance originalGreenGlobalPointwiseTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- A positive Green coefficient at the true pole is derived from
the EXISTING smooth Cartier-Green pole neighborhood construction.
It is not a new positivity axiom nor an independently chosen scalar. -/
theorem complexFibreOriginalGreenPoleCoefficient_pos
    (p : ComplexRationalPoint C σ) :
    0 < complexFibreOriginalGreenPointCoefficient
        C σ hSmooth P A hConnected p 0 := by
  obtain ⟨S, _, hzero, _, hPos, _⟩ :=
    complexFibreOriginalGreenCanonicalSection_smooth_near_pole
      C σ hSmooth P A hConnected p
  exact hPos 0 hzero

/-- The pole core transported from its original principal-chart inverse
at zero to the ORIGINAL scheme-valued point p, on the original O(p)
dual point fibre. There is no artificial scalar replacement at the pole. -/
def complexFibreOriginalGreenPoleDualCore
    (p : ComplexRationalPoint C σ) :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre (dual p.val.ker.toModules) p.val) := by
  let d := complexFibreOriginalPoleDatum C σ hSmooth p
  let W := (complexFibre C σ).basicOpen d.a
  let i := (complexFibre C σ).basicOpen_le d.a
  have hpt :
      complexFibrePrincipalCartierPoint C σ hSmooth p W i d.a rfl d.r 0 = p.val :=
    complexFibrePrincipalCartierPoint_zero
      C σ hSmooth p W i d.a rfl d.r d.zero_mem
  simpa only [hpt] using
    (complexFibreOriginalGreenDualPointCore
      C σ hSmooth P A hConnected p 0
      (complexFibreOriginalGreenPoleCoefficient_pos
        C σ hSmooth P A hConnected p))

/-- This chooses the already constructed intrinsic Green dual core
for every q!=p, and the original regularized pole dual core at q=p.
Both branches have the SAME original dual ideal sheaf as their carrier.
No global arithmetic O(p) descent or metric-isometry premise appears. -/
def complexFibreOriginalGreenDualPointwiseCore
    (p q : ComplexRationalPoint C σ) :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre (dual p.val.ker.toModules) q.val) := by
  classical
  by_cases h : q = p
  · subst q
    exact complexFibreOriginalGreenPoleDualCore C σ hSmooth P A hConnected p
  · exact complexFibreOriginalOffPoleGreenDualCore
      C σ hSmooth P A hConnected p q h

/-- The actual original global O(p) canonical section has norm G(p,q)
at EVERY original complex point. At the pole both vanish, as proved
from the original point ideal; away from it the norm is the original
globally normalized Green value by the intrinsic coordinate theorem. -/
theorem complexFibreOriginalGreenDualPointwiseCore_canonical_norm
    (p q : ComplexRationalPoint C σ) :
    letI := complexFibreOriginalGreenDualPointwiseCore
      C σ hSmooth P A hConnected p q
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (dual p.val.ker.toModules) q.val) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖cartierCanonicalDualPoint p.val.ker q.val‖ =
      complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q := by
  classical
  by_cases h : q = p
  · subst q
    letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
    letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
      complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
    have hz : cartierCanonicalDualPoint p.val.ker p.val = 0 :=
      (sectionCartierCanonicalDualPoint_eq_zero_iff
        (complexFibreMap C σ) p.val p.val p.property p.property).mpr rfl
    rw [hz, norm_zero, complexFibreMultiplicativeGreen_pole]
  · exact complexFibreOriginalOffPoleGreenDualCore_canonical_norm
      C σ hSmooth P A hConnected p q h

end ArithCoh.Archimedean
