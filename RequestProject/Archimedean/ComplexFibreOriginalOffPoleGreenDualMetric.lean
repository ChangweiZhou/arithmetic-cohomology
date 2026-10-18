import RequestProject.RelativeCanonical.SectionCartierDualGreenOffPoleNorm
import RequestProject.Archimedean.ComplexFibreGreenOffPoleRegularity
import RequestProject.Archimedean.ComplexFibreOriginalOffPoleTrivialization

/-!
# Global off-pole Green norm on the actual complex-fibre O(p)

No original Cartier coordinates and no positive coefficient are input.
The original globally normalized multiplicative Green function supplies the
positive scalar at every q != p; the independently constructed actual
ideal-inclusion duality and canonical section supply the intrinsic O(p)
coordinate. Thus an honest positive definite Hermitian core is obtained
on the original dual ideal point fibre at EVERY off-pole original point.

The global Green function is already smooth off p; its squared weight in
the original canonical trivialization is smooth there.  This is the
off-pole component of the sought global smooth metric.

The pole extension remains in the separately constructed regularized
Cartier chart. This module does not assume that the point divisor p
descends to an arithmetic line on X, and it does not assert global
theta or determinant coherence.  Source-only until authorized checks.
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

local instance originalGreenOffPoleDualTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The exact globally normalized positive Green value for the original
pole p and an arbitrary original q != p; no auxiliary metric appears. -/
def complexFibreOriginalOffPoleGreenValue
    (p q : ComplexRationalPoint C σ) : ℝ :=
  complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q

theorem complexFibreOriginalOffPoleGreenValue_pos
    (p q : ComplexRationalPoint C σ) (hne : q ≠ p) :
    0 < complexFibreOriginalOffPoleGreenValue
        C σ hSmooth P A hConnected p q :=
  complexFibreMultiplicativeGreen_pos C σ hSmooth P A hConnected p q hne

/-- Intrinsic smooth-curve O(p)|_q Hermitian structure. The fibre is the
ACTUAL pullback of the original dual ideal sheaf. Its norm depends only
on the global canonical divisor section and the original Green value. -/
def complexFibreOriginalOffPoleGreenDualCore
    (p q : ComplexRationalPoint C σ) (hne : q ≠ p) :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre (dual p.val.ker.toModules) q.val) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  exact sectionCartierOffPoleGreenDualCore
    (complexFibreMap C σ) p.val q.val p.property q.property
    (fun h => hne (Subtype.ext h))
    (complexFibreOriginalOffPoleGreenValue C σ hSmooth P A hConnected p q)
    (complexFibreOriginalOffPoleGreenValue_pos C σ hSmooth P A hConnected p q hne)

/-- The ORIGINAL GLOBAL O(p) canonical section has genuine Hermitian
length equal to G(p,q) at EVERY off-pole point q of the complex fibre.
This is not restricted to a chosen or produced principal chart. -/
theorem complexFibreOriginalOffPoleGreenDualCore_canonical_norm
    (p q : ComplexRationalPoint C σ) (hne : q ≠ p) :
    letI := complexFibreOriginalOffPoleGreenDualCore
      C σ hSmooth P A hConnected p q hne
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (dual p.val.ker.toModules) q.val) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖cartierCanonicalDualPoint p.val.ker q.val‖ =
      complexFibreOriginalOffPoleGreenValue
        C σ hSmooth P A hConnected p q := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  exact sectionCartierOffPoleGreenDualCore_canonical_norm
    (complexFibreMap C σ) p.val q.val p.property q.property
    (fun h => hne (Subtype.ext h))
    (complexFibreOriginalOffPoleGreenValue C σ hSmooth P A hConnected p q)
    (complexFibreOriginalOffPoleGreenValue_pos C σ hSmooth P A hConnected p q hne)

/-- The squared Hermitian weight in the ORIGINAL canonical O(p)
trivialization is the square of the actual global Green function. -/
def complexFibreOriginalOffPoleGreenWeight
    (p : ComplexRationalPoint C σ) :
    ComplexRationalPoint C σ → ℝ :=
  fun q => complexFibreOriginalOffPoleGreenValue
    C σ hSmooth P A hConnected p q ^ 2

/-- No smoothness assumption is supplied: this is the already proved
genuine global Green off-pole smoothness, transported to the
canonical O(p) metric weight. -/
theorem complexFibreOriginalOffPoleGreenWeight_smooth
    (p : ComplexRationalPoint C σ) :
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℝ) ∞
      (complexFibreOriginalOffPoleGreenWeight
        C σ hSmooth P A hConnected p) ({p}ᶜ : Set (ComplexRationalPoint C σ)) := by
  letI := complexFibreChartedSpace C σ hSmooth
  have h := complexFibreMultiplicativeGreen_contMDiffOn_compl_pole
    C σ hSmooth P A hConnected p
  have hEq : complexFibreOriginalOffPoleGreenWeight C σ hSmooth P A hConnected p =
      complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p *
        complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p := by
    funext q
    simp only [complexFibreOriginalOffPoleGreenWeight,
      complexFibreOriginalOffPoleGreenValue, pow_two, Pi.mul_apply]
  rw [hEq]
  exact h.mul h

/-- Strict positivity of the original squared line-metric weight
at all off-pole points; this excludes the zero of the canonical
section but NOT a zero of the actual fibre itself. -/
theorem complexFibreOriginalOffPoleGreenWeight_pos
    (p q : ComplexRationalPoint C σ) (hne : q ≠ p) :
    0 < complexFibreOriginalOffPoleGreenWeight
      C σ hSmooth P A hConnected p q :=
  sq_pos_of_pos
    (complexFibreOriginalOffPoleGreenValue_pos
      C σ hSmooth P A hConnected p q hne)

end ArithCoh.Archimedean
