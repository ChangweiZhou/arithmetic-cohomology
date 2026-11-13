import RequestProject.RelativeCanonical.SectionCartierDualOffPole
import RequestProject.RelativeCanonical.CartierCanonicalDualCoordinates
import RequestProject.RelativeCanonical.GeometricFibreWeightedHermitian

/-!
# Intrinsic O(p) Green metric away from the original pole

This is the *actual* dual of the original ideal sheaf, not a free scalar
proxy.  The genuine global canonical section gives a distinguished vector
in each off-pole point fibre; its already checked intrinsic coordinate is 1.

A strictly positive Green value g(p,q) therefore determines a unique
Hermitian norm with length g(p,q) on that original section.  The local
Cartier-coordinate formula is derived from this intrinsic coordinate and
the previously checked original canonical-section equation.  This
identifies the norm in ANY genuine local regular Cartier frame when the
local Green factorization is available.  No metric descent is assumed.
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
  (hne : q ≠ p)

/-- An actual positive Hermitian structure on O(p)|_q for q ≠ p,
determined by the intrinsic canonical-section frame and a scalar
Green value g. The reciprocal weighting compensates for the convention
of geometricFibreWeightedHermitianCore. -/
def sectionCartierOffPoleGreenDualCore
    (g : ℝ) (hg : 0 < g) :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre (dual p.ker.toModules) q) :=
  geometricFibreWeightedHermitianCore (dual p.ker.toModules) q
    (sectionCartierDualOffPoleCoordinate f p q hp hq hne)
    g⁻¹ (inv_pos.mpr hg)

/-- The actual off-pole Hermitian norm is the modulus of the
canonical-section coordinate multiplied by the Green value. -/
theorem sectionCartierOffPoleGreenDualCore_norm
    (g : ℝ) (hg : 0 < g)
    (v : GeometricComplexPointFibre (dual p.ker.toModules) q) :
    letI := sectionCartierOffPoleGreenDualCore f p q hp hq hne g hg
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (dual p.ker.toModules) q) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖v‖ =
      ‖sectionCartierDualOffPoleCoordinate f p q hp hq hne v‖ * g := by
  simpa only [sectionCartierOffPoleGreenDualCore, div_inv_eq_mul] using
    (geometricFibreWeightedHermitianCore_norm
      (dual p.ker.toModules) q
      (sectionCartierDualOffPoleCoordinate f p q hp hq hne)
      g⁻¹ (inv_pos.mpr hg) v)

/-- The length of the actual GLOBAL original canonical section of
O(p) is exactly g, rather than an arbitrary unit or scalar frame. -/
theorem sectionCartierOffPoleGreenDualCore_canonical_norm
    (g : ℝ) (hg : 0 < g) :
    letI := sectionCartierOffPoleGreenDualCore f p q hp hq hne g hg
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (dual p.ker.toModules) q) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖cartierCanonicalDualPoint p.ker q‖ = g := by
  rw [sectionCartierOffPoleGreenDualCore_norm
    f p q hp hq hne g hg (cartierCanonicalDualPoint p.ker q),
    sectionCartierDualOffPoleCoordinate_canonical]
  simp

variable
  (U : X.affineOpens) (t : Γ(X, U.1))
  (ht : t ∈ nonZeroDivisors Γ(X, U.1))
  (hI : p.ker.ideal U = Ideal.span {t})
  (hqU : Set.range q ⊆ (U.1 : Set X))

/-- The intrinsic off-pole coordinate recovers the ORIGINAL dual Cartier
frame coordinate by multiplying by the actual equation evaluation at q.
This is proved by expanding each vector in the global canonical-section
basis. The equation/frame comparison is not taken as a hypothesis. -/
theorem sectionCartierDualOffPole_local_coordinates
    (v : GeometricComplexPointFibre (dual p.ker.toModules) q) :
    geometricComplexPointDualFrameCoordinates p.ker.toModules q U.1
        (cartierPointLift U q hqU) (cartierPointLift_fac U q hqU)
        (p.ker.regularEquationSection U t hI)
        (p.ker.isFrameOn_regularEquationSection U ht hI) v =
      cartierPointEquationEvaluation U q hqU t *
        sectionCartierDualOffPoleCoordinate f p q hp hq hne v := by
  let c := sectionCartierDualOffPoleCoordinate f p q hp hq hne
  let s := cartierCanonicalDualPoint p.ker q
  have hs : c s = 1 :=
    sectionCartierDualOffPoleCoordinate_canonical f p q hp hq hne
  have hv : v = c v • s := by
    apply c.injective
    rw [c.map_smul, hs, smul_eq_mul, mul_one]
  rw [hv, _root_.map_smul, smul_eq_mul]
  have hc := cartierCanonicalDualPoint_coordinates p.ker q U t ht hI hqU
  change
    geometricComplexPointDualFrameCoordinates p.ker.toModules q U.1
      (cartierPointLift U q hqU) (cartierPointLift_fac U q hqU)
      (p.ker.regularEquationSection U t hI)
      (p.ker.isFrameOn_regularEquationSection U ht hI) s =
        (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
          (q.appLE U.1 ⊤ (fun x _ => hqU ⟨x, rfl⟩) t) at hc
  rw [hc, ← cartierPointEquationEvaluation_eq_appLE U q hqU t]
  change c v * cartierPointEquationEvaluation U q hqU t =
    cartierPointEquationEvaluation U q hqU t * c (c v • s)
  rw [c.map_smul, hs, smul_eq_mul, mul_one]
  exact mul_comm _ _

/-- The global Green norm agrees with ANY original local Cartier norm
whose positive local coefficient H satisfies the *actual* Green
factorization g=|t(q)|H.  This is an identity for ALL fibre vectors,
not just the canonical section, and not a metric compatibility axiom. -/
theorem sectionCartierOffPoleGreenDual_norm_eq_local
    (g H : ℝ)
    (hGreen : g = ‖cartierPointEquationEvaluation U q hqU t‖ * H)
    (v : GeometricComplexPointFibre (dual p.ker.toModules) q) :
    ‖sectionCartierDualOffPoleCoordinate f p q hp hq hne v‖ * g =
      ‖geometricComplexPointDualFrameCoordinates p.ker.toModules q U.1
        (cartierPointLift U q hqU) (cartierPointLift_fac U q hqU)
        (p.ker.regularEquationSection U t hI)
        (p.ker.isFrameOn_regularEquationSection U ht hI) v‖ * H := by
  rw [sectionCartierDualOffPole_local_coordinates
    f p q hp hq hne U t ht hI hqU v, norm_mul, hGreen]
  ring

end ArithCoh.RelativeCanonical
