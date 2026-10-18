import RequestProject.Archimedean.ComplexFibreOriginalOffPoleGreenDualMetric
import RequestProject.Archimedean.ComplexFibreOriginalGreenDualMetric

/-!
# The intrinsic off-pole metric agrees with the pole's smooth Green metric

This is the actual missing INTERFACE between the two independently built
metrics on the ORIGINAL O(p) dual sheaf. The left side is the intrinsic
off-pole Hermitian norm constructed using the original global canonical
section and normalized Green value G(p,q). The right side uses the
original regular Cartier equation's point-fibre coordinate and its
smooth positive Green quotient coefficient across p.

The Green/Cartier identity, including p, is a previously proved ANALYTIC
identity for the original global normalized Green function. The conversion
between the two norms for ALL dual-fibre vectors is the independently
proved original canonical-section/dual-evaluation algebra.

This proves equality throughout a punctured open neighborhood of p,
while retaining a positive smooth extension of the LOCAL metric at p.
It does not claim the full arbitrary-chart atlas until its own
common-refinement and pole-continuation square is verified.
No compilation was performed by request.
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

local instance originalGreenPoleAgreementTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- The original line O(p) has a globally defined off-pole Green metric,
and on a genuine principal neighborhood of p it equals the positive
smooth local Cartier-Green metric ON EVERY ORIGINAL POINT FIBRE.

The one exclusion q != p is necessary because the canonical section
trivialization vanishes at the divisor. At p, the local positive
smooth coefficient is already constructed and remains available.
No local frame, Green potential, or coefficient is a premise here. -/
theorem complexFibreOriginalGreenDualOffPole_matches_pole_metric
    (p : ComplexRationalPoint C σ) :
    let d := complexFibreOriginalPoleDatum C σ hSmooth p
    let W := (complexFibre C σ).basicOpen d.a
    let i := (complexFibre C σ).basicOpen_le d.a
    let U := complexFibrePrincipalCartierOpen C σ hSmooth p W d.a rfl
    let ψ := complexFibrePrincipalChart C σ hSmooth p W i d.a rfl d.r
    let H := complexFibreOriginalGreenPointCoefficient
      C σ hSmooth P A hConnected p
    ∃ S : Set ℂ, IsOpen S ∧ (0 : ℂ) ∈ S ∧
      ContDiffOn ℝ ∞ H S ∧
      (∀ z ∈ S, 0 < H z) ∧
      (∀ z ∈ S,
        let q := ComplexFibreAffinePoint.toComplexRationalPoint
          C σ W (ψ.symm z)
        ∀ hne : q ≠ p,
          ∀ v : GeometricComplexPointFibre (dual p.val.ker.toModules) q.val,
            letI := complexFibreOriginalOffPoleGreenDualCore
              C σ hSmooth P A hConnected p q hne
            letI : NormedAddCommGroup
                (GeometricComplexPointFibre (dual p.val.ker.toModules) q.val) :=
              InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
            ‖v‖ =
              ‖cartierGeometricPointDualCoordinates p.val.ker U
                d.equation d.regular d.ideal_eq q.val
                (complexFibrePrincipalCartierPoint_range
                  C σ hSmooth p W i d.a rfl d.r z) v‖ * H z) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let d := complexFibreOriginalPoleDatum C σ hSmooth p
  let W := (complexFibre C σ).basicOpen d.a
  let i := (complexFibre C σ).basicOpen_le d.a
  let U := complexFibrePrincipalCartierOpen C σ hSmooth p W d.a rfl
  let ψ := complexFibrePrincipalChart C σ hSmooth p W i d.a rfl d.r
  let E := complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i d.a rfl d.r
  let H := complexFibreOriginalGreenPointCoefficient C σ hSmooth P A hConnected p
  obtain ⟨S, hOpen, hZero, hSmoothH, hPositive, hGreen⟩ :=
    complexFibreOriginalGreenCanonicalSection_smooth_near_pole
      C σ hSmooth P A hConnected p
  refine ⟨S, hOpen, hZero, hSmoothH, hPositive, ?_⟩
  intro z hz q hne v
  have hpU : Set.range q.val ⊆ (U.1 : Set (complexFibre C σ)) :=
    complexFibrePrincipalCartierPoint_range C σ hSmooth p W i d.a rfl d.r z
  have hne' : q.val ≠ p.val := by
    intro he
    exact hne (Subtype.ext he)
  have hFactor :
      complexFibreOriginalOffPoleGreenValue
          C σ hSmooth P A hConnected p q =
        ‖cartierPointEquationEvaluation U q.val hpU d.equation‖ * H z := by
    change complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q =
      ‖cartierPointEquationEvaluation U q.val hpU d.equation‖ *
        complexFibreCartierGreenNormCoefficient C σ hSmooth P A hConnected p
          W i d.a rfl d.r d.equation z
    have hev := complexFibrePrincipalCartierPoint_evaluation
      C σ hSmooth p W i d.a rfl d.r z d.equation
    rw [show cartierPointEquationEvaluation U q.val hpU d.equation = _ from hev]
    exact (hGreen z hz).symm
  have hNorm := sectionCartierOffPoleGreenDualCore_norm
    (complexFibreMap C σ) p.val q.val p.property q.property hne'
    (complexFibreOriginalOffPoleGreenValue C σ hSmooth P A hConnected p q)
    (complexFibreOriginalOffPoleGreenValue_pos
      C σ hSmooth P A hConnected p q hne) v
  have hLocal := sectionCartierOffPoleGreenDual_norm_eq_local
    (complexFibreMap C σ) p.val q.val p.property q.property hne'
    U d.equation d.regular d.ideal_eq hpU
    (complexFibreOriginalOffPoleGreenValue C σ hSmooth P A hConnected p q)
    (H z) hFactor v
  refine hNorm.trans ?_
  rw [hLocal]
  unfold cartierGeometricPointDualCoordinates
  rfl

end ArithCoh.Archimedean
