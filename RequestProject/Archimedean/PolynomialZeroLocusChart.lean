module

public import RequestProject.Archimedean.PolynomialComplementImplicit
public import RequestProject.Archimedean.ImplicitZeroSliceChart
public import RequestProject.Archimedean.PresentationPointHomeomorph
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-!
# Actual local charts on polynomial relation-zero loci

The complementary polynomial implicit theorem supplies an ambient partial
homeomorphism. Its literal zero slice is identified with the relations of the
actual presentation. Restriction to the open analytic locus of the chosen
inverse yields a genuine open chart with analytic inverse coordinates on its
whole target. The accepted point homeomorphism transfers this chart to actual
complex algebra points. A target of ℂ requires an actual dimension-one witness.

No manifold instance, global scheme-point topology, affine-overlap assertion,
or atlas gluing is supplied here.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {S ι σ : Type*} [CommRing S] [Algebra ℂ S]
variable [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

/-- The ambient chart's zero slice is the actual presentation relation-zero locus. -/
def presentationZeroSliceHomeomorph (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (x : S →ₐ[ℂ] ℂ) :
    PresentationZeroLocus P.toPresentation ≃ₜ ImplicitZeroSlice (presentationAmbientChart P x) :=
  Homeomorph.setCongr (by
    ext z
    change (∀ j, eval z (P.relation j) = 0) ↔ (presentationAmbientChart P x z).2 = 0
    rw [presentationAmbientChart_apply]
    exact ⟨fun hz => funext hz, fun hz j => congrFun hz j⟩)

/-- The known actual point supplies the legitimate off-target inverse fallback. -/
def presentationZeroSliceCenter (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (x : S →ₐ[ℂ] ℂ) : ImplicitZeroSlice (presentationAmbientChart P x) :=
  presentationZeroSliceHomeomorph P x (presentationToZeroLocus P.toPresentation ⟨x⟩)

/-- The zero-locus chart before the final analytic-target restriction. -/
def presentationZeroLocusChartRaw (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (x : S →ₐ[ℂ] ℂ) :
    OpenPartialHomeomorph (PresentationZeroLocus P.toPresentation)
      (PresentationComplement P.toPreSubmersivePresentation → ℂ) :=
  (presentationZeroSliceHomeomorph P x).transOpenPartialHomeomorph
    (implicitZeroSliceChart (presentationAmbientChart P x) (presentationZeroSliceCenter P x))

@[simp]
theorem presentationZeroLocusChartRaw_source
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    (presentationZeroLocusChartRaw P x).source =
      {z | z.val ∈ (presentationAmbientChart P x).source} := rfl

@[simp]
theorem presentationZeroLocusChartRaw_target
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    (presentationZeroLocusChartRaw P x).target =
      {u | (u, 0) ∈ (presentationAmbientChart P x).target} := rfl

theorem presentationZeroLocusChartRaw_apply
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ)
    (z : PresentationZeroLocus P.toPresentation) :
    presentationZeroLocusChartRaw P x z =
      (presentationCoordinateSplit P.toPreSubmersivePresentation
        (z.val - presentationPoint P.toPreSubmersivePresentation x)).1 := by
  change (presentationAmbientChart P x z.val).1 = _
  rw [presentationAmbientChart_apply]

theorem presentationZeroLocusChartRaw_symm_apply_val
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ)
    {u : PresentationComplement P.toPreSubmersivePresentation → ℂ}
    (hu : (u, 0) ∈ (presentationAmbientChart P x).target) :
    ((presentationZeroLocusChartRaw P x).symm u).val = presentationCoordinateInverse P x u :=
  implicitZeroSliceChart_symm_apply_val (presentationAmbientChart P x)
    (presentationZeroSliceCenter P x) hu

theorem presentationZeroLocusChartRaw_center_mem_source
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    presentationToZeroLocus P.toPresentation ⟨x⟩ ∈ (presentationZeroLocusChartRaw P x).source :=
  presentationAmbientChart_center_mem_source P x

@[simp]
theorem presentationZeroLocusChartRaw_center
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    presentationZeroLocusChartRaw P x (presentationToZeroLocus P.toPresentation ⟨x⟩) = 0 := by
  change (presentationAmbientChart P x
    (presentationPoint P.toPreSubmersivePresentation x)).1 = 0
  rw [presentationAmbientChart_center]
  rfl

/-- Restrict to the open analytic locus of the actual coordinate inverse. -/
def presentationZeroLocusChart (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (x : S →ₐ[ℂ] ℂ) :
    OpenPartialHomeomorph (PresentationZeroLocus P.toPresentation)
      (PresentationComplement P.toPreSubmersivePresentation → ℂ) :=
  ((presentationZeroLocusChartRaw P x).symm.restrOpen
    {u | AnalyticAt ℂ (presentationCoordinateInverse P x) u}
    (isOpen_analyticAt ℂ (presentationCoordinateInverse P x))).symm

theorem presentationZeroLocusChart_source
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    (presentationZeroLocusChart P x).source =
      (presentationZeroLocusChartRaw P x).source ∩
        (presentationZeroLocusChartRaw P x) ⁻¹'
          {u | AnalyticAt ℂ (presentationCoordinateInverse P x) u} := rfl

theorem presentationZeroLocusChart_target
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    (presentationZeroLocusChart P x).target =
      {u | (u, 0) ∈ (presentationAmbientChart P x).target} ∩
        {u | AnalyticAt ℂ (presentationCoordinateInverse P x) u} := rfl

theorem presentationZeroLocusChart_apply
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ)
    (z : PresentationZeroLocus P.toPresentation) :
    presentationZeroLocusChart P x z =
      (presentationCoordinateSplit P.toPreSubmersivePresentation
        (z.val - presentationPoint P.toPreSubmersivePresentation x)).1 :=
  presentationZeroLocusChartRaw_apply P x z

theorem presentationZeroLocusChart_symm_apply_val
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ)
    {u : PresentationComplement P.toPreSubmersivePresentation → ℂ}
    (hu : u ∈ (presentationZeroLocusChart P x).target) :
    ((presentationZeroLocusChart P x).symm u).val = presentationCoordinateInverse P x u :=
  presentationZeroLocusChartRaw_symm_apply_val P x hu.1

theorem presentationZeroLocusChart_center_mem_source
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    presentationToZeroLocus P.toPresentation ⟨x⟩ ∈ (presentationZeroLocusChart P x).source := by
  refine ⟨presentationZeroLocusChartRaw_center_mem_source P x, ?_⟩
  change AnalyticAt ℂ (presentationCoordinateInverse P x)
    (presentationZeroLocusChartRaw P x (presentationToZeroLocus P.toPresentation ⟨x⟩))
  rw [presentationZeroLocusChartRaw_center]
  exact analyticAt_presentationCoordinateInverse P x

@[simp]
theorem presentationZeroLocusChart_center
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    presentationZeroLocusChart P x (presentationToZeroLocus P.toPresentation ⟨x⟩) = 0 :=
  presentationZeroLocusChartRaw_center P x

theorem presentationZeroLocusChart_zero_mem_target
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    0 ∈ (presentationZeroLocusChart P x).target := by
  simpa only [presentationZeroLocusChart_center] using
    (presentationZeroLocusChart P x).map_source (presentationZeroLocusChart_center_mem_source P x)

/-- Both inverse identities hold on the actual open source and target. -/
theorem presentationZeroLocusChart_left_inv
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ)
    {z : PresentationZeroLocus P.toPresentation}
    (hz : z ∈ (presentationZeroLocusChart P x).source) :
    (presentationZeroLocusChart P x).symm (presentationZeroLocusChart P x z) = z :=
  (presentationZeroLocusChart P x).left_inv hz

theorem presentationZeroLocusChart_right_inv
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ)
    {u : PresentationComplement P.toPreSubmersivePresentation → ℂ}
    (hu : u ∈ (presentationZeroLocusChart P x).target) :
    presentationZeroLocusChart P x ((presentationZeroLocusChart P x).symm u) = u :=
  (presentationZeroLocusChart P x).right_inv hu

/-- Analyticity of inverse coordinates holds throughout the open target. -/
theorem analyticOnNhd_presentationZeroLocusChart_symm_val
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    AnalyticOnNhd ℂ (fun u => ((presentationZeroLocusChart P x).symm u).val)
      (presentationZeroLocusChart P x).target := by
  have hk : AnalyticOnNhd ℂ (presentationCoordinateInverse P x)
      (presentationZeroLocusChart P x).target := fun _ hu => hu.2
  exact hk.congr (presentationZeroLocusChart P x).open_target
    (fun u hu => (presentationZeroLocusChart_symm_apply_val P x hu).symm)

/-- Transfer the actual zero-locus chart to the intrinsic topology of actual algebra points. -/
def presentationAffinePointChart (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (x : S →ₐ[ℂ] ℂ) :
    OpenPartialHomeomorph (AffineComplexPoint S)
      (PresentationComplement P.toPreSubmersivePresentation → ℂ) :=
  (presentationPointHomeomorph P.toPresentation).transOpenPartialHomeomorph
    (presentationZeroLocusChart P x)

theorem presentationAffinePointChart_center_mem_source
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    (⟨x⟩ : AffineComplexPoint S) ∈ (presentationAffinePointChart P x).source :=
  presentationZeroLocusChart_center_mem_source P x

@[simp]
theorem presentationAffinePointChart_center
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    presentationAffinePointChart P x ⟨x⟩ = 0 := presentationZeroLocusChart_center P x

theorem presentationAffinePointChart_symm_apply
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ)
    (u : PresentationComplement P.toPreSubmersivePresentation → ℂ) (s : S) :
    (presentationAffinePointChart P x).symm u s =
      eval ((presentationZeroLocusChart P x).symm u).val (P.σ s) :=
  presentationFromZeroLocus_apply P.toPresentation _ s

/-- Every actual regular-function evaluation of the inverse chart is analytic on its target. -/
theorem analyticOnNhd_presentationAffinePointChart_symm_eval
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) (s : S) :
    AnalyticOnNhd ℂ (fun u => (presentationAffinePointChart P x).symm u s)
      (presentationAffinePointChart P x).target := by
  have hk := analyticOnNhd_presentationZeroLocusChart_symm_val P x
  have hp := (AnalyticOnNhd.eval_mvPolynomial (P.σ s)).comp hk
    (fun _ _ => Set.mem_univ _)
  simpa only [Function.comp_def, presentationAffinePointChart_symm_apply] using hp

/-- A chart with target ℂ from an actual dimension-one presentation. -/
def presentationAffinePointLineChart (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (x : S →ₐ[ℂ] ℂ) (h : P.dimension = 1) : OpenPartialHomeomorph (AffineComplexPoint S) ℂ :=
  (presentationAffinePointChart P x).transHomeomorph
    (presentationComplementLine P.toPreSubmersivePresentation h).toHomeomorph

theorem presentationAffinePointLineChart_center_mem_source
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) (h : P.dimension = 1) :
    (⟨x⟩ : AffineComplexPoint S) ∈ (presentationAffinePointLineChart P x h).source :=
  presentationAffinePointChart_center_mem_source P x

@[simp]
theorem presentationAffinePointLineChart_center
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) (h : P.dimension = 1) :
    presentationAffinePointLineChart P x h ⟨x⟩ = 0 := by
  change presentationComplementLine P.toPreSubmersivePresentation h
    (presentationAffinePointChart P x ⟨x⟩) = 0
  rw [presentationAffinePointChart_center, map_zero]

/-- Neighborhood-wide analyticity is preserved by the genuine one-dimensional coordinate change. -/
theorem analyticOnNhd_presentationAffinePointLineChart_symm_eval
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) (h : P.dimension = 1) (s : S) :
    AnalyticOnNhd ℂ (fun u => (presentationAffinePointLineChart P x h).symm u s)
      (presentationAffinePointLineChart P x h).target := by
  intro u hu
  have hf := analyticOnNhd_presentationAffinePointChart_symm_eval P x s
    ((presentationComplementLine P.toPreSubmersivePresentation h).symm u) hu
  have hg : AnalyticAt ℂ (presentationComplementLine P.toPreSubmersivePresentation h).symm u :=
    (presentationComplementLine P.toPreSubmersivePresentation h).symm.contDiff.contDiffAt.analyticAt
  exact hf.comp hg

end ArithCoh.Archimedean
