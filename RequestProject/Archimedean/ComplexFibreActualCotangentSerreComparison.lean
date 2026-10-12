import RequestProject.Archimedean.ComplexFibreCotangentSheafFrames
import RequestProject.Archimedean.ComplexFibreSerreDualTransition

/-!
# Original cotangent-sheaf frame produces the Serre-dual analytic coefficient

The local analytic Serre multiplier g_ij⁻¹ T'_ij was already constructed
from the genuine line-frame overlap and the original analytic charts.
The Kähler-sheaf work now supplies a separate *geometric producer* for the
T'_ij factor: on a common original affine principal refinement, the
coordinate differentials are actual sheaf frames, and the evaluated
frame-change coefficient is exactly T'_ij.

This file glues those two previously independent constructions at the
same original complex point. The theorem gives an original affine open,
two genuine coordinate-differential sheaf frames, and the exact equality
between their evaluated coefficient times g_ij⁻¹ and the pre-existing
Serre-dual transition. No arbitrary line equivalence, trace pairing,
or GAGA isomorphism is inserted.

This is NOT yet an identification with the analytification of the global
algebraic omegaAdj tensor lineInverse sheaf: conormal/ambient adjunction,
the original residue-to-integral trace comparison, and H0 GAGA remain
independent geometric obligations.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.AffineSchemePoint

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance actualCotangentSerrePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local instance actualCotangentSerreSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- On EVERY genuine line-frame chart overlap, an ORIGINAL common affine
refinement produces genuine Kähler coordinate-differential sheaf frames.
Their evaluated transition, multiplied by the evaluated inverse L-frame
transition, is literally the previously constructed Serre-dual coefficient.

All data come from the original geometric chart/line and Kähler sheaves:
no cotangent frame, comparison scalar, or abstract isomorphism is assumed. -/
theorem complexFibreSerreDualTransition_eq_originalCotangentSheafFrame
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    ∃ (Z : (complexFibre C σ).Opens) (hZ : IsAffineOpen Z)
      (i₀ : Z ≤ (complexFibreChosenChart C σ hSmooth i.center).affineOpen)
      (i₁ : Z ≤ (complexFibreChosenChart C σ hSmooth j.center).affineOpen)
      (a₀ : ComplexFibreChartSectionRing C σ hSmooth i.center)
      (a₁ : ComplexFibreChartSectionRing C σ hSmooth j.center)
      (hZ₀ : Z = (complexFibre C σ).basicOpen a₀)
      (hZ₁ : Z = (complexFibre C σ).basicOpen a₁)
      (r : ComplexFibreAffinePoint C σ Z)
      (b₀ b₁ : Module.Basis (Fin 1) (ComplexFibreOpenSectionRing C σ Z)
        (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ Z))),
      b₀ 0 = KaehlerDifferential.D ℂ _
        (affineSectionRestriction i₀ (complexFibreChosenChart C σ hSmooth i.center).coordinate) ∧
      b₁ 0 = KaehlerDifferential.D ℂ _
        (affineSectionRestriction i₁ (complexFibreChosenChart C σ hSmooth j.center).coordinate) ∧
      Scheme.Modules.IsFrameOn
        (complexFibreCotangentCoordinateSection C σ hSmooth i.center Z i₀) Z ∧
      Scheme.Modules.IsFrameOn
        (complexFibreCotangentCoordinateSection C σ hSmooth j.center Z i₁) Z ∧
      (complexFibreLineFrameCoefficient C σ hSmooth L i j z)⁻¹ *
        sectionEvaluation (complexFibreMap C σ) r
          (affineKaehlerFrameCoordinate (complexFibreMap C σ) Z hZ b₀ Z le_rfl
            (complexFibreCotangentCoordinateSection C σ hSmooth j.center Z i₁)) =
        complexFibreSerreDualTransition C σ hSmooth L i j z := by
  have hGlobal :
      z ∈ ((complexFibreGlobalChartAt C σ hSmooth i.center).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth j.center)).source :=
    complexFibreLineFrameChart_transition_source_subset
      C σ hSmooth L i j hz
  obtain ⟨Z, hZ, i₀, i₁, a₀, a₁, hZ₀, hZ₁, r, b₀, b₁,
    hb₀, hb₁, hf₀, hf₁, _hanchor, _hs₀, _hs₁, hframe⟩ :=
    complexFibreGlobalTransition_exists_cotangentSheafFrames
      C σ hSmooth i.center j.center z hGlobal
  refine ⟨Z, hZ, i₀, i₁, a₀, a₁, hZ₀, hZ₁, r, b₀, b₁,
    hb₀, hb₁, hf₀, hf₁, ?_⟩
  calc
    (complexFibreLineFrameCoefficient C σ hSmooth L i j z)⁻¹ *
        sectionEvaluation (complexFibreMap C σ) r
          (affineKaehlerFrameCoordinate (complexFibreMap C σ) Z hZ b₀ Z le_rfl
            (complexFibreCotangentCoordinateSection C σ hSmooth j.center Z i₁)) =
      (complexFibreLineFrameCoefficient C σ hSmooth L i j z)⁻¹ *
        deriv ((complexFibreGlobalChartAt C σ hSmooth i.center).symm.trans
          (complexFibreGlobalChartAt C σ hSmooth j.center)) z := by
      exact congrArg
        (fun a : ℂ => (complexFibreLineFrameCoefficient C σ hSmooth L i j z)⁻¹ * a)
        hframe
    _ = complexFibreSerreDualTransition C σ hSmooth L i j z := rfl

/-- A complementary holomorphic section changes coordinates through the
ACTUAL Kähler-sheaf frame coefficient, not an independently chosen
cotangent multiplier. The common affine refinement and both sheaf frames
are produced by original geometry. The scalar line inverse is the actual
evaluated frame coefficient of L.

This is a statement about the honest analytic section carrier and the
actual Kähler-sheaf frames. Identifying these frames with the arithmetic
conormal/ambient adjunction line remains a further separate step. -/
theorem complexFibreComplementarySection_eq_originalCotangentSheafFrame
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    ∃ (Z : (complexFibre C σ).Opens) (hZ : IsAffineOpen Z)
      (i₀ : Z ≤ (complexFibreChosenChart C σ hSmooth i.center).affineOpen)
      (i₁ : Z ≤ (complexFibreChosenChart C σ hSmooth j.center).affineOpen)
      (a₀ : ComplexFibreChartSectionRing C σ hSmooth i.center)
      (a₁ : ComplexFibreChartSectionRing C σ hSmooth j.center)
      (hZ₀ : Z = (complexFibre C σ).basicOpen a₀)
      (hZ₁ : Z = (complexFibre C σ).basicOpen a₁)
      (r : ComplexFibreAffinePoint C σ Z)
      (b₀ b₁ : Module.Basis (Fin 1) (ComplexFibreOpenSectionRing C σ Z)
        (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ Z))),
      b₀ 0 = KaehlerDifferential.D ℂ _
        (affineSectionRestriction i₀ (complexFibreChosenChart C σ hSmooth i.center).coordinate) ∧
      b₁ 0 = KaehlerDifferential.D ℂ _
        (affineSectionRestriction i₁ (complexFibreChosenChart C σ hSmooth j.center).coordinate) ∧
      Scheme.Modules.IsFrameOn
        (complexFibreCotangentCoordinateSection C σ hSmooth i.center Z i₀) Z ∧
      Scheme.Modules.IsFrameOn
        (complexFibreCotangentCoordinateSection C σ hSmooth j.center Z i₁) Z ∧
      t.val i z =
        ((complexFibreLineFrameCoefficient C σ hSmooth L i j z)⁻¹ *
          sectionEvaluation (complexFibreMap C σ) r
            (affineKaehlerFrameCoordinate (complexFibreMap C σ) Z hZ b₀ Z le_rfl
              (complexFibreCotangentCoordinateSection C σ hSmooth j.center Z i₁))) *
        t.val j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  obtain ⟨Z, hZ, i₀, i₁, a₀, a₁, hZ₀, hZ₁, r, b₀, b₁,
    hb₀, hb₁, hf₀, hf₁, hframe⟩ :=
    complexFibreSerreDualTransition_eq_originalCotangentSheafFrame
      C σ hSmooth L i j z hz
  refine ⟨Z, hZ, i₀, i₁, a₀, a₁, hZ₀, hZ₁, r, b₀, b₁,
    hb₀, hb₁, hf₀, hf₁, ?_⟩
  rw [hframe]
  exact complexFibreComplementaryHolomorphicSection_serreDualTransition
    C σ hSmooth L t i j hz

end ArithCoh.Archimedean
