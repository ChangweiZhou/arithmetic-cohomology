import RequestProject.Archimedean.PrincipalAdjunctionKappa
import RequestProject.Archimedean.ComplexFibreOriginalPatchEnergy

/-!
# The original smooth coefficient under the actual local adjunction

The retained frame index determines both the original smooth coefficient
and the original algebraic frame. On the constructed principal refinement,
the frame generator is transported by the actual adjunction and evaluated
after scalar extension of the original coefficient. The resulting product
law and agreement with algebraic sections are proved from that construction.
All statements are local to this refinement; no global bundle descent is
asserted.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.AffineSchemePoint
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections
open ArithCoh.Archimedean.PrincipalAdjunctionKappa
open scoped Topology

namespace ArithCoh.Archimedean.OriginalSmoothAdjunctionCoefficient

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))
local instance smoothAdjunctionChartAlgebra :
    Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)
variable (a : chartRing C.toProjectiveFlatRelativeCurve σ i) (r : principalRing C σ i a)
local instance smoothAdjunctionPrincipalAlgebra : Algebra ℂ (principalRing C σ i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _
local instance smoothAdjunctionLocalizedAlgebra : Algebra ℂ (localizedRing C σ i a r) :=
  ((algebraMap (principalRing C σ i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C σ i a))).toAlgebra
variable (k : C.regularImmersion.ι)
variable (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
  (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))
variable (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
  (hAffine : IsAffineOpen W)
variable (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
local instance smoothAdjunctionSectionAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve σ W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W
local instance smoothAdjunctionPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable (J : ComplexFibreLineFrameChartIndex C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
  (j : W ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth J.center).affineOpen)
  (t : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth J.center)
  (hPrincipal : W = (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen t)
  (x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve σ W)
  (hFrame : W ≤ J.frameOpen)

local notation "B" => ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve σ W
local notation "dJ" =>
  complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth J.center W j t hPrincipal x0
local notation "evJ" =>
  complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve σ hSmooth J.center W j t hPrincipal x0
local notation "EJ" =>
  complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve σ hSmooth J.center W j t hPrincipal x0
local notation "ΨJ" =>
  actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hAffine hRange
local notation "eJ" =>
  actualFrameDifferentialEquiv C σ i a r k b h hSmooth q W hAffine hRange J.frame hFrame
local notation "κJ" =>
  actualFrameCoefficient C σ i a r k b h hSmooth q W hAffine hRange J.center j t hPrincipal x0 J.frame hFrame
local notation "φJ" =>
  complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) J

include hFrame in
/-- The common principal target genuinely lies in the retained original frame chart. -/
theorem principalTarget_subset_originalFrameTarget : (dJ).target ⊆ (φJ).target := by
  intro z hz
  rw [complexFibreLineFrameChart_target]
  refine ⟨hz.1, ?_⟩
  change ((complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth J.center).symm z).val default ∈ J.frameOpen
  rw [complexFibreGlobalChartAt_restrictChart_symm C.toProjectiveFlatRelativeCurve σ hSmooth J.center j
    (isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth J.center).isAffineOpen t j hPrincipal)
    x0 hz]
  exact hFrame ((ComplexFibreAffinePoint.mem_range_toComplexRationalPoint_iff
    C.toProjectiveFlatRelativeCurve σ W _).mp ⟨(dJ).symm z, rfl⟩)

local notation "targetInclusion" =>
  principalTarget_subset_originalFrameTarget C σ hSmooth W J j t hPrincipal x0 hFrame

/-- Evaluation of the constructed image of the original generator is precisely the checked κ. -/
theorem actualFrameGenerator_evaluation (z : ℂ) (hz : z ∈ (dJ).target) :
    EJ z hz (eJ 1) = κJ z := by
  have hgen := actualSectionDifferentialEquiv_evaluation C σ i a r k b h hSmooth q W hAffine hRange
    J.center j t hPrincipal x0 J.frame hFrame ((J.frame.e W hFrame).symm 1) z hz
  have heval1 : evJ z (1 : B) = 1 := map_one (evJ z)
  rw [(J.frame.e W hFrame).apply_symm_apply, heval1, one_mul] at hgen
  have hform : eJ 1 = ΨJ ((J.frame.e W hFrame).symm 1) := by
    unfold actualFrameDifferentialEquiv
    simp only [LinearEquiv.trans_apply]
  exact (congrArg (EJ z hz) hform).trans hgen

/-- Pointwise scalar extension of the original smooth coefficient, followed
by the actual Kähler evaluator. The output is not defined by the product law. -/
def actualSmoothDifferentialCoefficient
    (f : complexFibreOpenSmoothLineZeroSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) ⊤)
    (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (dJ).target then
    EJ z hz ((algebraMap ℂ B (f.val J ⟨z, targetInclusion hz, mem_univ _⟩)) • eJ 1)
  else 0

local notation "T" =>
  actualSmoothDifferentialCoefficient C σ i a r k b h hSmooth q W hAffine hRange J j t hPrincipal x0 hFrame

/-- Actual evaluation proves the multiplication law with the unchanged original smooth coefficient. -/
theorem actualSmoothDifferentialCoefficient_eq_kappa_mul
    (f : complexFibreOpenSmoothLineZeroSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) ⊤)
    (z : ℂ) (hz : z ∈ (dJ).target) :
    T f z = κJ z * complexFibreOriginalLineCoefficient
      C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) f J z := by
  classical
  letI := complexFibrePrincipalChartPointModule C.toProjectiveFlatRelativeCurve σ hSmooth J.center W j t hPrincipal x0 z
  rw [actualSmoothDifferentialCoefficient, dif_pos hz,
    complexFibreOriginalLineCoefficient, dif_pos (targetInclusion hz), map_smul]
  change evJ z (algebraMap ℂ B (f.val J ⟨z, targetInclusion hz, mem_univ _⟩)) *
      EJ z hz (eJ 1) = κJ z * f.val J ⟨z, targetInclusion hz, mem_univ _⟩
  rw [(evJ z).commutes, actualFrameGenerator_evaluation C σ i a r k b h hSmooth q W hAffine hRange
    J j t hPrincipal x0 hFrame z hz]
  exact mul_comm _ _

/-- Matching only the original scalar frame coordinate identifies the smooth
extension with the actual algebraic-section transport. -/
theorem actualSmoothDifferentialCoefficient_agrees_algebraic
    (f : complexFibreOpenSmoothLineZeroSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C) ⊤)
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C), W))
    (z : ℂ) (hz : z ∈ (dJ).target)
    (hmatch : f.val J ⟨z, targetInclusion hz, mem_univ _⟩ = evJ z (J.frame.e W hFrame s)) :
    T f z = EJ z hz (ΨJ s) := by
  classical
  rw [actualSmoothDifferentialCoefficient_eq_kappa_mul C σ i a r k b h hSmooth q W hAffine hRange
    J j t hPrincipal x0 hFrame f z hz,
    complexFibreOriginalLineCoefficient, dif_pos (targetInclusion hz), hmatch,
    actualSectionDifferentialEquiv_evaluation C σ i a r k b h hSmooth q W hAffine hRange
      J.center j t hPrincipal x0 J.frame hFrame s z hz]
  exact mul_comm _ _

end ArithCoh.Archimedean.OriginalSmoothAdjunctionCoefficient
