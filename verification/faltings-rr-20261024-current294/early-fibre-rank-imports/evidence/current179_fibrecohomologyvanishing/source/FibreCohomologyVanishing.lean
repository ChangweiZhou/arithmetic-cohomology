module

public import RequestProject.SerreLambda.TwoAffineCurveCover
public import RequestProject.SerreLambda.TwoAffineAmplitudeSectionCompatible
public import RequestProject.RelativeCanonical.LocalLineFramesCore
public import RequestProject.ClosedImmersion.FiniteLineBundleAtlas

/-!
# Higher cohomology on actual projective-curve fibres

The affine cover is constructed from the given projective geometry and the
actual fibre dimension, then actual affine acyclicity is applied to the actual
pulled-back line bundle. This is fibrewise vanishing; it is not yet the global
arithmetic amplitude theorem, which additionally needs the checked base-change
and local exactness-detection steps to be assembled.
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion

namespace ArithCoh.SerreLambda

/-- Genuine local line frames on a compact scheme supply Mathlib
quasicoherence through a constructed finite affine atlas. -/
theorem locallyRankOne_isQuasicoherent {X : Scheme} [CompactSpace X]
    (F : X.Modules) (hF : LocallyRankOne F) : F.IsQuasicoherent := by
  obtain ⟨𝔘, ⟨A⟩⟩ := exists_finiteAffineAtlas F (localFrames_of_locallyRankOne F hF)
  exact lineBundle_isQuasicoherent A

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (F : C.X.Modules) (hF : LocallyRankOne F)

/-- The actual pulled-back line bundle on a scheme-theoretic fibre. -/
abbrev fibreLine (s : Spec (CommRingCat.of (𝓞 K))) : (C.f.fiber s).Modules :=
  (Scheme.Modules.pullback (C.f.fiberι s)).obj F

include hF

/-- Genuine H^q of the line bundle on every actual fibre is zero for q≥2.
No two-affine-cover or cohomological-vanishing assumption is added to C. -/
theorem projectiveCurve_fibreLine_Hq_subsingleton
    (s : Spec (CommRingCat.of (𝓞 K))) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton ((modAb (fibreLine C F s)).H' q ⊤) := by
  haveI : IsProper C.f := C.proper
  haveI : IsProper (C.f.fiberToSpecResidueField s) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  haveI : (C.f.fiber s).IsSeparated := by
    constructor
    rw [← terminal.comp_from (C.f.fiberToSpecResidueField s)]
    infer_instance
  have hFp : LocallyRankOne (fibreLine C F s) :=
    pullback_locallyRankOne (C.f.fiberι s) F hF
  haveI := locallyRankOne_isQuasicoherent (fibreLine C F s) hFp
  obtain ⟨U, V, hU, hV, hcov⟩ := projectiveCurve_fiber_twoAffineCover C s
  exact twoAffineCover_Hq_subsingleton (fibreLine C F s) hU hV hcov q hq

/-- The same actual fibre result with its canonical residue-field action. -/
theorem projectiveCurve_fibreLine_HR_subsingleton
    (s : Spec (CommRingCat.of (𝓞 K))) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (HR (baseHom (C.f.fiberToSpecResidueField s)) (fibreLine C F s) q) :=
  projectiveCurve_fibreLine_Hq_subsingleton C F hF s q hq

end ArithCoh.SerreLambda
