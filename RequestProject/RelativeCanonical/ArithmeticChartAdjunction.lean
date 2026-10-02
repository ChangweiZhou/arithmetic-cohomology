module
public import RequestProject.RelativeCanonical.ChartAdjunction
public import RequestProject.RelativeCanonical.PullbackLocalFrames
public import RequestProject.PNSerreDuality.Canonical

/-! Actual invertible adjunction lines on the regular-immersion charts of an
arithmetic surface. These local lines are not yet named an intrinsic omegaRel:
the gluing/comparison and embedding-independence theorems must precede that claim. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
namespace ArithCoh.RelativeCanonical
variable {K : Type} [Field K] [NumberField K]

/-- The actual locally constructed arithmetic-surface adjunction line. -/
def omegaAdjChart (C : LCIProjectiveFlatRelativeCurve K) (j : C.regularImmersion.ι) :
    (C.embedding ⁻¹ᵁ C.regularImmersion.U j).toScheme.Modules := by
  letI := C.closed
  exact C.regularImmersion.adjunctionSheaf (ArithCoh.Projective.omegaPN (𝓞 K) C.dimension) j

/-- The local adjunction candidate is genuinely invertible, by actual sheaf frames. -/
theorem omegaAdjChart_locallyRankOne (C : LCIProjectiveFlatRelativeCurve K)
    (j : C.regularImmersion.ι) : LocallyRankOne (omegaAdjChart C j) := by
  letI := C.closed
  exact locallyRankOne_of_iso
    (C.regularImmersion.adjunctionSheafFrame (ArithCoh.Projective.omegaPN (𝓞 K) C.dimension) j)
    (pullback_locallyRankOne _ _
      (pnTwist_locallyRankOne (𝓞 K) C.dimension (-((C.dimension : ℤ)+1))))

end ArithCoh.RelativeCanonical
