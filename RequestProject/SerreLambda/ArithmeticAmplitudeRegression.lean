module

public import RequestProject.SerreLambda.TwoAffineAmplitude
public import RequestProject.ProjectiveFiniteness.ArithmeticCurve
public import RequestProject.RelativeCanonical.ArithmeticAdjunctionLine

/-!
# A checked amplitude regression for an actual embedding into P¹

The restriction `C.dimension = 1` concerns the supplied ambient embedding. It
is deliberately stronger than `C.relDimOne` and is not inferred from that field.
Thus these theorems do not close AMP1 for an arbitrary arithmetic surface.
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.ProjectiveFiniteness
  ArithCoh.ClosedImmersion ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]

/-- For an actual chosen embedding into P¹, the established projective
cohomological-dimension theorem does give the required arithmetic vanishing. -/
theorem arithmetic_dimensionOne_Hq_subsingleton (C : ProjectiveFlatRelativeCurve K)
    (hdim : C.dimension = 1) (F : C.X.Modules)
    (hF : ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn F U))
    (q : ℕ) (hq : 2 ≤ q) : Subsingleton (HR (baseHom C.f) F q) := by
  haveI := arithmeticCurve_pushforward_isQuasicoherent_of_localFrames C F hF
  have hvan := canonical_HR_subsingleton_gt_dim
    ((Scheme.Modules.pushforward C.embedding).obj F) (show C.dimension < q by omega)
  exact (arithmeticCurve_sheafH_linearEquiv C F q).toEquiv.subsingleton_congr.mp hvan

/-- Local freeness is converted to actual sectionwise frames, rather than a
cohomology condition. -/
theorem localFrames_of_locallyRankOne {X : Scheme} (F : X.Modules)
    (hF : LocallyRankOne F) :
    ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn F U) := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hF x
  exact ⟨U, hx, ⟨lineCoordinatesOfRestrictionIso e⟩⟩

/-- The chosen adjunction line passes this scoped regression on the same
actual arithmetic surface and the same canonical base-ring action. -/
theorem omegaAdj_dimensionOne_Hq_subsingleton (C : LCIProjectiveFlatRelativeCurve K)
    (hdim : C.dimension = 1) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (HR (baseHom C.f) (omegaAdj C) q) :=
  arithmetic_dimensionOne_Hq_subsingleton C.toProjectiveFlatRelativeCurve hdim
    (omegaAdj C) (localFrames_of_locallyRankOne _ (omegaAdj_locallyRankOne C)) q hq

/-- The geometric tensor companion is covered when its second factor is a
genuine locally free line; this theorem does not choose or assert an inverse. -/
theorem omegaAdj_tensor_dimensionOne_Hq_subsingleton
    (C : LCIProjectiveFlatRelativeCurve K) (hdim : C.dimension = 1)
    (G : C.X.Modules) (hG : LocallyRankOne G) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (HR (baseHom C.f) (sheafTensor (omegaAdj C) G) q) :=
  arithmetic_dimensionOne_Hq_subsingleton C.toProjectiveFlatRelativeCurve hdim
    (sheafTensor (omegaAdj C) G)
    (localFrames_of_locallyRankOne _
      (sheafTensor_locallyRankOne _ _ (omegaAdj_locallyRankOne C) hG)) q hq

end ArithCoh.SerreLambda
