import RequestProject.RelativeCanonical.LocalLineFramesCore
import RequestProject.ClosedImmersion.FiniteLineBundleAtlasCore
import RequestProject.ClosedImmersion.LineBundleCoherenceCore

/- Private exact existing-source prefix. Only import/public-module compatibility headers differ; declaration bodies unchanged. Uncompiled pending receipt. -/


/-!
# Higher cohomology on actual projective-curve fibres

The affine cover is constructed from the given projective geometry and the
actual fibre dimension, then actual affine acyclicity is applied to the actual
pulled-back line bundle. This is fibrewise vanishing; it is not yet the global
arithmetic amplitude theorem, which additionally needs the checked base-change
and local exactness-detection steps to be assembled.
-/

section
noncomputable section
set_option synthInstance.maxHeartbeats 5000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion

namespace ArithCoh.SerreLambda

/-- Genuine local line frames on a compact scheme supply Mathlib
quasicoherence through a constructed finite affine atlas. -/
theorem locallyRankOne_isQuasicoherent {X : Scheme} [CompactSpace X]
    (F : X.Modules) (hF : LocallyRankOne F) : F.IsQuasicoherent := by
  obtain ⟨𝔘, ⟨A⟩⟩ := exists_finiteAffineAtlas F (localFrames_of_locallyRankOne F hF)
  exact lineBundle_isQuasicoherent A


end ArithCoh.SerreLambda
