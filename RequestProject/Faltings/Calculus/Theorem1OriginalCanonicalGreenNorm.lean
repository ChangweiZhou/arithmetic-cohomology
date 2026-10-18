import RequestProject.Archimedean.ComplexFibreOriginalGreenDualMetric

/-!
# Faltings Theorem 1: the original global Green norm of the actual O(p) section

At a complex point p of the original arithmetic curve's complex fibre,
the generated local Cartesian pole datum has a positive smooth Green
coefficient on a proved open neighborhood of its pole.  On that
neighborhood the norm in the ORIGINAL dual ideal-sheaf pullback of the
ORIGINAL GLOBAL canonical O(p) section is EXACTLY the original globally
normalized multiplicative Green function.

In particular, the metric and the canonical section were independently
constructed: neither was defined by postulating the target equality.

This is a neighborhood-of-pole attachment, not a completed global
smooth Hermitian line atlas or determinant/theta descent.  The positive
area input has not yet been identified with Faltings's canonical measure.
This source is intentionally uncompiled by request.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open scoped Topology ContDiff

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local instance theorem1OriginalGreenNormPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- Faltings p.395, local original O(p)-canonical-section Green identity,
ON THE ACTUAL ORIGINAL DUAL-SHEAF POINT FIBRE.

The constructed complex manifold supplies the original principal chart.
The original smooth global Green function supplies the coefficient.
The genuine global canonical section is pulled back from p.ker.toModulesι.
The local metric norm equals the actual Green value, including at p,
where both vanish. -/
theorem originalGreen_actualCanonicalOPSectionNorm_local
    (p : ComplexRationalPoint C σ) :
    ∃ S : Set ℂ, IsOpen S ∧ (0 : ℂ) ∈ S ∧
      (∀ z ∈ S,
        ∃ hPos : 0 <
          complexFibreOriginalGreenPointCoefficient C σ hSmooth P A hConnected p z,
          let d := complexFibreOriginalPoleDatum C σ hSmooth p
          let W := (complexFibre C σ).basicOpen d.a
          let i := (complexFibre C σ).basicOpen_le d.a
          let x := complexFibrePrincipalCartierPoint C σ hSmooth p W i d.a rfl d.r z
          letI := complexFibreOriginalGreenDualPointCore
            C σ hSmooth P A hConnected p z hPos
          letI : NormedAddCommGroup (GeometricComplexPointFibre
              (dual p.val.ker.toModules) x) :=
            InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
          ‖cartierCanonicalDualPoint p.val.ker x‖ =
            complexFibreCartierGreenInPrincipalChart
              C σ hSmooth P A hConnected p W i d.a rfl d.r z) := by
  obtain ⟨S, hOpen, hZero, _, hPositive, hScalar⟩ :=
    complexFibreOriginalGreenCanonicalSection_smooth_near_pole
      C σ hSmooth P A hConnected p
  refine ⟨S, hOpen, hZero, ?_⟩
  intro z hz
  refine ⟨hPositive z hz, ?_⟩
  have hn := complexFibreOriginalGreenDualPointCore_canonicalSection_norm
    C σ hSmooth P A hConnected p z (hPositive z hz)
  exact hn.trans (hScalar z hz)

end ArithCoh.Faltings.Calculus
