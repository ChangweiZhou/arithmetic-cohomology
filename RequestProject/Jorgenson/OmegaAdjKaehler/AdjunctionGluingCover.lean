import RequestProject.Jorgenson.OmegaAdjKaehler.RationalPointCover

/-! Actual common omegaAdj/Kähler frame domains cover the complex fibre of
the original arithmetic surface. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K]

theorem derivativeFrameAtlas_cotangent_cover
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (M : C.X.Modules) (D : DerivativeFrameAtlas C σ hSmooth M) :
    (⨆ c, D.dom c ⊓ cotangentFrameDom C σ hSmooth c) = ⊤ := by
  letI := complexFibreMap_isProper C σ
  apply iSup_eq_top_of_algebraPoints (complexFibreMap C σ)
  intro p
  have he : IsLocalRing.closedPoint ℂ = (default : Spec (CommRingCat.of ℂ)) :=
    Subsingleton.elim _ _
  refine ⟨p, ?_⟩
  rw [he]
  exact ⟨D.mem p, cotangentFrameDom_mem C σ hSmooth p⟩

end ArithCoh.Jorgenson.OmegaAdjKaehler
