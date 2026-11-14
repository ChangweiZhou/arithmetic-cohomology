import RequestProject.Jorgenson.OmegaAdjKaehler.DerivativeAtlas
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! A genuine algebraic covering consequence of the derivative atlas.
The scheme opens cover all points, not just complex-valued closed points. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Jorgenson.DeligneDualLine
namespace ArithCoh.Jorgenson.OmegaAdjKaehler

/-- An open family containing every genuine field-valued point covers the
entire locally finite type scheme over an algebraically closed field. -/
theorem iSup_eq_top_of_algebraPoints {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme} (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f]
    {I : Type} (U : I → X.Opens)
    (h : ∀ p : {p : Spec (CommRingCat.of k) ⟶ X // p ≫ f = 𝟙 _},
      ∃ i, p.val (IsLocalRing.closedPoint k) ∈ U i) : (⨆ i, U i) = ⊤ := by
  classical
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  apply top_unique
  intro x hx
  by_contra hxU
  obtain ⟨y, hy, hyclosed⟩ := nonempty_inter_closedPoints
    (show ((↑(⨆ i, U i) : Set X)ᶜ).Nonempty from ⟨x, hxU⟩)
    (⨆ i, U i).isOpen.isClosed_compl.isLocallyClosed
  let p : {p : Spec (CommRingCat.of k) ⟶ X // p ≫ f = 𝟙 _} :=
    ⟨pointOfClosedPoint f y hyclosed, pointOfClosedPoint_comp f y hyclosed⟩
  obtain ⟨i, hi⟩ := h p
  have hyi : y ∈ U i := by simpa only [p, pointOfClosedPoint_apply] using hi
  exact hy (Opens.mem_iSup.mpr ⟨i, hyi⟩)

/-- The actual domains of any genuine derivative atlas cover the whole
complex-fibre scheme. Properness supplies finite type; no coverage is assumed. -/
theorem derivativeFrameAtlas_cover {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (M : C.X.Modules) (D : DerivativeFrameAtlas C σ hSmooth M) :
    (⨆ c, D.dom c) = ⊤ := by
  letI := complexFibreMap_isProper C σ
  apply iSup_eq_top_of_algebraPoints (complexFibreMap C σ)
  intro p
  have he : IsLocalRing.closedPoint ℂ = (default : Spec (CommRingCat.of ℂ)) :=
    Subsingleton.elim _ _
  exact ⟨p, by simpa only [he] using D.mem p⟩

end ArithCoh.Jorgenson.OmegaAdjKaehler
