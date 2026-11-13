import FaltingsRRActualCotangentFrame
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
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


end ArithCoh.Jorgenson.OmegaAdjKaehler
