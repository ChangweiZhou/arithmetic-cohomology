module

public import RequestProject.SheafCohomology.CechCriterion
public import Mathlib.Topology.Compactness.Compact

/-!
# Finite-cover criterion for genuine first cohomology on a compact space

Compactness refines each arbitrary open cover to a finite subcover. Thus
triviality of all finite-cover first Cech cocycles supplies the existing
refinability criterion for actual derived first sheaf cohomology.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace ArithCoh.SheafCoh

variable {X : TopCat.{u}} [CompactSpace X]
  (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- A compact space needs only finite covers in the first-Cech refinability test. -/
theorem cechRefinable_top_of_finite_cover
    (hF : ∀ {ι : Type u} [Fintype ι] (W : ι → Opens X),
      (⨆ i, W i) = ⊤ → CechH1Trivial F W) :
    CechRefinable F ⊤ := by
  classical
  intro P hP
  have hc : ∀ x : X, ∃ V : Opens X, P V ∧ x ∈ V := by
    intro x
    obtain ⟨V, _, hPV, hxV⟩ := hP x trivial
    exact ⟨V, hPV, hxV⟩
  choose V hPV hxV using hc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (V x : Set X)) (fun x => (V x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  have hcover : (⨆ k : s, V k.val) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨k, hk⟩, hxk⟩
  refine ⟨s, fun k => V k.val, ?_, ?_, hF _ hcover⟩
  · intro k
    exact ⟨le_top, V k.val, hPV k.val, le_rfl⟩
  · intro x _
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨k, hk⟩, hxk⟩

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- The finite-cover criterion implies vanishing of actual derived first cohomology. -/
theorem H1_top_subsingleton_of_finite_cover
    (hF : ∀ {ι : Type u} [Fintype ι] (W : ι → Opens X),
      (⨆ i, W i) = ⊤ → CechH1Trivial F W) :
    Subsingleton (F.H' 1 ⊤) :=
  H1_subsingleton_of_cechRefinable F ⊤ (cechRefinable_top_of_finite_cover F hF)

end ArithCoh.SheafCoh
