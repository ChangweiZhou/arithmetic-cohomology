module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.RelativeCanonical.LocalLineFramesCore
public import Mathlib.AlgebraicGeometry.AffineScheme

/-! Genuine common local frames and a finite affine common cover are produced
from locally rank-one sheaves on a quasi-compact scheme. Exact original bodies. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
namespace ArithCoh.DRR.Divisor

section Frames

variable {X : Scheme.{0}}

/-- **A common trivialising cover** for two line bundles. -/
structure CommonFrames (F G : X.Modules) where
  /-- The cover, indexed by the points of `X`. -/
  U : X → X.Opens
  mem : ∀ x, x ∈ U x
  /-- Frames of `F`. -/
  A : ∀ x, ModuleTrivialOn F (U x)
  /-- Frames of `G`. -/
  B : ∀ x, ModuleTrivialOn G (U x)

/-- A common trivialising cover exists for two line bundles. -/
def commonFrames (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G) :
    CommonFrames F G :=
  let hF' := ArithCoh.SerreLambda.localFrames_of_locallyRankOne F hF
  let hG' := ArithCoh.SerreLambda.localFrames_of_locallyRankOne G hG
  { U := fun x => (hF' x).choose ⊓ (hG' x).choose
    mem := fun x => ⟨(hF' x).choose_spec.1, (hG' x).choose_spec.1⟩
    A := fun x => (hF' x).choose_spec.2.some.mono inf_le_left
    B := fun x => (hG' x).choose_spec.2.some.mono inf_le_right }

lemma CommonFrames.iSup_eq_top {F G : X.Modules} (c : CommonFrames F G) : (⨆ x, c.U x) = ⊤ :=
  top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, c.mem x⟩

end Frames

section Frames

variable {X : Scheme.{0}}

/-- **Finite affine common frames** for two line bundles. -/
structure AffineCommonFrames (F G : X.Modules) where
  /-- The finite index type. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The affine cover. -/
  U : ι → X.Opens
  affine : ∀ i, IsAffineOpen (U i)
  cover : (⨆ i, U i) = ⊤
  /-- Frames of `F`. -/
  A : ∀ i, ModuleTrivialOn F (U i)
  /-- Frames of `G`. -/
  B : ∀ i, ModuleTrivialOn G (U i)

/-- On a quasi-compact scheme, two line bundles have finite affine common frames. -/
def affineCommonFrames [CompactSpace X] (F G : X.Modules) (hF : LocallyRankOne F)
    (hG : LocallyRankOne G) : AffineCommonFrames F G :=
  let c := commonFrames F G hF hG
  have h : ∀ x : X, ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ c.U x := fun x => by
    obtain ⟨W, hW, hxW, hWU⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) (c.mem x)
    exact ⟨W, hW, hxW, hWU⟩
  let W : X → X.Opens := fun x => (h x).choose
  have hW : ∀ x, IsAffineOpen (W x) ∧ x ∈ W x ∧ W x ≤ c.U x := fun x => (h x).choose_spec
  have hfin := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X)) (fun x => (W x).2)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, (hW x).2.1⟩)
  let t : Finset X := hfin.choose
  have ht : (Set.univ : Set X) ⊆ ⋃ x ∈ t, (W x : Set X) := hfin.choose_spec
  { ι := t
    fintype := inferInstance
    U := fun x => W x.1
    affine := fun x => (hW x.1).1
    cover := by
      apply top_unique
      intro y _
      obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
      exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hyx⟩
    A := fun x => (c.A x.1).mono (hW x.1).2.2
    B := fun x => (c.B x.1).mono (hW x.1).2.2 }

end Frames

end ArithCoh.DRR.Divisor
