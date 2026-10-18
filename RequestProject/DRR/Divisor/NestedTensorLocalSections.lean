module

public import RequestProject.DRR.Divisor.OriginalDoubleKernelPureExchange
public import RequestProject.DRR.Divisor.PositiveTwist

/-!
# Local representability of the actual inner tensor-sheaf sections

An equality on nested pure tensors does NOT automatically imply an
equality of original sheaf morphisms: globally, the canonical map
  Γ(G,W) tensor Γ(H,W) -> Γ(G tensor H,W)
need not be surjective, even for line bundles.

The original repo has a genuine local theorem
`sheafTensorSection_surjective_on_frame`: on any open inside a common
line-bundle frame, every section of the original sheaf tensor is a pure
tensor of original sections (after restriction).

Here it is applied WITHOUT global section surjectivity to each point of
an arbitrary open. Thus the missing double-kernel map equality is now a
locality/descent problem over original opens, not a hidden assumption
that arbitrary original tensor-sheaf sections are globally decomposable.

This supplies the explicitly correct local-surjectivity input for
extending `originalNestedIdealAction_exchange_pure` to arbitrary
original sheaf morphisms. It does not itself prove global equality
of the two double-kernel sheaf maps or the graded determinant exchange.

Source-only Lean theorem, not compiled or axiom-audited.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {X : Scheme.{0}}

/-- Every actual section of the sheaf tensor of two original line
sheaves is locally a sectionwise tensor, on a smaller open containing
the specified point. The restriction map is the ORIGINAL module
presheaf restriction, not a chosen affine-section identification. -/
theorem sheafTensorSection_locally_representable
    (G H : X.Modules) (hG : LocallyRankOne G)
    (hH : LocallyRankOne H) (W : X.Opens)
    (s : Γ(sheafTensor G H, W)) (x : X) (hx : x ∈ W) :
    ∃ (V : X.Opens) (hVW : V ≤ W), x ∈ V ∧
      ∃ (w : Γ(G, V) ⊗[Γ(X, V)] Γ(H, V)),
        sheafTensorSection G H V w =
          (sheafTensor G H).presheaf.map (homOfLE hVW).op s := by
  let c := commonFrames G H hG hH
  let V : X.Opens := W ⊓ c.U x
  have hVW : V ≤ W := inf_le_left
  have hVU : V ≤ c.U x := inf_le_right
  have hxV : x ∈ V := ⟨hx, c.mem x⟩
  obtain ⟨w, hw⟩ :=
    (sheafTensorSection_surjective_on_frame
      c.U c.A c.B c.iSup_eq_top x V hVU)
      ((sheafTensor G H).presheaf.map (homOfLE hVW).op s)
  exact ⟨V, hVW, hxV, w, hw⟩

end ArithCoh.DRR.Divisor
