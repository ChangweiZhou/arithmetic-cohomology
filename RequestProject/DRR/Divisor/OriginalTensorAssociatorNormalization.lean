module

public import RequestProject.DRR.Divisor.FramedTensorTripleAssociator
public import RequestProject.DRR.HorizontalIteration.TensorCancellation

/-!
# The ORIGINAL three-factor arithmetic-curve tensor associator is normalized

The original `HorizontalIteration.tensorAssocLineIso` is defined by choosing
a common genuine locally-rank-one frame cover, mapping the two nested
sheafTensor objects through the original `lineFrameIso` maps, and
multiplying chart sections in opposite orders.

`FramedTensorTripleAssociator` proves the ACTUAL two nested sheafification
units are carried by those maps to the same original threefold product:
  (x*y)*z = x*(y*z).
This file specializes that universal fixed-frame result to the very
frame choices made by the pre-existing original `tensorAssocLineIso`.

The conclusion is a concrete equality of original O_X-module sections:
the ORIGINAL associator sends
  ((x tensor y) tensor z)  -->  (x tensor (y tensor z)).
Neither parenthesization is silently treated as the raw triple tensor.
No new CUBE hypothesis, alternative associator datum, arbitrary line-unit
scalar, global free basis or acyclicity assumption is introduced.

This discharges the FRAME-ASSOCIATOR PURE-SECTION NORMALIZATION as a
source-level theorem. The final double Cartier inclusion-exchange now
reduces to applying it, the existing braiding comparison, and the
original sheafified multiplication equality to the original kernel
source, with local sheafification/gluing extensionality. The full S6
quotient determinants, Koszul signs and canonical metric remain open.

UNCOMPILED Lean source, no executed axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.HorizontalIteration ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X : Scheme.{0}}

/-- The ORIGINAL frame-derived `tensorAssocLineIso`, on arbitrary
genuine locally rank-one module sheaves, sends every original
nested pure section tensor to the corresponding opposite nested
pure tensor, without a noncanonical scalar. -/
theorem tensorAssocLineIso_section
    (F G H : X.Modules) (hF : LocallyRankOne F)
    (hG : LocallyRankOne G) (hH : LocallyRankOne H)
    (W : X.Opens) (x : Γ(F, W)) (y : Γ(G, W)) (z : Γ(H, W)) :
    (tensorAssocLineIso F G H hF hG hH).hom.app W
      (sheafTensorSection (sheafTensor F G) H W
        (sheafTensorSection F G W
          (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z)) =
    sheafTensorSection F (sheafTensor G H) W
      (x ⊗ₜ[Γ(X,W)]
        sheafTensorSection G H W
          (y ⊗ₜ[Γ(X,W)] z)) := by
  let c := commonFrames F G hF hG
  let hframes := ArithCoh.SerreLambda.localFrames_of_locallyRankOne H hH
  let U : X → X.Opens := fun x => c.U x ⊓ (hframes x).choose
  have hU : (⨆ x, U x) = ⊤ := by
    apply top_unique
    intro a _
    exact Opens.mem_iSup.mpr ⟨a, c.mem a, (hframes a).choose_spec.1⟩
  let A : ∀ x, ModuleTrivialOn F (U x) :=
    fun x => (c.A x).mono inf_le_left
  let B : ∀ x, ModuleTrivialOn G (U x) :=
    fun x => (c.B x).mono inf_le_left
  let D : ∀ x, ModuleTrivialOn H (U x) :=
    fun x => (hframes x).choose_spec.2.some.mono inf_le_right
  let g := lineFrameCocycle U A
  let h := lineFrameCocycle U B
  let k := lineFrameCocycle U D
  let eF : F ≅ chartModule U g := (lineFrameIso U A hU).symm
  let eG : G ≅ chartModule U h := (lineFrameIso U B hU).symm
  let eH : H ≅ chartModule U k := (lineFrameIso U D hU).symm
  have hFrame :
      tensorAssocLineIso F G H hF hG hH =
        originalFramedTripleAssociatorIso g h k eF eG eH hU := by
    rfl
  rw [hFrame]
  exact originalFramedTripleAssociatorIso_section
    g h k eF eG eH hU W x y z

end ArithCoh.DRR.Divisor
