module

public import RequestProject.Mumford.OriginalS6DivisorAtlasChanges
public import RequestProject.Mumford.OriginalFrameGaugeCore
public import RequestProject.RelativeCanonical.LineCoordinates
public import RequestProject.RelativeCanonical.TensorLocalFrames

/-!
# Original line-sheaf frame change and its tensor-square cocycle

This is a concrete geometric feeder for the missing ORIGINAL omega/omega²
multiplication-naturality square.  Let A and B be TWO *actual* frame
families of the SAME locally invertible sheaf F on the SAME affine cover U.
They are not arbitrary line isomorphisms, determinant comparisons, or a
supplied Mumford section.

At chart i put u_i = A_i(B_i^{-1}(1)). The existing
`lineTransition_apply` and `lineTransition_res` give, on each
intersection U_i ∩ U_j, the *forced* equality

    g^A_ij · (u_j)|_ij = (u_i)|_ij · g^B_ij.

The second theorem derives the tensor-square identity

    (g^A_ij)^2 · (u_j|_ij)^2
      = (u_i|_ij)^2 · (g^B_ij)^2.

The proof uses the ORIGINAL section of F represented by B_j^{-1}(1).
No chart-gauge relation is assumed.  It is this specific identity,
together with the multiplication map already constructed from the
true chart sections, which controls changes of the omega-squared norm
presentation.  The third theorem checks the corresponding *pointwise*
multiplication coefficient with the same two genuine section inputs.

This is local geometric coherence on a fixed cover, NOT the remaining
cross-cover comparison, global finite-norm determinant descent,
generic Mumford-13 construction or analytic normalization.

Uncompiled SOURCE CANDIDATE: no Lean, Lake, Actions or axiom audit.
-/

/-! Original declarations are re-exported from `OriginalFrameGaugeCore`. -/
