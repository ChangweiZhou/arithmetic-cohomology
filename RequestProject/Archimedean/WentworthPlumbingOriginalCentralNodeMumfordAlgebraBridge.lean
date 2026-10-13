module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeAnalyticLocal
public import RequestProject.Mumford.NodeCotangentDefect
public import Mathlib.RingTheory.Polynomial.Basic

set_option autoImplicit false

/-!
# REUSE THE EXISTING MUMFORD ALGEBRAIC NODE FOR THE SAME WENTWORTH zw=t MODEL

The arithmetic-cohomology repository ALREADY formalized the
algebraic local nodal hypersurface presentation in
`RequestProject/Mumford/NodeCotangentDefect.lean`:

  NodeRing R π = R[x,y] / (xy - π).

For the actual ONE-PARAMETER COMPLEX smoothing `zw=t`
of Wentworth's original fixed marked curves, the correct
algebraic relative base is NOT a different abstract ring:
it is the polynomial ring R=ℂ[t] with π=t itself.

This module specializes the PRE-EXISTING Mumford construction
to `R = Polynomial ℂ`, `π = Polynomial.X`, and proves:
  x*y = (the base parameter t) inside the relative node ring;
  multiplication by t is injective on ℂ[t];
  multiplication by x is regular in the total node ring,
      from the already-proved Mumford regular-sequence theorem;
  y remains regular modulo x, again from the existing
      original Mumford node theorem.

It also relates the t=0 algebraic node
`NodeRing ℂ 0 = ℂ[x,y]/(xy)` to the zero-product
relation of the ACTUAL complex analytic local coordinate
axes constructed in the preceding Wentworth modules.

This is NOT a proof of the analytic structure-sheaf stalk
isomorphism to convergent power series `ℂ{z,w}/(zw)`.
It does NOT assert flatness of the WHOLE ORIGINAL
extended projective-curve family across t=0 merely
because its local MODEL has the correct polynomial
equation. Formalizing base change and the full original
analytic/local-ring comparison remains explicit work.

The point is to reuse the SAME algebra already built
by the Mumford agent rather than duplicate or invent
a separate unverified nodal ring in Wentworth.

SOURCE ONLY; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

/-- Exactly the pre-existing Mumford nodal polynomial algebra
for the ORIGINAL relative complex one-parameter smoothing:
R=ℂ[t], π=t, so the coordinate ring is
ℂ[t,x,y]/(xy-t), not a postulated new local ring. -/
abbrev originalRelativeNodeRing :=
  ArithCoh.Mumford.NodeRing (Polynomial ℂ) (Polynomial.X)

/-- The two genuine original relative nodal coordinates
satisfy x*y=t in the PRE-EXISTING Mumford node ring. -/
theorem originalRelativeNodeRing_equation :
    ArithCoh.Mumford.nodeX (Polynomial ℂ) Polynomial.X *
      ArithCoh.Mumford.nodeY (Polynomial ℂ) Polynomial.X =
      algebraMap (Polynomial ℂ) originalRelativeNodeRing
        Polynomial.X :=
  ArithCoh.Mumford.nodeX_mul_nodeY
    (Polynomial ℂ) Polynomial.X

/-- Multiplication by the genuine complex base parameter
t=X on ℂ[t] is injective: ℂ[t] has no t-torsion.
This uses the PRE-EXISTING polynomial multiplication-
by-X injectivity lemma from the MUMFORD node algebra source. -/
theorem originalComplexParameter_mul_injective
    (f : Polynomial ℂ)
    (h : Polynomial.X * f = 0) : f = 0 := by
  have hf :
      f * Polynomial.X =
        (0 : Polynomial ℂ) * Polynomial.X := by
    simpa only [zero_mul,mul_comm] using h
  exact ArithCoh.Mumford.polynomial_mul_X_injective hf

/-- The first local node coordinate x is a genuine
nonzerodivisor of the relative complex smoothing ring
R[x,y]/(xy-t), because the base parameter t of
R=ℂ[t] is regular. This is EXACTLY the corresponding
already-proved MUMFORD geometric node theorem
specialized to the original Wentworth parameter. -/
theorem originalRelativeNode_x_regular
    (c : originalRelativeNodeRing)
    (hc : c * ArithCoh.Mumford.nodeX
       (Polynomial ℂ) Polynomial.X = 0) :
    c = 0 :=
  ArithCoh.Mumford.nodeX_regular
    (fun f h => originalComplexParameter_mul_injective f h)
    c hc

/-- The second local coordinate y is also regular
modulo x, using the SAME original algebraic node
regular-sequence machinery rather than a new proof. -/
theorem originalRelativeNode_y_regular_mod_x
    (c : originalRelativeNodeRing)
    (hc : ArithCoh.Mumford.nodeX (Polynomial ℂ)
       Polynomial.X ∣
      c * ArithCoh.Mumford.nodeY
        (Polynomial ℂ) Polynomial.X) :
    ArithCoh.Mumford.nodeX (Polynomial ℂ)
      Polynomial.X ∣ c :=
  ArithCoh.Mumford.nodeY_regular_mod_nodeX c hc

/-- Exactly the previously constructed algebraic CENTRAL
node ring (the specialization t=0), retaining its
ordinary double-point relation x*y=0. This source does
not identify polynomial functions with all analytic
convergent germs: that comparison remains OPEN. -/
abbrev originalCentralNodeRing :=
  ArithCoh.Mumford.NodeRing ℂ (0 : ℂ)

theorem originalCentralNodeRing_equation :
    ArithCoh.Mumford.nodeX ℂ (0 : ℂ) *
      ArithCoh.Mumford.nodeY ℂ (0 : ℂ) =
      (0 : originalCentralNodeRing) := by
  rw [ArithCoh.Mumford.nodeX_mul_nodeY]
  simp

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
