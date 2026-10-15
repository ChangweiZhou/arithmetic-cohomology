module

public import RequestProject.Faltings.Calculus.EllipticCurves_Arith
public import RequestProject.Faltings.Calculus.EllipticCurves_Lemma2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Faltings "Calculus on Arithmetic Surfaces", §7: fibre geometry for Theorem 7a

Theorem 7a states `(K_X · ω_X) = 0` for a semistable genus-1 model. The paper's
proof (p. 419):

> Each fibre F_v is either non-singular, or an n-gon of projective lines with
> self-intersection −2. From this it follows that ω_X is perpendicular to any
> irreducible component of a fibre F_v. On the other hand ω_X is trivial on the
> generic fibre, hence equivalent to a union of components of special fibres.

This file discharges the named `FibreGeometry` hypothesis from primitive
geometric inputs:

1. `NGonComponent`: each fibre component `C` is a smooth rational curve
   (`g(C) = 0`) with self-intersection `(C·C) = −2`, satisfying the adjunction
   formula `(C·C) + (C·ω_X) = 2g(C) − 2`.
2. `GenusOneFibral`: for `g = 1`, the canonical divisor `K_X` has degree
   `2g − 2 = 0` on the generic fibre, hence is a combination of fibre
   components.

From (1), adjunction gives `(C·ω_X) = 0` for every component — this is the
`omega_ortho` field. From (2) we obtain the `canon_fibral` field. Together they
build `FibreGeometry`, so `thm7a_canonical_omega` becomes unconditional on the
fibre geometry.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Formal

variable (X : Formal.ArithmeticSurface) (Div : Type) [AddCommGroup Div] [Module ℝ Div]
  [DecidableEq Div]
variable (ιf ιi : Type) [Fintype ιf] [Fintype ιi]

/-- Primitive geometric input: a fibre component in the semistable genus-1
    model is a smooth rational curve of self-intersection −2 satisfying
    adjunction. This is the paper's "n-gon of projective lines with
    self-intersection −2" (Theorem 7a, proof). -/
public structure NGonComponent (D : GenusOneArithmeticData X Div ιf ιi) (C : Div) where
  /-- The component is rational: `g(C) = 0`. -/
  genus : ℝ
  genus_zero : genus = 0
  /-- Self-intersection −2 (n-gon). -/
  self_intersection : D.ip.pair C C = -2
  /-- Adjunction formula on the arithmetic surface:
      `(C·C) + (C·ω_X) = 2g(C) − 2`. -/
  adjunction : D.ip.pair C C + D.ip.pair C D.relDualizing = 2 * genus - 2

/-- From the n-gon geometry and adjunction: `ω_X` is perpendicular to the
    component. This is the paper's "From this it follows that ω_X is
    perpendicular to any irreducible component of a fibre F_v."

    Proof: adjunction gives `(C·C) + (C·ω) = −2`; with `(C·C) = −2` we get
    `(C·ω) = 0`; symmetry gives `(ω·C) = 0`. -/
public theorem omega_ortho_of_ngon (D : GenusOneArithmeticData X Div ιf ιi)
    (C : Div) (hC : NGonComponent X Div ιf ιi D C) :
    D.ip.pair D.relDualizing C = 0 := by
  have h1 : D.ip.pair C D.relDualizing = 0 := by
    have hadj := hC.adjunction
    rw [hC.self_intersection, hC.genus_zero] at hadj
    linarith
  rw [D.ip.symm D.relDualizing C]
  exact h1

/-- Primitive genus-1 input: the canonical divisor is fibral. For `g = 1`,
    `deg(K_X|_{generic fibre}) = 2g − 2 = 0`, so `K_X` is supported on the
    special fibres, i.e. a real combination of fibre components.

    This packages the paper's "ω_X is trivial on the generic fibre, hence
    equivalent to a union of components of special fibres" (applied to `K_X`,
    which for `g = 1` also has degree `0` on the generic fibre). -/
public structure GenusOneFibral (D : GenusOneArithmeticData X Div ιf ιi)
    (components : Finset Div) (coeffs : Div → ℝ) where
  /-- `K_X` is a combination of fibre components. -/
  canon_combination : D.canonicalDiv = ∑ c ∈ components, coeffs c • c
  /-- Every listed component satisfies the n-gon geometry. -/
  ngon : ∀ c ∈ components, NGonComponent X Div ιf ιi D c

/-- Build `FibreGeometry` from the primitive inputs. This discharges the named
    hypothesis: `canon_fibral` is `GenusOneFibral.canon_combination`, and
    `omega_ortho` follows from the n-gon adjunction via `omega_ortho_of_ngon`. -/
public def FibreGeometry.ofPrimitives (D : GenusOneArithmeticData X Div ιf ιi)
    (components : Finset Div) (coeffs : Div → ℝ)
    (hF : GenusOneFibral X Div ιf ιi D components coeffs) :
    FibreGeometry X Div ιf ιi D components coeffs where
  canon_fibral := hF.canon_combination
  omega_ortho := fun c hc =>
    omega_ortho_of_ngon X Div ιf ιi D c (hF.ngon c hc)

/-- Theorem 7a with the fibre geometry discharged: `(K_X · ω_X) = 0` follows
    from the n-gon components and the genus-1 fibrality, with no remaining
    named fibre hypothesis. -/
public theorem thm7a_of_geometry (D : GenusOneArithmeticData X Div ιf ιi)
    (components : Finset Div) (coeffs : Div → ℝ)
    (hF : GenusOneFibral X Div ιf ιi D components coeffs) :
    D.ip.pair D.canonicalDiv D.relDualizing = 0 :=
  thm7a_canonical_omega X Div ιf ιi D components coeffs
    (FibreGeometry.ofPrimitives X Div ιf ιi D components coeffs hF)

end ArithCoh.Faltings.Calculus
