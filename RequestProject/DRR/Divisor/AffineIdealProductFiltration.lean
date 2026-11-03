module

public import RequestProject.DRR.Divisor.DoubleQuotientFiltration
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Affine product of two ORIGINAL Cartier ideals: the two quotient flags

Let R be the arithmetic base and S an R-algebra modelling one original
affine chart of the arithmetic surface. For two actual ideals I,J of S,
the PRODUCT ideal I*J lies in both I and J, in the original ring S.
Restricting scalar multiplication to R gives genuine R-submodule flags

    IJ ⊆ I ⊆ S       and       IJ ⊆ J ⊆ S.

The associated quotient exact rows are automatically constructed using
the previously proved `SubmoduleFiltration.quotientRow`. Explicitly:

    0 → I/(IJ) → S/(IJ) → S/I → 0
    0 → J/(IJ) → S/(IJ) → S/J → 0.

No assumed exactness, abstract CUBE/DRR comparison, or freely chosen
isomorphism between the two quotients occurs.

Given original integral determinant data on these actual R-module
quotients and projectivity of S/I and S/J over R, the determinant
exchange is the exact map from `DoubleQuotientFiltration`. It takes
both routes through the SAME determinant of S/(IJ), preserving the
choice-independent integral row maps.

This is the affine local quotient-factor producer for the E/F insertion
exchange. It does NOT yet prove that the original geometric Cartier
ideal sheaves restrict to these ideals, that the arithmetic finite-flat
support determinants match their S6 cohomology models, or that the
result glues independently of charts and respects the graded Koszul
sign in the full geometric two-stage insertion square.

Important: quotient projectivity is over the arithmetic BASE R, NOT
over the chart ring S. Quotients S/I are generally not projective over
S for an effective Cartier divisor; incorrectly requiring that would
make this geometric producer inapplicable.

Even projectivity over R is NOT automatic on an arbitrary affine open of
a globally finite-flat divisor: for R=Z, S=Z[t], the divisor V(t) is
Spec Z, but after restricting to the affine open D(p), its coordinate
ring is Z[1/p], not a finite Z-module. Therefore the hypotheses on
quotient projectivity/determinant data cannot simply be discharged by
citing finite-flatness of the GLOBAL divisor. Either use an affine chart
whose supported piece is finite projective over R, or descend the
comparisons through the original global Čech/S6 supported model.

Source-only candidate. No Lean compilation or executed axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped TensorProduct
open ArithCoh.DRR.InsertionMaps
open ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- The actual ideal I as an R-submodule of the original chart S. -/
abbrev affineIdealBase (I : Ideal S) : Submodule R S :=
  I.restrictScalars R

/-- The actual PRODUCT ideal IJ, restricted from S to the arithmetic base R. -/
abbrev affineIdealProductBase (I J : Ideal S) : Submodule R S :=
  (I * J).restrictScalars R

/-- Products of ideals lie in the left factor. No Cartier hypothesis is
needed for this underlying ring-theoretic fact. -/
theorem affineIdealProduct_le_left (I J : Ideal S) :
    affineIdealProductBase R S I J ≤ affineIdealBase R S I :=
  Submodule.restrictScalars_mono R Ideal.mul_le_right

/-- Products of ideals lie in the right factor. -/
theorem affineIdealProduct_le_right (I J : Ideal S) :
    affineIdealProductBase R S I J ≤ affineIdealBase R S J :=
  Submodule.restrictScalars_mono R Ideal.mul_le_left

/-- Genuine R-linear first quotient row for the original pair of ideals.
The exactness comes from the constructed quotient inclusion/projection. -/
def affineIdealProductRowLeft (I J : Ideal S) :
    ExactRow R
      (affineIdealBase R S I ⧸
        SubmoduleFiltration.inside
          (affineIdealProductBase R S I J) (affineIdealBase R S I))
      (S ⧸ affineIdealProductBase R S I J)
      (S ⧸ affineIdealBase R S I) :=
  commonQuotientRow (affineIdealProductBase R S I J)
    (affineIdealBase R S I) (affineIdealProduct_le_left R S I J)

/-- Genuine R-linear second quotient row for the original pair of ideals.
Its middle term is literally the same S/(IJ) as the first row. -/
def affineIdealProductRowRight (I J : Ideal S) :
    ExactRow R
      (affineIdealBase R S J ⧸
        SubmoduleFiltration.inside
          (affineIdealProductBase R S I J) (affineIdealBase R S J))
      (S ⧸ affineIdealProductBase R S I J)
      (S ⧸ affineIdealBase R S J) :=
  commonQuotientRow (affineIdealProductBase R S I J)
    (affineIdealBase R S J) (affineIdealProduct_le_right R S I J)

variable {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K]

/-- Constructed exchange of actual R-integral determinant lines for the
TWO affine Cartier-ideal product filtrations, with no assumed exchange map.
The finite/projective quotient properties must be supplied geometrically
when I,J come from the original finite-flat Cartier supports. -/
def affineIdealProductDetExchange (I J : Ideal S)
    [Module.Projective R (S ⧸ affineIdealBase R S I)]
    [Module.Projective R (S ⧸ affineIdealBase R S J)]
    (left : IntegralDeterminantData R K
      (affineIdealBase R S I ⧸
        SubmoduleFiltration.inside
          (affineIdealProductBase R S I J) (affineIdealBase R S I)))
    (right : IntegralDeterminantData R K
      (affineIdealBase R S J ⧸
        SubmoduleFiltration.inside
          (affineIdealProductBase R S I J) (affineIdealBase R S J)))
    (middle : IntegralDeterminantData R K
      (S ⧸ affineIdealProductBase R S I J))
    (qleft : IntegralDeterminantData R K (S ⧸ affineIdealBase R S I))
    (qright : IntegralDeterminantData R K (S ⧸ affineIdealBase R S J)) :
    (left.lattice ⊗[R] qleft.lattice) ≃ₗ[R]
      (right.lattice ⊗[R] qright.lattice) :=
  commonQuotientExchange
    (affineIdealProductBase R S I J)
    (affineIdealBase R S I)
    (affineIdealBase R S J)
    (affineIdealProduct_le_left R S I J)
    (affineIdealProduct_le_right R S I J)
    left right middle qleft qright

/-- The actual two affine quotient determinant constructions agree after
the new ideal-product exchange, with no desired equality postulated. -/
theorem affineIdealProductDetExchange_triangle (I J : Ideal S)
    [Module.Projective R (S ⧸ affineIdealBase R S I)]
    [Module.Projective R (S ⧸ affineIdealBase R S J)]
    (left : IntegralDeterminantData R K
      (affineIdealBase R S I ⧸
        SubmoduleFiltration.inside
          (affineIdealProductBase R S I J) (affineIdealBase R S I)))
    (right : IntegralDeterminantData R K
      (affineIdealBase R S J ⧸
        SubmoduleFiltration.inside
          (affineIdealProductBase R S I J) (affineIdealBase R S J)))
    (middle : IntegralDeterminantData R K
      (S ⧸ affineIdealProductBase R S I J))
    (qleft : IntegralDeterminantData R K (S ⧸ affineIdealBase R S I))
    (qright : IntegralDeterminantData R K (S ⧸ affineIdealBase R S J)) :
    (affineIdealProductDetExchange R S I J
        left right middle qleft qright).trans
      (commonQuotientDetMap
        (affineIdealProductBase R S I J)
        (affineIdealBase R S J)
        (affineIdealProduct_le_right R S I J)
        right middle qright) =
      commonQuotientDetMap
        (affineIdealProductBase R S I J)
        (affineIdealBase R S I)
        (affineIdealProduct_le_left R S I J)
        left middle qleft := by
  exact commonQuotientExchange_triangle
    (affineIdealProductBase R S I J)
    (affineIdealBase R S I)
    (affineIdealBase R S J)
    (affineIdealProduct_le_left R S I J)
    (affineIdealProduct_le_right R S I J)
    left right middle qleft qright

end ArithCoh.DRR.Divisor
