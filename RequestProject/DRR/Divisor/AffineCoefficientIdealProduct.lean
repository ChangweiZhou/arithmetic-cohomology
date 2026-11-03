module

public import RequestProject.DRR.Divisor.AffineIdealProductFiltration
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Actual coefficient-module ideal products: the Cartier quotient diamond

Round 12 built the quotient diamond for the structure module S itself.
The original DRR insertion must instead apply to an arbitrary invertible
coefficient line N, whose sections on an affine chart can be projective
rank one over S without admitting any global basis.

This file treats ANY S-module P, and in particular the actual affine module
of sections of N: I*P, J*P, (IJ)*P are honest S-submodules, then restricted
to the arithmetic base R. Ideal multiplication and the original module
action prove the two inclusions

  (IJ)P <= IP    and    (IJ)P <= JP.

The corresponding two quotient rows, over R, are produced by the previously
proved `SubmoduleFiltration.quotientRow`. An integral determinant exchange
is assembled from BOTH exact rows, with no formal CUBE, arbitrary comparison
scalar, or choice of basis of P.

The key input for the determinant map is projectivity OVER R of P/IP and
P/JP, not projectivity over S (which fails for Cartier quotients).
On arbitrary affine restrictions these R-projectivity hypotheses may also
fail because those restrictions need not be R-finite. They remain explicit.

This proves the coefficient-level *local algebraic* quotient diamond as
a Lean source candidate. Missing geometric work: compare these actual
submodules of P to the corresponding original sheaf kernels, globalize
through the unchanged Čech S6 finite models, and prove that the resulting
quotient exchange agrees with the two original arithmeticInsertion maps
with the correct Koszul signs. It is not a final global DRR result.

No Lean compilation or axiom audit executed for this source.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped TensorProduct
open ArithCoh.DRR.InsertionMaps
open ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  (P : Type*) [AddCommGroup P] [Module S P] [Module R P]
  [IsScalarTower R S P]

/-- The ACTUAL coefficient submodule I*P, restricted to the arithmetic base R.
It is not assumed to be a rank-one FREE S-module. -/
abbrev coefficientIdealBase (I : Ideal S) : Submodule R P :=
  (I • (⊤ : Submodule S P)).restrictScalars R

/-- The actual original product (IJ)*P, with all coefficient-module
multiplication retained. -/
abbrev coefficientIdealProductBase (I J : Ideal S) : Submodule R P :=
  ((I * J) • (⊤ : Submodule S P)).restrictScalars R

/-- The genuine product ideal action lies inside I*P.
Uses the original module action, ideal commutativity and associativity,
not a separately postulated inclusion. -/
theorem coefficientIdealProduct_le_left (I J : Ideal S) :
    coefficientIdealProductBase R S P I J ≤ coefficientIdealBase R S P I := by
  change (I * J) • (⊤ : Submodule S P) ≤
    I • (⊤ : Submodule S P)
  rw [Ideal.mul_comm I J, Submodule.mul_smul]
  exact Submodule.smul_le_right

/-- The same actual product lies inside J*P. -/
theorem coefficientIdealProduct_le_right (I J : Ideal S) :
    coefficientIdealProductBase R S P I J ≤ coefficientIdealBase R S P J := by
  change (I * J) • (⊤ : Submodule S P) ≤
    J • (⊤ : Submodule S P)
  rw [Submodule.mul_smul]
  exact Submodule.smul_le_right

/-- Actual first quotient filtration
  0 -> IP/(IJ)P -> P/(IJ)P -> P/IP -> 0
over the ORIGINAL arithmetic base, with exactness proved by the
submodule-filtration producer. -/
def coefficientIdealProductRowLeft (I J : Ideal S) :
    ExactRow R
      (coefficientIdealBase R S P I ⧸
        SubmoduleFiltration.inside
          (coefficientIdealProductBase R S P I J)
          (coefficientIdealBase R S P I))
      (P ⧸ coefficientIdealProductBase R S P I J)
      (P ⧸ coefficientIdealBase R S P I) :=
  commonQuotientRow
    (coefficientIdealProductBase R S P I J)
    (coefficientIdealBase R S P I)
    (coefficientIdealProduct_le_left R S P I J)

/-- Actual competing quotient filtration
  0 -> JP/(IJ)P -> P/(IJ)P -> P/JP -> 0.
The literal middle quotient is IDENTICAL to the previous row. -/
def coefficientIdealProductRowRight (I J : Ideal S) :
    ExactRow R
      (coefficientIdealBase R S P J ⧸
        SubmoduleFiltration.inside
          (coefficientIdealProductBase R S P I J)
          (coefficientIdealBase R S P J))
      (P ⧸ coefficientIdealProductBase R S P I J)
      (P ⧸ coefficientIdealBase R S P J) :=
  commonQuotientRow
    (coefficientIdealProductBase R S P I J)
    (coefficientIdealBase R S P J)
    (coefficientIdealProduct_le_right R S P I J)

/-- The actual projection to P/IP is the original quotient map on
each section, not a map created from a determinant class. -/
@[simp] theorem coefficientIdealProductRowLeft_projection_mk
    (I J : Ideal S) (x : P) :
    (coefficientIdealProductRowLeft R S P I J).q
      ((coefficientIdealProductBase R S P I J).mkQ x) =
        (coefficientIdealBase R S P I).mkQ x := rfl

/-- Likewise the original restriction quotient P/JP. -/
@[simp] theorem coefficientIdealProductRowRight_projection_mk
    (I J : Ideal S) (x : P) :
    (coefficientIdealProductRowRight R S P I J).q
      ((coefficientIdealProductBase R S P I J).mkQ x) =
        (coefficientIdealBase R S P J).mkQ x := rfl

/-- The subquotient inclusion is literally the original coefficient
section inclusion IP -> P, modulo (IJ)P. -/
@[simp] theorem coefficientIdealProductRowLeft_injection_mk
    (I J : Ideal S) (x : coefficientIdealBase R S P I) :
    (coefficientIdealProductRowLeft R S P I J).i
      ((SubmoduleFiltration.inside
          (coefficientIdealProductBase R S P I J)
          (coefficientIdealBase R S P I)).mkQ x) =
        (coefficientIdealProductBase R S P I J).mkQ (x : P) := rfl

/-- The second subquotient inclusion retains the original section of JP. -/
@[simp] theorem coefficientIdealProductRowRight_injection_mk
    (I J : Ideal S) (x : coefficientIdealBase R S P J) :
    (coefficientIdealProductRowRight R S P I J).i
      ((SubmoduleFiltration.inside
          (coefficientIdealProductBase R S P I J)
          (coefficientIdealBase R S P J)).mkQ x) =
        (coefficientIdealProductBase R S P I J).mkQ (x : P) := rfl

/-- The actual R-linear composite inclusion through I*P:
(IJ)*P -> I*P -> P. It uses the already constructed product
inclusion and the original submodule embedding. -/
def coefficientProductInclusionThroughLeft (I J : Ideal S) :
    coefficientIdealProductBase R S P I J →ₗ[R] P :=
  (coefficientIdealBase R S P I).subtype ∘ₗ
    Submodule.inclusion (coefficientIdealProduct_le_left R S P I J)

/-- The actual R-linear composite inclusion through J*P. -/
def coefficientProductInclusionThroughRight (I J : Ideal S) :
    coefficientIdealProductBase R S P I J →ₗ[R] P :=
  (coefficientIdealBase R S P J).subtype ∘ₗ
    Submodule.inclusion (coefficientIdealProduct_le_right R S P I J)

/-- The two *geometric coefficient* inclusion paths into P are STRICTLY
the same map: both send an original product-ideal section to itself.
This is the local multiplication square that the global original sheaf
double-insertion square must transport to the actual Čech/S6 model.
No CUBE equation, arbitrary comparison, or determinant class is used. -/
theorem coefficientProductInclusions_commute (I J : Ideal S) :
    coefficientProductInclusionThroughLeft R S P I J =
      coefficientProductInclusionThroughRight R S P I J := by
  apply LinearMap.ext
  intro x
  rfl

/-- Both sides of the original local multiplication square literally
are the product-ideal section, in any coefficient module P. -/
@[simp] theorem coefficientProductInclusionThroughLeft_apply
    (I J : Ideal S) (x : coefficientIdealProductBase R S P I J) :
    coefficientProductInclusionThroughLeft R S P I J x = (x : P) := rfl

@[simp] theorem coefficientProductInclusionThroughRight_apply
    (I J : Ideal S) (x : coefficientIdealProductBase R S P I J) :
    coefficientProductInclusionThroughRight R S P I J x = (x : P) := rfl

variable {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K]

/-- ORIGINAL coefficient module P, two true Cartier ideal actions,
and their actual finite-projective arithmetic quotient determinants.
A genuine integral line-level exchange, constructed from exact rows.
No sheaf basis or equality of abstract Picard classes is used. -/
def coefficientIdealProductDetExchange
    (I J : Ideal S)
    [Module.Projective R (P ⧸ coefficientIdealBase R S P I)]
    [Module.Projective R (P ⧸ coefficientIdealBase R S P J)]
    (qI : IntegralDeterminantData R K
      (coefficientIdealBase R S P I ⧸
        SubmoduleFiltration.inside
          (coefficientIdealProductBase R S P I J)
          (coefficientIdealBase R S P I)))
    (qJ : IntegralDeterminantData R K
      (coefficientIdealBase R S P J ⧸
        SubmoduleFiltration.inside
          (coefficientIdealProductBase R S P I J)
          (coefficientIdealBase R S P J)))
    (qIJ : IntegralDeterminantData R K
      (P ⧸ coefficientIdealProductBase R S P I J))
    (pI : IntegralDeterminantData R K
      (P ⧸ coefficientIdealBase R S P I))
    (pJ : IntegralDeterminantData R K
      (P ⧸ coefficientIdealBase R S P J)) :
    (qI.lattice ⊗[R] pI.lattice) ≃ₗ[R]
      (qJ.lattice ⊗[R] pJ.lattice) :=
  commonQuotientExchange
    (coefficientIdealProductBase R S P I J)
    (coefficientIdealBase R S P I)
    (coefficientIdealBase R S P J)
    (coefficientIdealProduct_le_left R S P I J)
    (coefficientIdealProduct_le_right R S P I J)
    qI qJ qIJ pI pJ

/-- The genuine coefficient-ideal determinant exchange is compatible
with both original quotient determinant rows, via their common target.
This is map equality on original integral lattices, not merely on classes. -/
theorem coefficientIdealProductDetExchange_triangle
    (I J : Ideal S)
    [Module.Projective R (P ⧸ coefficientIdealBase R S P I)]
    [Module.Projective R (P ⧸ coefficientIdealBase R S P J)]
    (qI : IntegralDeterminantData R K
      (coefficientIdealBase R S P I ⧸
        SubmoduleFiltration.inside
          (coefficientIdealProductBase R S P I J)
          (coefficientIdealBase R S P I)))
    (qJ : IntegralDeterminantData R K
      (coefficientIdealBase R S P J ⧸
        SubmoduleFiltration.inside
          (coefficientIdealProductBase R S P I J)
          (coefficientIdealBase R S P J)))
    (qIJ : IntegralDeterminantData R K
      (P ⧸ coefficientIdealProductBase R S P I J))
    (pI : IntegralDeterminantData R K
      (P ⧸ coefficientIdealBase R S P I))
    (pJ : IntegralDeterminantData R K
      (P ⧸ coefficientIdealBase R S P J)) :
    (coefficientIdealProductDetExchange R S P I J qI qJ qIJ pI pJ).trans
      (commonQuotientDetMap
        (coefficientIdealProductBase R S P I J)
        (coefficientIdealBase R S P J)
        (coefficientIdealProduct_le_right R S P I J)
        qJ qIJ pJ) =
      commonQuotientDetMap
        (coefficientIdealProductBase R S P I J)
        (coefficientIdealBase R S P I)
        (coefficientIdealProduct_le_left R S P I J)
        qI qIJ pI :=
  commonQuotientExchange_triangle
    (coefficientIdealProductBase R S P I J)
    (coefficientIdealBase R S P I)
    (coefficientIdealBase R S P J)
    (coefficientIdealProduct_le_left R S P I J)
    (coefficientIdealProduct_le_right R S P I J)
    qI qJ qIJ pI pJ

end ArithCoh.DRR.Divisor
