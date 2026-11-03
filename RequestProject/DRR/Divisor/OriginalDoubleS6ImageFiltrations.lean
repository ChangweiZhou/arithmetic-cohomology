module

public import RequestProject.DRR.Divisor.OriginalDoubleS6ImageDiamond
public import RequestProject.DRR.InsertionMaps.SubcomplexFiltration

/-!
# Actual 3x3 graded S6 subcomplex filtrations of BOTH original Cartier orders

The original two-Cartier S6 image diamond was just built as ACTUAL
submodules of the existing original smart Čech complex of N,
in each cochain degree, with proved:

  J0 ≤ B0, J1 ≤ B1;   J0 ≤ D0, J1 ≤ D1,
  d(J0) ≤ J1;          d(B0) ≤ B1;  d(D0) ≤ D1.

Unlike a generic algebraic filtration wrapper, each of these
inclusions is the image of the actual original geometric E/F
double-insertion map or original single-divisor inclusion,
and the E-side follows from the original double-kernel S6 exchange.

The ALREADY PROVED `SubcomplexFiltration` consumes only those
ACTUAL inclusions and actual stable differentials and constructs
the four degreewise exact two-term sequences and their 3-by-3
filtration squares, in BOTH divisor orders.

The resulting `originalS6FlagF_square0/square1` and
`originalS6FlagE_square0/square1` are GENUINE original S6
`FiltrationSquare` objects, not an equality assumed between
final determinant lines. Their degree-one squares are retained
in full, including the differential's integral cokernel/torsion.

Next geometric obligation is to identify the quotient complexes of
these image flags with the ORIGINAL `restrictQuot` and total
supported quotient S6 complexes via canonical quotient maps,
then transport the resulting 3x3 diagrams to genuine finite
projective models of the original (possibly nonacyclic) line
complexes. Only then can the already available
`canonicalInsertionMap_filtration` provide the full Koszul-signed
equality of the actual `arithmeticTwoStageInsertion` maps.

Original raw Čech modules are generally NOT finite projective
over O_K. No false projectivity assumption is added here.

Uncompiled Lean source candidates; no #print axioms executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Actual ORIGINAL S6 subcomplex filtration for E inserted into
N(-F), then F into N: construct its full four-short-exact
two-term diagram from the literal image submodules of N. -/
def originalS6FlagF_innerSequence
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  SubcomplexFiltration.innerSequence
    (commonCechTruncation C N)
    (originalDoubleS6Image0 C E F N)
    (originalSingleS6Image0 C F N hN)
    (originalDoubleS6Image1 C E F N)
    (originalSingleS6Image1 C F N hN)
    (originalDoubleS6Image0_le_F C E F N hN)
    (originalDoubleS6Image1_le_F C E F N hN)
    (originalDoubleS6Image_stable C E F N)
    (originalSingleS6Image_stable C F N hN)

/-- The original F path's degree-zero 3x3 FiltrationSquare:
not an assumed determinant commutativity condition. -/
theorem originalS6FlagF_square0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  SubcomplexFiltration.square0
    (commonCechTruncation C N)
    (originalDoubleS6Image0 C E F N)
    (originalSingleS6Image0 C F N hN)
    (originalDoubleS6Image1 C E F N)
    (originalSingleS6Image1 C F N hN)
    (originalDoubleS6Image0_le_F C E F N hN)
    (originalDoubleS6Image1_le_F C E F N hN)
    (originalDoubleS6Image_stable C E F N)
    (originalSingleS6Image_stable C F N hN)

/-- The original F path's degree-one 3x3 FiltrationSquare,
on the true degree-one Čech CYCLES, not a vanishing assumption. -/
theorem originalS6FlagF_square1
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  SubcomplexFiltration.square1
    (commonCechTruncation C N)
    (originalDoubleS6Image0 C E F N)
    (originalSingleS6Image0 C F N hN)
    (originalDoubleS6Image1 C E F N)
    (originalSingleS6Image1 C F N hN)
    (originalDoubleS6Image0_le_F C E F N hN)
    (originalDoubleS6Image1_le_F C E F N hN)
    (originalDoubleS6Image_stable C E F N)
    (originalSingleS6Image_stable C F N hN)

/-- ACTUAL opposite original S6 subcomplex filtration for F
inserted into N(-E), then E into N, with the SAME double-kernel
image J0/J1 and SAME original ambient Čech complex of N. -/
def originalS6FlagE_innerSequence
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  SubcomplexFiltration.innerSequence
    (commonCechTruncation C N)
    (originalDoubleS6Image0 C E F N)
    (originalSingleS6Image0 C E N hN)
    (originalDoubleS6Image1 C E F N)
    (originalSingleS6Image1 C E N hN)
    (originalDoubleS6Image0_le_E C E F N hN)
    (originalDoubleS6Image1_le_E C E F N hN)
    (originalDoubleS6Image_stable C E F N)
    (originalSingleS6Image_stable C E N hN)

/-- Original E path: the ACTUAL degree-zero original S6 3x3
filtration square, with the SAME double-kernel image as F path. -/
theorem originalS6FlagE_square0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  SubcomplexFiltration.square0
    (commonCechTruncation C N)
    (originalDoubleS6Image0 C E F N)
    (originalSingleS6Image0 C E N hN)
    (originalDoubleS6Image1 C E F N)
    (originalSingleS6Image1 C E N hN)
    (originalDoubleS6Image0_le_E C E F N hN)
    (originalDoubleS6Image1_le_E C E F N hN)
    (originalDoubleS6Image_stable C E F N)
    (originalSingleS6Image_stable C E N hN)

/-- Original E path: the ACTUAL degree-one original S6 3x3
filtration square with original full integral cycle terms. -/
theorem originalS6FlagE_square1
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  SubcomplexFiltration.square1
    (commonCechTruncation C N)
    (originalDoubleS6Image0 C E F N)
    (originalSingleS6Image0 C E N hN)
    (originalDoubleS6Image1 C E F N)
    (originalSingleS6Image1 C E N hN)
    (originalDoubleS6Image0_le_E C E F N hN)
    (originalDoubleS6Image1_le_E C E F N hN)
    (originalDoubleS6Image_stable C E F N)
    (originalSingleS6Image_stable C E N hN)

end ArithCoh.DRR.Divisor
