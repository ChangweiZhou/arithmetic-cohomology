module

public import RequestProject.Mumford.OriginalS6DeterminantScalarExtension
public import RequestProject.Mumford.OriginalS6CanonicalDivisorNormInput

/-!
# ORIGINAL omega and omega² S6 quotient determinant ideals after scalar localization

The previous module established a new exact determinant-ideal identity
on the same ORIGINAL generic module for ANY native
`SerreLambda.IntegralDeterminantData`:

  detIdeal_(S) p.basis (span_S (canLattice_R M)) = span_S p.lattice.

This file attaches that identity directly to the original
nonacyclic S6 divisor quotient data

  Q1 = det_R H0(E, omega|E),
  Q2 = det_R H0(E, omega²|E),

with the SAME divisor E and the SAME original omega atlas a.

The two original p.basis objects come from the ACTUAL
`originalOmegaQuotientChartData` and
`originalOmegaSquaredQuotientChartData`.
Their p.lattice are literally the original
`omegaDivisorQuotient C E` and
`omegaSquaredDivisorQuotient C E`: no new generic basis,
Picard class or auxiliary norm scalar enters.

An extension S is a commutative O_K-algebra embedded in the
original generic K. To specialize to a height-one prime, take
S = Localization.AtPrime v.asIdeal with its native action
on the ORIGINAL generic module through K; that action and its
scalar-tower laws are explicit typeclass assumptions here
rather than an unproved assertion of compatibility.

The resulting positive original local quotient line is exactly

    span_S(Q2) tensor_S (span_S(Q1))^dual,

with the correct orientation for the finite-flat norm.
No *map* from this line to the geometric norm line is asserted.

Remaining G1.8: compare the genuine Frac(S)-based local
`originalOmegaLocalS6PositiveNorm` with this exact
K-based original S6 line, including the semilinear
field transport and determinant scalar. G1.9 gluing and
global Mumford-13 remain open.

SOURCE CANDIDATE ONLY; no Lean compilation or axiom audit.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor
open ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

variable (S : Type*) [CommRing S]
  [Algebra (𝓞 K) S] [Algebra S K]
  [IsScalarTower (𝓞 K) S K]

private abbrev Q1H0 :=
  HR (baseHom (E.ι ≫ C.f))
    ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0

private abbrev Q2H0 :=
  HR (baseHom (E.ι ≫ C.f))
    ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0

-- S acts on these ORIGINAL K-generic modules via S -> K.
-- The scalar-tower assumptions ensure this action has the same
-- restriction to the original O_K-action used to define S6.
variable
  [Module S (K ⊗[𝓞 K] Q1H0 C E)]
  [IsScalarTower (𝓞 K) S (K ⊗[𝓞 K] Q1H0 C E)]
  [IsScalarTower S K (K ⊗[𝓞 K] Q1H0 C E)]
  [Module S (K ⊗[𝓞 K] Q2H0 C E)]
  [IsScalarTower (𝓞 K) S (K ⊗[𝓞 K] Q2H0 C E)]
  [IsScalarTower S K (K ⊗[𝓞 K] Q2H0 C E)]

/-- The original Q1 determinant IDEAL, extended to the
scalar ring S inside the SAME original number field K. -/
def originalOmegaQ1ExtendedIdeal : Submodule S K :=
  Submodule.span S
    ((omegaDivisorQuotient C E : Submodule (𝓞 K) K) : Set K)

/-- The same original Q2 determinant ideal for the true
omega-squared Cartier-divisor quotient H0. -/
def originalOmegaSquaredQ2ExtendedIdeal : Submodule S K :=
  Submodule.span S
    ((omegaSquaredDivisorQuotient C E : Submodule (𝓞 K) K) : Set K)

/-- The ACTUAL original Q1 determinant-ideal localization equation,
with its ORIGINAL p.basis fixed. This follows from native
`IntegralDeterminantData.lattice_eq` and the proved exact
determinant scalar-extension formula, not from Picard equality. -/
theorem originalOmegaQ1DetIdeal_extended :
    detIdeal (originalOmegaQuotientChartData C E a).basis
      (Submodule.span S
        (canLattice (𝓞 K) K (Q1H0 C E) :
          Set (K ⊗[𝓞 K] Q1H0 C E))) =
    originalOmegaQ1ExtendedIdeal C E S := by
  have h := originalS6DetIdeal_scalarExtended (S := S)
    (originalOmegaQuotientChartData C E a)
  simpa only [originalOmegaQuotientChartData_lattice,
    originalS6ScalarExtendedCanonicalLattice,
    originalS6ScalarExtendedDeterminantLattice,
    originalOmegaQ1ExtendedIdeal] using h

/-- The same EXACT original S6 Q2 determinant-ideal localization,
using the actual omega-squared original H0 generic basis and the
SAME original Cartier divisor, with no sign or norm choice. -/
theorem originalOmegaSquaredQ2DetIdeal_extended :
    detIdeal (originalOmegaSquaredQuotientChartData C E a).basis
      (Submodule.span S
        (canLattice (𝓞 K) K (Q2H0 C E) :
          Set (K ⊗[𝓞 K] Q2H0 C E))) =
    originalOmegaSquaredQ2ExtendedIdeal C E S := by
  have h := originalS6DetIdeal_scalarExtended (S := S)
    (originalOmegaSquaredQuotientChartData C E a)
  simpa only [originalOmegaSquaredQuotientChartData_lattice,
    originalS6ScalarExtendedCanonicalLattice,
    originalS6ScalarExtendedDeterminantLattice,
    originalOmegaSquaredQ2ExtendedIdeal] using h

/-- THE ORIGINAL positive Q2/Q1 local integral quotient line,
formed directly from the localizations of the SAME original
global S6 determinant ideals, not from locally invented frames. -/
abbrev originalPositiveS6QuotientLineExtended :=
  originalOmegaSquaredQ2ExtendedIdeal C E S ⊗[S]
    Module.Dual S (originalOmegaQ1ExtendedIdeal C E S)

end ArithCoh.Mumford.OriginalS6Divisor
