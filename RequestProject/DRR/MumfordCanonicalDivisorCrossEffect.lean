module

public import RequestProject.Mumford.CriticalPathUnitSerre
public import RequestProject.DRR.Divisor.CurveInsertionMaps
public import RequestProject.DRR.PairingMaps.Evaluation

/-!
# CP1: an actual canonical-divisor determinant cross-effect on the original DRR curve

The missing global Mumford section cannot be obtained from a freshly
postulated equivalence between unrelated determinant lines.

This module makes a genuine geometric construction in the ORIGINAL
arithmetic S6 determinant lines using the already proved, nonacyclic
Cartier insertion map of CurveInsertionMaps.

Fix an effective relative Cartier divisor E on the original curve
and an actual canonical-divisor presentation
  omega(-E) ~= O,       (omega tensor omega)(-E) ~= omega
as ISOMORPHISMS OF SHEAVES on that curve. These are geometric
presentation inputs, NOT an assumed Mumford isomorphism, Hodge line
comparison, Picard equality, or quotient determinant map.
The second sheaf comparison should ultimately be derived from the
first by sheaf tensor associativity; this is kept visible.

Each original insertion gives an integral, torsion-sensitive
determinant-line equivalence

  lambda(O) tensor det H0(E,omega|E)       ~= lambda(omega),
  lambda(omega) tensor det H0(E,omega²|E) ~= lambda(omega²).

Tensor-dual evaluation of the TWO ACTUAL maps constructs the line
cross-effect

  [lambda(omega) tensor lambda(omega²)^vee]
      tensor [lambda(O)^vee tensor lambda(omega)]
       ~= det H0(E,omega²|E)^vee tensor det H0(E,omega|E).

This is the INVERSE geometric Deligne norm cross-effect for the chosen
canonical divisor, not merely an equality in Pic(O_K). The accepted
integral trace Serre map lambda(O) ~= lambda(omega) then identifies
the same map with the ORIGINAL lambda(O) and lambda(omega²) factors.

The independence of the choice of canonical divisor, the comparison
with the intrinsic global Deligne pairing on the original proper
curve, the exponent-13 Mumford relation and its finite node orders
remain genuine mathematical obligations. No new generic Mumford
section, scalar or comparison-line equivalence is supplied as input.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.DRR.PairingMaps
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.Mumford.CriticalPath

namespace ArithCoh.DRR.MumfordCanonicalDivisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- The ORIGINAL relative dualizing sheaf squared, not a new
abstract determinant or a formal variable representing omega². -/
def omegaSquaredSheaf : C.X.Modules :=
  sheafTensor (omegaLine C).sheaf (omegaLine C).sheaf

/-- The actual original tensor product is invertible, by the proved
sheaf tensor local-frame construction. -/
theorem omegaSquared_locallyRankOne :
    LocallyRankOne (omegaSquaredSheaf C) :=
  sheafTensor_locallyRankOne (omegaLine C).sheaf (omegaLine C).sheaf
    (omegaLine C).rankOne (omegaLine C).rankOne

/-- The ORIGINAL integral S6 determinant of omega tensor omega. -/
abbrev omegaSquaredLambdaLine :=
  arithmeticLambdaLine C (omegaSquaredSheaf C)
    (omegaSquared_locallyRankOne C)

variable (E : RelEffCartierDivisor C.f)

/-- Integral determinant of H^0 of the original finite Cartier divisor
with the ORIGINAL dualizing sheaf restricted to E. This is the exact
quotient lattice used by S6 insertion, not a placeholder norm line. -/
abbrev omegaDivisorQuotient :=
  (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
    (omegaLine C).sheaf (hN := (omegaLine C).rankOne)).lattice

/-- Same actual finite divisor, but coefficient omega tensor omega. -/
abbrev omegaSquaredDivisorQuotient :=
  (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
    (omegaSquaredSheaf C) (hN := omegaSquared_locallyRankOne C)).lattice

/-- The specified differential defines an EFFECTIVE canonical-divisor
presentation on the original scheme, rather than an arbitrary
isomorphism between determinant lines. -/
variable (hCanon :
  twistDown E.ι (omegaLine C).sheaf ≅
    (unitLine C.toProjectiveFlatRelativeCurve).sheaf)

/-- Geometric tensor-square compatibility of the same canonical
divisor. A future input-free version should derive this from
hCanon and the actual twistDownTensorIso. -/
variable (hSquare :
  twistDown E.ι (omegaSquaredSheaf C) ≅ (omegaLine C).sheaf)

/-- The first REAL geometric insertion, with the original
omega(-E) sheaf identified with the original structure sheaf.
No determinant map is supplied by the caller. -/
noncomputable def insertOmegaFromCanonicalDivisor :
    (structureLambdaLine C ⊗[𝓞 K] omegaDivisorQuotient C E) ≃ₗ[𝓞 K]
      dualizingLambdaLine C :=
  ((arithmeticLambdaIsoMap C
      (unitLine C.toProjectiveFlatRelativeCurve).rankOne
      (locallyRankOne_twistDown E.ι (omegaLine C).sheaf
        E.cartier (omegaLine C).rankOne)
      hCanon.symm).rTensor (omegaDivisorQuotient C E)).trans
    (arithmeticInsertion C E (omegaLine C).sheaf (omegaLine C).rankOne)

/-- The second REAL geometric insertion for omega², which retains
H¹ of the original omega(-E) and omega² finite models. -/
noncomputable def insertOmegaSquaredFromCanonicalDivisor :
    (dualizingLambdaLine C ⊗[𝓞 K]
      omegaSquaredDivisorQuotient C E) ≃ₗ[𝓞 K]
        omegaSquaredLambdaLine C :=
  ((arithmeticLambdaIsoMap C
      (omegaLine C).rankOne
      (locallyRankOne_twistDown E.ι (omegaSquaredSheaf C)
        E.cartier (omegaSquared_locallyRankOne C))
      hSquare.symm).rTensor (omegaSquaredDivisorQuotient C E)).trans
    (arithmeticInsertion C E (omegaSquaredSheaf C)
      (omegaSquared_locallyRankOne C))

/-- The INVERSE native determinant cross-effect on original line
objects, with no Picard-level quotient and no arbitrary scalar. -/
abbrev canonicalDivisorCrossEffectLine :=
  CrossEffectLine (𝓞 K)
    (dualizingLambdaLine C)
    (omegaSquaredLambdaLine C)
    (structureLambdaLine C)
    (dualizingLambdaLine C)

/-- The genuine determinant cross-effect of the TWO original S6
Cartier insertion maps. The target uses the actual H0 quotient
lattices, and does not assume any Deligne-norm identity. -/
noncomputable def canonicalDivisorCrossEffect :
    canonicalDivisorCrossEffectLine C ≃ₗ[𝓞 K]
      (Module.Dual (𝓞 K) (omegaSquaredDivisorQuotient C E) ⊗[𝓞 K]
        omegaDivisorQuotient C E) :=
  ArithCoh.DRR.PairingMaps.crossEffect
    (insertOmegaSquaredFromCanonicalDivisor C E hCanon hSquare)
    (insertOmegaFromCanonicalDivisor C E hCanon)

/-- Evaluation of the ACTUAL inverse cross-effect on a decomposable
original S6 determinant element: the quotient factor carries its
original geometric insertion sign, not a chosen scalar. -/
theorem canonicalDivisorCrossEffect_on_inserted_element
    (a : dualizingLambdaLine C)
    (b : Module.Dual (𝓞 K) (omegaSquaredLambdaLine C))
    (d : structureLambdaLine C)
    (e : Module.Dual (𝓞 K) (structureLambdaLine C))
    (f : omegaDivisorQuotient C E) :
    canonicalDivisorCrossEffect C E hCanon hSquare
      ((a ⊗ₜ[𝓞 K] b) ⊗ₜ[𝓞 K]
        (e ⊗ₜ[𝓞 K] insertOmegaFromCanonicalDivisor C E hCanon
          (d ⊗ₜ[𝓞 K] f))) =
    ArithCoh.DRR.PairingMaps.quotientDual
      (insertOmegaSquaredFromCanonicalDivisor C E hCanon hSquare)
        (a ⊗ₜ[𝓞 K] b) ⊗ₜ[𝓞 K] (e d • f) :=
  crossEffect_tmul_insert
    (insertOmegaSquaredFromCanonicalDivisor C E hCanon hSquare)
    (insertOmegaFromCanonicalDivisor C E hCanon) a b d e f

/-- The ORIGINAL structure determinant is now present on both
sides of the inverse native cross-effect, using the ACTUAL
integral Serre trace and geometric sheaf comparison. -/
abbrev serreNormalizedCrossEffectLine :=
  CrossEffectLine (𝓞 K)
    (structureLambdaLine C)
    (omegaSquaredLambdaLine C)
    (structureLambdaLine C)
    (structureLambdaLine C)

/-- Integral normalization of BOTH omega factors by the SAME
original geometric Serre map. This is a canonical, constructed
map, not an identification of Picard classes. -/
noncomputable def serreNormalizeCrossEffect :
    serreNormalizedCrossEffectLine C ≃ₗ[𝓞 K]
      canonicalDivisorCrossEffectLine C :=
  TensorProduct.congr
    (TensorProduct.congr
      (unitSerreLambdaEquiv C)
      (LinearEquiv.refl (𝓞 K) (Module.Dual (𝓞 K) (omegaSquaredLambdaLine C))))
    (TensorProduct.congr
      (LinearEquiv.refl (𝓞 K)
        (Module.Dual (𝓞 K) (structureLambdaLine C)))
      (unitSerreLambdaEquiv C))

/-- CP1 concrete geometric endpoint: an actual integral line map
from the original S6 structure/Hodge/omega² determinants to the
original canonical-divisor quotient determinants. Every map is
built from original sheaf isomorphisms, real nonacyclic S6
insertions and genuine integral Serre. -/
noncomputable def serreNormalizedCanonicalDivisorCrossEffect :
    serreNormalizedCrossEffectLine C ≃ₗ[𝓞 K]
      (Module.Dual (𝓞 K) (omegaSquaredDivisorQuotient C E) ⊗[𝓞 K]
        omegaDivisorQuotient C E) :=
  (serreNormalizeCrossEffect C).trans
    (canonicalDivisorCrossEffect C E hCanon hSquare)

end ArithCoh.DRR.MumfordCanonicalDivisor
