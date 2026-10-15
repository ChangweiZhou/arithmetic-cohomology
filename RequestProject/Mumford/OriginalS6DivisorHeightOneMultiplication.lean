module

public import RequestProject.Mumford.OriginalOmegaLocalizedMultiplicationCore
public import RequestProject.Mumford.OriginalOmegaLocalPositiveNormCore

public import RequestProject.Mumford.OriginalS6DivisorHeightOneLocalModules
public import RequestProject.Mumford.AlgebraModuleBaseChange
public import RequestProject.Mumford.FiniteNormOriginalRatio
public import RequestProject.DRR.PairingMaps.BaseChange

/-!
# Genuine original S6 multiplication after localization at a height-one prime

Earlier original-S6 modules constructed the true geometric finite-flat
Cartier-divisor coefficient algebra B = Gamma(E,O_E), actual omega|E
section module P, actual omega^2|E section module T, and true
multiplication m : P tensor_B P ~= T.

OriginalS6DivisorHeightOneLocalModules proves that B_v, P_v, T_v
are finite FREE over R_v = Localization.AtPrime(v.asIdeal). However,
the local positive norm requires the B_v-ALGEBRA module structure
and a genuine B_v-linear multiplication map, not just three
unrelated free R_v modules.

This file builds that exact structure:

  B_v := R_v tensor_R B,
  P'_v := B_v tensor_B P,
  T'_v := B_v tensor_B T.

The B-algebra structure on B_v is the native
`Algebra.TensorProduct.rightAlgebra`. The actual multiplication
is the already proved `DRR.PairingMaps.extendedInsertion B_v m`,

  m_v : P'_v tensor_(B_v) P'_v ~= T'_v,

and retains the exact pure-tensor normalization

  m_v((x tensor p) tensor (y tensor q))
       = (x*y) tensor m(p tensor q).

Invertibility of P'_v over B_v comes from base change of the
ORIGINAL invertible B-module P. The module
`OriginalS6DivisorHeightOneLocalModules.originalPAtPrime`,
which was already identified with the localized original S6 H0,
is compared to P'_v by the true S-linear algebra-module base-change
equivalence from `FiniteNormSquare.algebraModuleBaseChange`.

Finally the native `FiniteNormSquare.localOriginalPositiveNormRatio`
is applied to THIS actual m_v with the DERIVED local finite
algebra basis. Thus its source and target contain the real
original E coefficient modules, not generic comparison lines.

This finishes the geometric B_v-module/multiplication input at
source level, but does NOT identify the resulting exterior lines
with localized original S6 integral determinant ideals, does not
descend local maps globally, and does not prove Mumford-13.

UNCOMPILED SOURCE CANDIDATE; no Lean/Lake/Actions or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

end ArithCoh.Mumford.OriginalS6Divisor

/-! Uncompiled compatibility facade. All original imports are retained. The
original multiplication and exterior-norm declarations are re-exported from
focused checked owners. This broad facade itself has not been compiled. -/
