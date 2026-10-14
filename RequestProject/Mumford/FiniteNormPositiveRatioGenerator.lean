module

public import RequestProject.Mumford.LocalPositiveNormRatioCore

public import RequestProject.Mumford.PositiveNormRatioCore

public import RequestProject.Mumford.FiniteNormOriginalRatio
public import RequestProject.Mumford.FiniteNormGeometricMultiplication
public import RequestProject.DRR.PairingMaps.Evaluation

/-!
# Unit normalization of the ACTUAL POSITIVE finite norm map

The genuine finite-norm multiplication theorem already proves
an R-linear exterior determinant square
    s : X ⊗ Z ~= Y ⊗ Y
for the actual B-linear product-section multiplication, and
`localNormSquareAlongMultiplication_generator` proves it maps
the transported product-frame top wedge tensored with det B
to the TWO coefficient-frame top wedges with coefficient ONE.

However the original canonical divisor needs the POSITIVE
quotient-line form, not just the exterior square:

  ratioFromNormSquare s :
      X ⊗ Y^dual ~= Y ⊗ Z^dual.

Here we evaluate that *ACTUAL constructed line equivalence*
on genuine normalized generators, using the native
`PairingMaps.quotient_tmul_insert` and the canonical inverse-
line evaluation maps.

If s(x⊗z)=y⊗y, and genuine dual frame functionals fY,fZ
satisfy fY(y)=fZ(z)=1, then

  ratioFromNormSquare s (x⊗fY) = y⊗fZ.

This is equality of ACTUAL integral tensor elements, not
a rank/class argument or a postulated norm comparison.

We instantiate it for the actual finite local algebra B,
invertible B-coefficient module P, and genuine geometric
multiplication m:P⊗_B P ~= T. The local input vectors
are precisely `detVector` of the transported original
section bases, with duals from `detCoordinate`.

Thus the positive norm is unit-normalized on those SAME
local frames, giving the missing map-level normalization
needed before transporting to the fixed original S6
Q1/Q2/B generic coordinates and the already constructed
delta_P,delta_T,delta_B determinant scalars.

This is a LOCAL coefficient-one result; no global S6
Q2/Q1 norm map, Deligne isomorphism or Mumford-13 section
is asserted here.

Uncompiled source candidate. No Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

-- ActualPositiveRatioUnitNormalization moved to PositiveNormRatioCore.

-- ActualGeometricMultiplication moved to LocalPositiveNormRatioCore.

end ArithCoh.Mumford.FiniteNormSquare
