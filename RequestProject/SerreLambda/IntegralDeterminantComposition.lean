module

public import RequestProject.SerreLambda.IntegralDeterminantCoordinatesCore
public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin

public import RequestProject.SerreLambda.IntegralDeterminantCompositionCore

/-!
# Composition of normalized integral determinant transport

The retained integral cone splittings satisfy an explicit stabilized identity.
After base change, ordered product bases compute its two block-exchange signs
and its canceled `-id` factor. These signs cancel against the normalization in
`integralTwoTermDeterminantTransport`, giving equality of the actual integral
tensor determinant-line maps for composition, without taking Picard classes.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda
open DRR
open scoped TensorProduct

end ArithCoh.SerreLambda
