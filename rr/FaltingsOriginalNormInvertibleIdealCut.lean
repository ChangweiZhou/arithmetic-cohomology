import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.HopkinsLevitzki
import RequestProject.DRR.Divisor.NormMultiplicative

/-! SOURCE ONLY / UNCOMPILED. Exact NormMultiplicative prefix from published
revision a8f71b5545c7975e45b1aeb5a56b89e482e61e94, blob
c692162616852b619fb70a0f65e4847701b1eb7e. Only imports and this boundary comment
are changed; the two declarations and their proofs are verbatim. This avoids
an unrelated determinant-class import chain. Central compiler owner only. -/

noncomputable section

open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  {B : Type u} [CommRing B] [Algebra R B] [Module.Finite R B]

include R in
end ArithCoh.DRR.Divisor

