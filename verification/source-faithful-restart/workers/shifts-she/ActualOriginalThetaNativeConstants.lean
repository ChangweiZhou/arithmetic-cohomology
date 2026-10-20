import SourceThetaDataCarrier
import ActualThetaKummerSourceTypes

/-!
# The completion-compatible constant embedding, independent of any arithmetic bundle

`PadicAlgCl p = AlgebraicClosure ℚ_p` is algebraic over the ORIGINAL completion
`K = completionAt D.Kt (D.V.sectFin w)` through the actual `completionEmbedding`, and the
genuine function-field closure `FunctionClosure = Genuine.Ω E` is an algebraically closed
`K`-algebra.  Hence there is a `K`-algebra embedding

  `nativeConstants : PadicAlgCl p →ₐ[K] FunctionClosure`,

and it satisfies the source constant-pinning condition `PreservesNativeConstants`
(`c ∘ completionEmbedding = functionFieldBase`) by construction.

This is constructed WITHOUT `ArithmeticProjection`, without a path, a section square or any
surjectivity statement.  It is one fixed choice; any two such embeddings differ by a
`K`-automorphism of `PadicAlgCl` (not used here).
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaNativeConstants
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualLocalFieldRealization
attribute [local instance low] Classical.propDecidable

variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)

/-- The ORIGINAL selected completion. -/
abbrev K := Iut.completionAt D.Kt (D.V.sectFin w)

local instance nativePadic : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w] (K h27 D w) :=
  Iut.LocalConstruct.padicAlgebra (ActualNonarchPrimeStrip.primeFact D w).out
local instance constantsAlgebra :
    Algebra (K h27 D w) (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  (completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toRingHom.toAlgebra

instance constantsTower : IsScalarTower ℚ_[ActualNonarchPrimeStrip.prime D w] (K h27 D w)
    (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  IsScalarTower.of_algebraMap_eq fun a =>
    ((completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).commutes a).symm

instance constants_isAlgebraic :
    Algebra.IsAlgebraic (K h27 D w) (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  Algebra.IsAlgebraic.tower_top (K := ℚ_[ActualNonarchPrimeStrip.prime D w]) (K h27 D w)

/-- The original completion constants inside the genuine function-field closure. -/
local instance functionAlgebra : Algebra (K h27 D w) (FunctionClosure h27 D w) :=
  (functionFieldBase h27 D w).toAlgebra

/-- **The completion-compatible constant embedding**, as a `K`-algebra map. -/
def nativeConstantsAlg :
    PadicAlgCl (ActualNonarchPrimeStrip.prime D w) →ₐ[K h27 D w] FunctionClosure h27 D w :=
  IsAlgClosed.lift

/-- The constant embedding as the ring map used by the source interface. -/
def nativeConstants :
    PadicAlgCl (ActualNonarchPrimeStrip.prime D w) →+* FunctionClosure h27 D w :=
  (nativeConstantsAlg h27 D w).toRingHom

/-- **Constant pinning**: the embedding extends the ORIGINAL completion embedding. -/
theorem nativeConstants_preserves :
    PreservesNativeConstants h27 D w (nativeConstants h27 D w) := fun x =>
  (nativeConstantsAlg h27 D w).commutes x

end Iut.SourceFaithful.ActualOriginalThetaNativeConstants
