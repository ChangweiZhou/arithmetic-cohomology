import SourceThetaDataCarrier
import ActualOriginalAllLogDiagramVerticesFields
import ActualHolomorphicPrimeStrip
import Iut.Anabelian.Genuine.Realize
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Exact global-core descent endpoint, before the global Kummer source binding

IUT I Remark3.1.7(i), pp66–67 and Example5.1(i), pp123–124; II4.7(i),(iii),
pp140–143 and4.8. This accepts the earlier genuine descent of the ORIGINAL
core C_F to Fmod in its actual coarse-coordinate/stabilizer presentation.
It derives the actual coordinate/function-field map; no source existence is
asserted. In particular Gal(Fsol/Fmod) is NOT called pi1^{kappa-sol}(C_Fmod).

The remaining joint source input must include the pointed global core cover
category, actual kappa-coric and infinity-kappa-coric rational-function pseudo-monoids,
the source pi1-rational quotient and their labeled localizations. Those types
are not replaced here by arbitrary sets, a field group, or arbitrary functors.
This is one necessary endpoint of that input, NOT its completed formalization.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesCore
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualOriginalAllLogDiagramVerticesFields
open scoped TensorProduct
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)

/-- The ORIGINAL F-core, as its genuine affine root-stack coarse presentation. -/
def nativeCore : AffOrbicurve D.F := Genuine.realize D.E 1 ⊥ true

/-- The exact earlier core descent input: its base change IS the original core,
including every genuine root-stack stabilizer order. No comparison conclusion. -/
structure CoreDescent where
  core : AffOrbicurve (WholeField D)
  baseChange : D.F ⊗[WholeField D] core.A ≃ₐ[D.F] (nativeCore h27 D).A
  multiplicities : ∀ q : Ideal (nativeCore h27 D).A, q.IsMaximal →
    (nativeCore h27 D).mult q = core.mult
      (q.comap (baseChange.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom))

variable (S : CoreDescent h27 D)

/-- The actual descent map of coordinate rings; its constants square is built in. -/
def coordinate : S.core.A →ₐ[WholeField D] (nativeCore h27 D).A :=
  (S.baseChange.toAlgHom.restrictScalars (WholeField D)).comp Algebra.TensorProduct.includeRight

theorem coordinate_injective : Function.Injective (coordinate h27 D S) := by
  letI : Module.Free (WholeField D) S.core.A := Module.Free.of_divisionRing _ _
  letI : Module.Flat (WholeField D) S.core.A := Module.Flat.of_free
  exact S.baseChange.injective.comp (Algebra.TensorProduct.includeRight_injective
    (algebraMap (WholeField D) D.F).injective)

@[simp] theorem coordinate_constants (x : WholeField D) :
    coordinate h27 D S (algebraMap (WholeField D) S.core.A x) =
      algebraMap (WholeField D) (nativeCore h27 D).A x :=
  (coordinate h27 D S).commutes x

/-- Both fields are actual fields of rational functions of these coarse curves. -/
abbrev CoreFunctions := FractionRing S.core.A
abbrev NativeFunctions := FractionRing (nativeCore h27 D).A

/-- The induced function-field embedding is determined by the actual descent,
not chosen independently of the core or its constant-field embedding. -/
def functionFieldMap : CoreFunctions h27 D S →+* NativeFunctions h27 D :=
  IsFractionRing.lift (g := (algebraMap (nativeCore h27 D).A
    (NativeFunctions h27 D)).comp (coordinate h27 D S).toRingHom)
    ((IsFractionRing.injective (nativeCore h27 D).A (NativeFunctions h27 D)).comp
      (coordinate_injective h27 D S))

@[simp] theorem functionFieldMap_coordinates (x : S.core.A) :
    functionFieldMap h27 D S (algebraMap S.core.A (CoreFunctions h27 D S) x) =
      algebraMap (nativeCore h27 D).A (NativeFunctions h27 D) (coordinate h27 D S x) :=
  IsFractionRing.lift_algebraMap _ x

theorem functionFieldMap_injective : Function.Injective (functionFieldMap h27 D S) :=
  (functionFieldMap h27 D S).injective
end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesCore
