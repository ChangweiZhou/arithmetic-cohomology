module

public import RequestProject.Archimedean.GagaSerreDualityBridge
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# GAGA H¹ is literally the dual of H⁰ under the two Serre pairings

This is map-level naturality, not merely an abstract dimension equality.
The source and target vector-space structures, both perfect pairings,
and the degree-zero comparison are independent and already specified.
Given compatibility of the *actual* degree-one comparison with
these pairings, that map must be the inverse-transpose of the degree-
zero map under Serre duality.

Nothing in this module constructs the missing perfect geometric
Serre pairings or their trace/cup-product naturality. No isometry,
norm comparison, integral Mumford class or Quillen torsion is claimed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

section PerfectPairings

variable {A0 B0 A1 B1 : Type*}
variable [AddCommGroup A0] [Module ℂ A0]
  [AddCommGroup B0] [Module ℂ B0]
  [AddCommGroup A1] [Module ℂ A1]
  [AddCommGroup B1] [Module ℂ B1]

/-- The genuine inverse-transpose construction. `f0.symm.dualMap`
is contravariant: it sends an algebraic H⁰ functional to the corresponding
analytic H⁰ functional, rather than reversing the desired direction. -/
noncomputable def serreDualTransfer
    (f0 : A0 ≃ₗ[ℂ] B0)
    (algSerre : A1 ≃ₗ[ℂ] Module.Dual ℂ A0)
    (anSerre : B1 ≃ₗ[ℂ] Module.Dual ℂ B0) : A1 ≃ₗ[ℂ] B1 :=
  (algSerre.trans f0.symm.dualMap).trans anSerre.symm

/-- An actual H¹ comparison commuting with both perfect Serre pairings
equals the *specific* inverse-transpose constructed above. This is
equality of linear maps, not existence of some abstract equivalence. -/
theorem serreDualTransfer_toLinearMap
    (f0 : A0 ≃ₗ[ℂ] B0) (f1 : A1 →ₗ[ℂ] B1)
    (algSerre : A1 ≃ₗ[ℂ] Module.Dual ℂ A0)
    (anSerre : B1 ≃ₗ[ℂ] Module.Dual ℂ B0)
    (hnatural : ∀ (x : A1) (a : A0),
      algSerre x a = anSerre (f1 x) (f0 a)) :
    (serreDualTransfer f0 algSerre anSerre).toLinearMap = f1 := by
  apply LinearMap.ext
  intro x
  apply anSerre.injective
  apply LinearMap.ext
  intro b
  change (anSerre (serreDualTransfer f0 algSerre anSerre x)) b =
    (anSerre (f1 x)) b
  rw [show serreDualTransfer f0 algSerre anSerre x =
    anSerre.symm (f0.symm.dualMap (algSerre x)) from rfl]
  rw [anSerre.apply_symm_apply]
  change algSerre x (f0.symm b) = (anSerre (f1 x)) b
  simpa using hnatural x (f0.symm b)

end PerfectPairings

section ActualGaga

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L Ldual : C.X.Modules)

local instance gagaSerreTransportPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The genuine degree-one evaluation/Ext-induced comparison equals
the inverse-transpose of the genuine H⁰ algebraic-to-holomorphic map
for `Ldual` under algebraic and analytic Serre duality.

The only input on H⁰ is the rank equality already isolated by GAGA's
degree-zero finite-rank criterion. There is NO separate H¹
surjectivity/injectivity or dimension equality hypothesis here. -/
theorem gagaH1_eq_serreDualTransfer
    (S : SerreGagaPairingData C σ hSmooth L Ldual)
    (hLdual : LocallyRankOne Ldual)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth Ldual)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth Ldual)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth Ldual)
    (hrank :
      Module.finrank ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤) =
      Module.finrank ℂ
        ((complexFibreHolomorphicLineAdditiveSheaf
          C σ hSmooth Ldual).H' 0 ⊤)) :
    (serreDualTransfer
        (gagaH0LinearEquivOfFinrank C σ hSmooth Ldual hLdual P A H hrank)
        S.algebraic S.analytic).toLinearMap =
      complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
        C σ L hSmooth 1 := by
  apply serreDualTransfer_toLinearMap
  intro x a
  have he :
      gagaH0LinearEquivOfFinrank C σ hSmooth Ldual
          hLdual P A H hrank a =
        complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
          C σ Ldual hSmooth 0 a := by
    simpa only [m5GagaComparisonMap] using
      gagaH0LinearEquivOfFinrank_apply C σ hSmooth Ldual
        hLdual P A H hrank a
  rw [he]
  exact S.naturality x a

end ActualGaga

end ArithCoh.Archimedean
