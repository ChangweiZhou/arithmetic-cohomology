import FaltingsRRVerticalFixedHeadIncrement
import FaltingsRRActualHaarChiIsoTransport

/-! SOURCE ONLY / UNCOMPILED. The native positive row is read on its exact
fixed arithmetic tensor carrier. This is one signed-factor head, not yet the
whole integer-power/associator recursion and not a canonical intersection
correction. No norm on a nonzero divisor is supplied. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.FiniteHermitian
open scoped TensorProduct Classical
local macro "fixedHeadLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "fixedHeadFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "fixedHeadPacket%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFixedHeadIncrement
    `ArithCoh.Faltings.RiemannRochConstruction.verticalHeadTailPacket)
local macro "fixedHeadTailNorm%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFixedHeadIncrement
    `ArithCoh.Faltings.RiemannRochConstruction.verticalHeadTailNorm)
local macro "fixedHeadDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "fixedHeadDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Only functoriality of the already existing top-exterior map. -/
private theorem fixedHeadTopTransport_trans
    {V W U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (e : V ≃ₗ[ℂ] W) (f : W ≃ₗ[ℂ] U) :
    topExteriorTransport (e.trans f) =
      (topExteriorTransport e).trans (topExteriorTransport f) := by
  apply LinearEquiv.toLinearMap_injective
  apply detExterior_linearMap_ext (Module.finBasis ℂ V)
  change topExteriorTransport (e.trans f) (topDetVector (Module.finBasis ℂ V)) =
    topExteriorTransport f (topExteriorTransport e (topDetVector (Module.finBasis ℂ V)))
  rw [topExteriorTransport_topDetVector, topExteriorTransport_topDetVector,
    topExteriorTransport_topDetVector]
  congr 1

/-- Composition for the actual determinantEquiv, with both cohomology degrees
and the original inverse-dual convention retained. -/
theorem fixedHeadDeterminantEquiv_trans
    {X : Scheme.{0}}
    [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
    (φ : ℂ →+* Γ(X, ⊤)) {L M N : X.Modules} (e : L ≅ M) (f : M ≅ N)
    [FiniteDimensional ℂ (HR φ L 0)] [FiniteDimensional ℂ (HR φ L 1)] :
    determinantEquiv φ (e ≪≫ f) =
      (determinantEquiv φ e).trans (determinantEquiv φ f) := by
  have hc (q : ℕ) : cohomologyEquiv φ (e ≪≫ f) q =
      (cohomologyEquiv φ e q).trans (cohomologyEquiv φ f q) := by
    apply LinearEquiv.toLinearMap_injective
    exact ActualSwapCohomology.map_comp φ e.hom f.hom q
  rw [← cohomologyExteriorTransport_eq_determinantEquiv,
    ← cohomologyExteriorTransport_eq_determinantEquiv,
    ← cohomologyExteriorTransport_eq_determinantEquiv, hc 0, hc 1]
  simp only [cohomologyExteriorTransport, fixedHeadTopTransport_trans,
    LinearEquiv.trans_symm, ← LinearEquiv.dualMap_trans, TensorProduct.congr_trans]

section FixedTensor
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (fixedHeadLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local notation "Pₚ" => (fixedHeadLines% actualRRPrimePositive) C hregular hdim p
local notation "hPₚ" => (fixedHeadLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p

/-- The fixed positive tensor unit map, literally the suffix of the native
unit map, with its original tensor pullback and original inverse evaluation. -/
def verticalFixedPositiveTensorComplexIso :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj (sheafTensor (Pₚ) N) ≅
      (Scheme.Modules.pullback (complexFibreι C σ)).obj N :=
  let c := commonFrames (Pₚ) N (hPₚ) hN
  originalTensorPullbackIso (complexFibreι C σ) c.U c.A c.B c.iSup_eq_top ≪≫
    sheafTensorIso ((fixedHeadFactors% actualRRVerticalPositiveComplexUnitIso)
      C hregular hdim p hp σ) (Iso.refl _) ≪≫ sheafTensorLeftUnitIso _

theorem verticalNativeFixed_unit_factorization :
    verticalNativePositiveComplexIso C hregular hdim p hp N hN σ =
      (Scheme.Modules.pullback (complexFibreι C σ)).mapIso
        (verticalNativeFixedPositiveTwistIso C hregular hdim p hp N hN) ≪≫
      verticalFixedPositiveTensorComplexIso C hregular hdim p hp N hN σ := rfl
end FixedTensor

end ArithCoh.Faltings.RiemannRochConstruction
