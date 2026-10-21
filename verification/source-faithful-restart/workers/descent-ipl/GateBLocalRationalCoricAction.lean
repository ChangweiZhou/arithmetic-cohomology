import GateBLocalCoricPreservation
import LocalSourceAssemblyOriginalFunctionAction

/-! Full ORIGINAL rational Galois action on the independent local coric root
pseudo-monoid. It is intentionally before ordinary inertia quotients: arbitrary
coric radicals are not declared unramified on the original core. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
universe u
namespace Iut.SourceFaithful.GateBLocalRationalCoricAction
open Iut.Anabelian NumberField Polynomial
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers ActualOriginalAllLogDiagramVerticesCoric
open ActualOriginalAllLogDiagramVerticesKappa LocalSourceAssemblyOriginalFunctionClosure
open LocalSourceAssemblyOriginalFunctionAction GateBCompletedCoreNormalization
open GateBLocalCoricPredicate GateBLocalCoricPreservation
variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (c : CoarseCoordinate h27 D S)
  (w : FinitePlace (WholeField D))
include h27
local notation "Kw" => Iut.localCompletion (D.V.sectFin w)
local notation "Ω" => FunctionClosure h27 D w

abbrev NativeRationalGalois := Genuine.Gal (localCurve h27 D w).E
abbrev LocalCoricRoots := {x : Ω // LocalInfinityCoric h27 D S c w x}

private theorem chart_variable_value :
    completedCoreValue h27 D S w ((chart h27 D S c w).symm Polynomial.X) =
      sourceFunctionValue h27 D S w
        (algebraMap S.core.A (CoreFunctions h27 D S) (c.symm Polynomial.X)) := by
  let f := algebraMap S.core.A (CoreFunctions h27 D S) (c.symm Polynomial.X)
  have hr : rationalCoordinate h27 D S c f =
      algebraMap (Polynomial (WholeField D)) (RatFunc (WholeField D)) Polynomial.X := by
    change IsFractionRing.algEquivOfAlgEquiv c
      (algebraMap S.core.A (CoreFunctions h27 D S) (c.symm Polynomial.X)) = _
    rw [IsFractionRing.algEquivOfAlgEquiv_algebraMap, c.apply_symm_apply]
  have hv := rationalValue_global h27 D S c w f
  rw [hr, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, Polynomial.map_X,
    Polynomial.map_one] at hv
  simpa only [rationalValue, map_one, div_one] using hv

include c in
/-- The FULL native rational group fixes the actual completed core field,
not merely global coefficient polynomials. -/
theorem completedCoreValue_fixed (σ : NativeRationalGalois h27 D w) (a : LocalSourceAssemblyCoricLocalization.LocalCoreRing D w) :
    σ (completedCoreValue h27 D S w a) = completedCoreValue h27 D S w a := by
  let φ := (completedCoreValue h27 D S w).comp (chart h27 D S c w).symm.toAlgHom
  let τ : Ω ≃ₐ[Kw] Ω := σ.restrictScalars Kw
  have hx : τ (φ Polynomial.X) = φ Polynomial.X := by
    change σ (completedCoreValue h27 D S w ((chart h27 D S c w).symm Polynomial.X)) =
      completedCoreValue h27 D S w ((chart h27 D S c w).symm Polynomial.X)
    rw [chart_variable_value]
    exact sourceFunctionValue_fixed_all h27 D S w σ _
  have he : τ.toAlgHom.comp φ = φ := by
    ext
    exact hx
  have h := congrArg (fun f : Polynomial Kw →ₐ[Kw] Ω => f (chart h27 D S c w a)) he
  simpa only [φ, τ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply,
    AlgEquiv.restrictScalars_apply] using h

private theorem localKappa_fixed (σ : NativeRationalGalois h27 D w)
    {f : Ω} (hf : LocalKappaCoric h27 D S c w f) : σ f = f := by
  obtain ⟨N,Q,_,_,_,he,_⟩ := hf
  rw [he]
  simp only [rationalValue, map_div₀, completedCoreValue_fixed h27 D S c w σ]

theorem localInfinity_galois (σ : NativeRationalGalois h27 D w)
    {x : Ω} (hx : LocalInfinityCoric h27 D S c w x) :
    LocalInfinityCoric h27 D S c w (σ x) := by
  obtain ⟨n,hn,f,hf,he⟩ := hx
  refine ⟨n,hn,f,hf,?_⟩
  rw [← map_pow, he]
  exact localKappa_fixed h27 D S c w σ hf

/-- Actual local root action, retaining all local coefficients and all roots. -/
def localCoricAction : NativeRationalGalois h27 D w →*
    Equiv.Perm (LocalCoricRoots h27 D S c w) where
  toFun σ :=
    { toFun x := ⟨σ x.val,localInfinity_galois h27 D S c w σ x.property⟩
      invFun x := ⟨σ⁻¹ x.val,localInfinity_galois h27 D S c w σ⁻¹ x.property⟩
      left_inv x := Subtype.ext (σ.symm_apply_apply x.val)
      right_inv x := Subtype.ext (σ.apply_symm_apply x.val) }
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

/-- Every original coric root uses the SAME closure map into the local predicate. -/
def coricLocalization : CoricRoots h27 D S c → LocalCoricRoots h27 D S c w := fun x =>
  ⟨sourceClosureValue h27 D S w x.val, infinityCoric_localization h27 D S c w x.property⟩

theorem coricLocalization_injective : Function.Injective (coricLocalization h27 D S c w) := by
  intro x y h
  apply Subtype.ext
  exact (sourceClosureValue h27 D S w).injective (congrArg Subtype.val h)

/-- Source partial multiplication is preserved, with no closure of all pairs. -/
theorem coricLocalization_product {x y z : CoricRoots h27 D S c}
    (h : coricProduct h27 D S c x y z) :
    localCoricProduct h27 D S c w (coricLocalization h27 D S c w x)
      (coricLocalization h27 D S c w y) (coricLocalization h27 D S c w z) := by
  change sourceClosureValue h27 D S w x.val * sourceClosureValue h27 D S w y.val = _
  rw [← map_mul, h]
  rfl

end Iut.SourceFaithful.GateBLocalRationalCoricAction
#print axioms Iut.SourceFaithful.GateBLocalRationalCoricAction.completedCoreValue_fixed
#print axioms Iut.SourceFaithful.GateBLocalRationalCoricAction.localInfinity_galois
#print axioms Iut.SourceFaithful.GateBLocalRationalCoricAction.coricLocalization_injective
#print axioms Iut.SourceFaithful.GateBLocalRationalCoricAction.coricLocalization_product
