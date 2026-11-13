import FaltingsRRVerticalFixedHeadIncrement
import FaltingsRRActualHaarChiIsoTransport

/-! The native positive row is read on its exact
fixed arithmetic tensor carrier. This is one signed-factor head, not yet the
whole integer-power/associator recursion and not a canonical intersection
correction. No norm on a nonzero divisor is supplied. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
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
local macro "fixedHeadDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "fixedHeadDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPositiveHead.fixedHeadTopTransport_trans"
  err.flush : IO Unit)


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

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPositiveHead.fixedHeadDeterminantEquiv_trans"
  err.flush : IO Unit)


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

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPositiveHead.verticalFixedPositiveTensorComplexIso"
  err.flush : IO Unit)


/-- The fixed positive tensor unit map, literally the suffix of the native
unit map, with its original tensor pullback and original inverse evaluation. -/
def verticalFixedPositiveTensorComplexIso :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj (sheafTensor (Pₚ) N) ≅
      (Scheme.Modules.pullback (complexFibreι C σ)).obj N :=
  let c := commonFrames (Pₚ) N (hPₚ) hN
  originalTensorPullbackIso (complexFibreι C σ) c.U c.A c.B c.iSup_eq_top ≪≫
    sheafTensorIso ((fixedHeadFactors% actualRRVerticalPositiveComplexUnitIso)
      C hregular hdim p hp σ) (Iso.refl _) ≪≫ sheafTensorLeftUnitIso _

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPositiveHead.verticalNativeFixed_unit_factorization"
  err.flush : IO Unit)


private theorem verticalNativeFixed_unit_factorization :
    verticalNativePositiveComplexIso C hregular hdim p hp N hN σ =
      (Scheme.Modules.pullback (complexFibreι C σ)).mapIso
        (verticalNativeFixedPositiveTwistIso C hregular hdim p hp N hN) ≪≫
      verticalFixedPositiveTensorComplexIso C hregular hdim p hp N hN σ := rfl
end FixedTensor

section FixedTail
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "Prime" => (fixedHeadLines% actualRRPrime) C

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPositiveHead.(w"
  err.flush : IO Unit)

local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C w.embedding (complexLine C w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (d : ((fixedHeadLines% actualRRPrime) C) →₀ ℤ) (ps : List ((fixedHeadLines% actualRRPrime) C)) (p : ((fixedHeadLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "Tail" => (fixedHeadLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "hTail" => (fixedHeadLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps
local notation "Pₚ" => (fixedHeadLines% actualRRPrimePositive) C hregular hdim p
local notation "hPₚ" => (fixedHeadLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
local notation "Fixed" => sheafTensor (Pₚ) Tail
local notation "hFixed" => sheafTensor_locallyRankOne (Pₚ) Tail (hPₚ) hTail
local notation "v" => (fixedHeadLines% actualRRVerticalPlace) C p hp
local notation "hx" => (fixedHeadLines% actualRRVerticalPlace_image) C p hp
local notation "Native" => originalRegularModel_verticalPositiveTwist C hregular hdim p v hx Tail hTail
local notation "hNative" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim p v hx Tail hTail
local notation "J" => verticalNativeFixedPositiveTwistIso C hregular hdim p hp Tail hTail
local notation "η" w:arg => fixedHeadPacket% C hregular hdim hSmooth P A hConnected
  ν0 hν0Hom hν0Pos d ps w
local notation "νTail" => fun w : InfinitePlace K => Subtype.val (η w)

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPositiveHead.(w"
  err.flush : IO Unit)

local instance (w : InfinitePlace K) (q : ℕ) :
    FiniteDimensional ℂ (pointH C w.embedding (complexLine C w.embedding Native) q) :=
  complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Native)
    (pullback_locallyRankOne (complexFibreι C w.embedding) Native hNative) q

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPositiveHead.actualRRVerticalFixedPositiveHeadNorm"
  err.flush : IO Unit)


/-- No independently assigned upper norm: it is the literal fixed tensor unit
pullback of the already constructed same-word suffix norm. -/
def actualRRVerticalFixedPositiveHeadNorm (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding Fixed) → ℝ :=
  fun x => νTail w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
    (verticalFixedPositiveTensorComplexIso C hregular hdim p hp Tail hTail w.embedding) x)


end FixedTail
end ArithCoh.Faltings.RiemannRochConstruction
#eval IO.eprintln "FIXED POSITIVE CORE DECLARATIONS COMPLETE"

open Lean Elab Command
run_cmd do
  let names : List Lean.Name := [
    Lean.mkPrivateNameCore `FaltingsRRVerticalFixedPositiveHeadCore `ArithCoh.Faltings.RiemannRochConstruction.fixedHeadTopTransport_trans,
    ``ArithCoh.Faltings.RiemannRochConstruction.fixedHeadDeterminantEquiv_trans,
    ``ArithCoh.Faltings.RiemannRochConstruction.verticalFixedPositiveTensorComplexIso,
    Lean.mkPrivateNameCore `FaltingsRRVerticalFixedPositiveHeadCore `ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixed_unit_factorization,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalFixedPositiveHeadNorm]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
