import FaltingsRRVerticalNativeGeneratorPairing
import FaltingsRRVerticalNativeOriginalRowFrame
import FaltingsRRVerticalNativePositiveTwistGenerator
import FaltingsRRVerticalFixedPositiveUnitPairing
import RequestProject.Archimedean.OriginalTensorPullbackNormalization
import RequestProject.Archimedean.RankOneTildeTensorNormalization
import Lean.Util.CollectAxioms

/-! The actual native vertical insertion, followed by the existing fixed
positive tensor/unit comparison on the complex fibre. This is only the
original sheaf-arrow application, not a norm or full RR increment claim. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "nativePairing%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeInversePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "verticalFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "verticalUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "BEGIN unitArrow_cancel"

/-- Opaque application of an existing isomorphism law before substituting
actual frame objects. No new cancellation premise is introduced. -/
private theorem unitArrow_cancel {X : Scheme} (M N : X.Modules)
    (e : M ≅ N) (W : X.Opens) (s : Γ(M, W)) :
    e.inv.app W (e.hom.app W s) = s :=
  congrArg (fun t => t.app W s) e.hom_inv_id

#eval IO.eprintln "BEGIN unitArrow_mate_section"

/-- Evaluate the existing adjunction mate before substituting actual objects. -/
private theorem unitArrow_mate_section {X Y : Scheme} (f : Y ⟶ X)
    (M : X.Modules) (u : (Scheme.Modules.pullback f).obj M ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (i : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (h : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M
      (SheafOfModules.unit Y.ringCatSheaf) u = i ≫ structureSheafMap f)
    (W : X.Opens) (a : Γ(M, W)) :
    u.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W a) =
      f.app W (i.app W a) := by
  have hw := congrArg (fun t : M ⟶ (Scheme.Modules.pushforward f).obj
    (SheafOfModules.unit Y.ringCatSheaf) => t.app W a) h
  rw [Adjunction.homEquiv_unit] at hw
  exact hw

#eval IO.eprintln "BEGIN unitArrow_section_comp"

/-- Evaluate an existing composition equality before substituting actual objects. -/
private theorem unitArrow_section_comp {X : Scheme} (A B D : X.Modules)
    (j : A ⟶ B) (i : B ⟶ D) (k : A ⟶ D) (h : j ≫ i = k)
    (W : X.Opens) (a : Γ(A, W)) : i.app W (j.app W a) = k.app W a :=
  congrArg (fun t => t.app W a) h

/-- Paste an already-proved section equality through an already-existing
function without re-elaborating the concrete dependent composition. -/
private theorem unitArrow_apply_trans {A B : Sort*} {f : A → B}
    {s t : A} {u : B} (hu : u = f s) (hst : s = t) : u = f t :=
  hu.trans (congrArg f hst)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private abbrev vNative := (nativePairing% cNative) C hregular hdim p hp N hN
private abbrev vFixed := (nativePairing% cFixed) C hregular hdim p
private abbrev vNegative := (actualLines% actualRRPrimeNegative) C p
private abbrev vPositive := (actualLines% actualRRPrimePositive) C hregular hdim p
private abbrev vImmersion := originalVerticalComponentImmersion C p
  ((actualLines% actualRRVerticalPlace) C p hp)
  ((actualLines% actualRRVerticalPlace_image) C p hp)
private abbrev vRow := directVerticalOriginalRow C hregular hdim p
  ((actualLines% actualRRVerticalPlace) C p hp)
  ((actualLines% actualRRVerticalPlace_image) C p hp) N hN
private abbrev vTensorFrames := commonFrames (vPositive C hregular hdim p) N
  ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hN
private abbrev vEvaluationFrames := commonFrames (vNegative C p) (vPositive C hregular hdim p)
  ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
  ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
private abbrev vNegativeUnit (σ : K →+* ℂ) :=
  (verticalUnit% actualRRVerticalComplexUnitIso) C p hp σ
private abbrev vPositiveUnit (σ : K →+* ℂ) :=
  (verticalFactors% actualRRVerticalPositiveComplexUnitIso) C hregular hdim p hp σ

#eval IO.eprintln "BEGIN verticalNativeNegativeUnit_hom"

/-- The original fixed negative unit is literally the `asIso` of its
already-constructed map. Only its hom projection is read back here. -/
private theorem verticalNativeNegativeUnit_hom (σ : K →+* ℂ) :
    (vNegativeUnit C p hp σ).hom =
      (verticalUnit% actualRRVerticalComplexUnitMap) C p σ := rfl

#eval IO.eprintln "BODY COMPLETE verticalNativeNegativeUnit_hom"

#eval IO.eprintln "BEGIN verticalNativePositiveComplexIso"

/-- Exactly the native-to-fixed, tensor-pullback, positive-unit, left-unit
composition specified by the fixed signed-line construction. -/
def verticalNativePositiveComplexIso (σ : K →+* ℂ) :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj
      (originalRegularModel_verticalPositiveTwist C hregular hdim p
        ((actualLines% actualRRVerticalPlace) C p hp)
        ((actualLines% actualRRVerticalPlace_image) C p hp) N hN) ≅
      (Scheme.Modules.pullback (complexFibreι C σ)).obj N :=
  let c := vTensorFrames C hregular hdim p N hN
  (Scheme.Modules.pullback (complexFibreι C σ)).mapIso
      (verticalNativeFixedPositiveTwistIso C hregular hdim p hp N hN) ≪≫
    originalTensorPullbackIso (complexFibreι C σ) c.U c.A c.B c.iSup_eq_top ≪≫
    sheafTensorIso (vPositiveUnit C hregular hdim p hp σ) (Iso.refl _) ≪≫
    sheafTensorLeftUnitIso _


end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalNativePositiveComplexIso

open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.unitArrow_cancel,
      ``ArithCoh.Faltings.RiemannRochConstruction.unitArrow_mate_section,
      ``ArithCoh.Faltings.RiemannRochConstruction.unitArrow_section_comp,
      ``ArithCoh.Faltings.RiemannRochConstruction.unitArrow_apply_trans,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeNegativeUnit_hom,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativePositiveComplexIso] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"

#eval IO.eprintln "CORE COMPLETE FaltingsRRVerticalNativeUnitArrowCore"
