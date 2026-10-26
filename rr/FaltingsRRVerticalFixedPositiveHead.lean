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
  ext i
  rfl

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
  (d : Prime →₀ ℤ) (ps : List Prime) (p : Prime) (hp : (C.f p.1).asIdeal ≠ ⊥)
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
local notation "νTail" => fun w : InfinitePlace K => (η w).val
local instance (w : InfinitePlace K) (q : ℕ) :
    FiniteDimensional ℂ (pointH C w.embedding (complexLine C w.embedding Native) q) :=
  complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Native)
    (pullback_locallyRankOne (complexFibreι C w.embedding) Native hNative) q

/-- No independently assigned upper norm: it is the literal fixed tensor unit
pullback of the already constructed same-word suffix norm. -/
def actualRRVerticalFixedPositiveHeadNorm (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding Fixed) → ℝ :=
  fun x => νTail w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
    (verticalFixedPositiveTensorComplexIso C hregular hdim p hp Tail hTail w.embedding) x)

private theorem actualRRVerticalFixedPositiveHeadNorm_native :
    (fun (w : InfinitePlace K) x =>
      actualRRVerticalFixedPositiveHeadNorm C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos d ps p hp w
        (determinantEquiv (baseHom (complexFibreMap C w.embedding))
          ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso J) x)) =
      actualRRVerticalNativeHeadNorm C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos d ps p hp := by
  funext w x
  unfold actualRRVerticalFixedPositiveHeadNorm actualRRVerticalNativeHeadNorm
  rw [verticalNativeFixed_unit_factorization, fixedHeadDeterminantEquiv_trans]
  rfl

/-- The accepted native χ increment now on the specific fixed positive
arithmetic tensor carrier. Its restriction degree remains the independently
constructed native degree of that same upper line. -/
theorem actualRRVerticalFixedPositiveHeadHaarChi_increment :
    (fixedHeadDensity% originalPointNormHaarChi) C Fixed hFixed
        (actualRRVerticalFixedPositiveHeadNorm C hregular hdim hSmooth P A hConnected
          ν0 hν0Hom hν0Pos d ps p hp) -
      (fixedHeadDensity% originalPointNormHaarChi) C Tail hTail νTail =
      (((fixedHeadDegree% actualRRNativeLineDegree) C p hp
          ((Scheme.Modules.pullback (originalVerticalComponentImmersion C p v hx)).obj Native)
          (pullback_locallyRankOne (originalVerticalComponentImmersion C p v hx)
            Native hNative) : ℝ) +
        (originalVerticalComponent_anyLine_eulerDimension C p v hx
          (SheafOfModules.unit (originalVerticalComponentScheme C p v hx).ringCatSheaf)
          (originalUnit_locallyRankOne _) : ℝ)) *
        Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  let ν := actualRRVerticalFixedPositiveHeadNorm C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos d ps p hp
  have hν : ∀ w (c : ℂ) x, ν w (c • x) = ‖c‖ * ν w x := by
    intro w c x
    change (η w).val (_ (c • x)) = _
    rw [map_smul]
    exact (η w).property.1 c _
  have hνpos : ∀ w x, x ≠ 0 → 0 < ν w x := by
    intro w x hx
    exact (η w).property.2 _ ((LinearEquiv.map_ne_zero_iff _).mpr hx)
  have h := originalPointNormHaarChi_arithmeticIso C Native Fixed hNative hFixed J ν hν hνpos
  rw [actualRRVerticalFixedPositiveHeadNorm_native] at h
  rw [← h]
  exact actualRRVerticalNativeHeadHaarChi_increment C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos d ps p hp

end FixedTail
end ArithCoh.Faltings.RiemannRochConstruction
