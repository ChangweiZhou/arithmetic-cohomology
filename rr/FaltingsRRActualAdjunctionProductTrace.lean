import FaltingsRROriginalUnitProductTrace
import FaltingsRROriginalQuotientH0StoredFunctionApplication01
import FaltingsRROriginalSupportH0SectionsApplyCheck

/-! SOURCE ONLY / UNCOMPILED. The FIRST original insertion product--trace
square. The support product, quotient arrow, connecting class and dual-kernel
comparison are all the existing original ones. Global-section linearity of
the SAME Ext connecting map is consumed from extConnR, not postulated and
not replaced by an independently normalized cone or cup product. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.SheafCoh ArithCoh.TwistGeneration ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct
local macro "productTraceSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)
local macro "productTraceSectionsSupport%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0StoredFunctionApplication01
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections_support_apply)
local macro "productTraceSupportApply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalSupportH0SectionsApplyCheck
    `ArithCoh.Faltings.RiemannRochConstruction.originalSupportH0Sections_apply)
local macro "productTraceGlobal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalUnitProductTrace
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "productTraceLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]

section LiteralSupport
variable (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Xσ" => complexFibre C₀ σ
local notation "jσ" => complexFibreι C₀ σ
local notation "iσ" => arithmeticComplexSupportInclusion C₀ σ E
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "SI" => arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "ψ" => RingHom.id Γ(Xσ, ⊤)
local notation "S0" => insertionSequence iσ (complexLine C₀ σ O)
local notation "S1" => insertionSequence iσ (complexLine C₀ σ SI)
local notation "RW" => HR φ (S1).X₃ 0
local notation "OH0" => HR φ (complexLine C₀ σ O) 0

/-- Restricting an original global class gives its actual support function.
Both canonical PB-unit maps in the prescribed support product are retained. -/
private theorem productTrace_supportScalar_q (b : OH0) :
    originalAdjunctionSupportScalarSection C E σ (PointPair.seqG φ S0 0 b) =
      (iσ).appTop (originalAdjunctionGlobalFunction C σ b) := by
  unfold originalAdjunctionSupportScalarSection
  rw [(productTraceSectionsSupport%), (productTraceSupportApply%)]
  change (pullbackUnitIso' iσ).hom.app ⊤
    (((Scheme.Modules.pullback iσ).map (pullbackUnitIso' jσ).hom).app ⊤
      (H0AddEquiv (modAb (S0).X₃) ⊤
        (H'map ((moduleSheafToAb Xσ).map (S0).g) 0 ⊤ b))) = _
  rw [H'map_apply, H0AddEquiv_comp_mk₀]
  change (pullbackUnitIso iσ).hom.app ⊤
    (((Scheme.Modules.pullback iσ).map (pullbackUnitIso' jσ).hom).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction iσ).unit.app
        (complexLine C₀ σ O)).app ⊤
          (H0AddEquiv (modAb (complexLine C₀ σ O)) ⊤ b))) = _
  simpa only [pullbackMap_unit_top, pullbackUnitIso_unit_top,
    originalAdjunctionGlobalFunction]

/-- The prescribed support product by q(b) is the action of the genuine
ambient global function on the ORIGINAL quotient H0. -/
private theorem productTrace_supportedProduct_q (r : RW) (b : OH0) :
    originalAdjunctionSupportedProduct C E σ r (PointPair.seqG φ S0 0 b) =
    H'map (baseAct ψ (S1).X₃ (originalAdjunctionGlobalFunction C σ b)) 0 ⊤ r := by
  apply ((productTraceSections%) C₀ σ E SI).injective
  change (productTraceSections%) C₀ σ E SI
      (((productTraceSections%) C₀ σ E SI).symm
        (originalAdjunctionSupportScalarSection C E σ (PointPair.seqG φ S0 0 b) •
          ((productTraceSections%) C₀ σ E SI r))) = _
  simp only [LinearEquiv.apply_symm_apply, productTrace_supportScalar_q,
    (productTraceSectionsSupport%), (productTraceSupportApply%), H'map_apply, H0AddEquiv_comp_mk₀, baseAct_app]
  change (iσ).appTop (originalAdjunctionGlobalFunction C σ b) •
      (H0AddEquiv (modAb (S1).X₃) ⊤ r) =
    (iσ).appTop (resO le_top (originalAdjunctionGlobalFunction C σ b)) •
      (H0AddEquiv (modAb (S1).X₃) ⊤ r)
  rw [resO_refl]

local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction iσ).unit.app
    (complexLine C₀ σ SI)) := closedImmersion_unit_epi iσ _
      (complexLine_locallyRankOne C₀ σ SI
        (arithmeticSerreTarget_locallyRankOne C _ E.cartier))
local notation "hs1" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction iσ).unit.app (complexLine C₀ σ SI))

/-- The already proved Γ(Xσ,top)-linearity of this very same mapped Ext
class gives the connecting square. Only the linear structure changes, not
its underlying map or its extension class. -/
private theorem productTrace_delta_globalAction (s : Γ(Xσ, ⊤)) (r : RW) :
    PointPair.seqδ φ S1 hs1 (H'map (baseAct ψ (S1).X₃ s) 0 ⊤ r) =
      H'map (baseAct ψ (S1).X₁ s) 1 ⊤ (PointPair.seqδ φ S1 hs1 r) := by
  exact (extConnR ((hs1).map_of_exact (moduleSheafToAb Xσ))
    (baseAction ψ (S1).X₁) (baseAction ψ (S1).X₂) (baseAction ψ (S1).X₃)
    (module_baseAct_naturality ψ (S1).f) (module_baseAct_naturality ψ (S1).g) 0 ⊤).map_smul s r
end LiteralSupport

section OriginalHorizontalReceiver
variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
  (p : (productTraceLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (productTraceLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "iσ" => arithmeticComplexSupportInclusion C₀ w.embedding E
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "SI" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "SO" => arithmeticSerreTarget C O hO
local notation "φ" => baseHom (complexFibreMap C₀ w.embedding)
local notation "ψ" => RingHom.id Γ(Xσ, ⊤)
local notation "S0" => insertionSequence iσ (complexLine C₀ w.embedding O)
local notation "S1" => insertionSequence iσ (complexLine C₀ w.embedding SI)
local notation "s1" => originalAdjunctionDualPointKernel1 C hregular hdim w p hp
local notation "PB0" => originalAdjunctionPointPairB0 C hregular hdim w p hp
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction iσ).unit.app
    (complexLine C₀ w.embedding SI)) := closedImmersion_unit_epi iσ _
      (complexLine_locallyRankOne C₀ w.embedding SI
        (arithmeticSerreTarget_locallyRankOne C _ (E).cartier))
local notation "hs1" => kernelSequence_shortExact
  ((Scheme.Modules.pullbackPushforwardAdjunction iσ).unit.app
    (complexLine C₀ w.embedding SI))

/-- The ORIGINAL dual-kernel equivalence commutes with every actual global
function because both its factors are induced by original module maps. -/
private theorem productTrace_dualKernel_globalAction (s : Γ(Xσ, ⊤))
    (z : HR φ (complexLine C₀ w.embedding SO) 1) :
    s1 (H'map (baseAct ψ (complexLine C₀ w.embedding SO) s) 1 ⊤ z) =
      H'map (baseAct ψ (S1).X₁ s) 1 ⊤ (s1 z) := by
  exact ((cohomologyLinearMap ψ
      (arithmeticOriginalKernelSheafMap C₀ w.embedding E SI) 1).comp
    (cohomologyLinearMap ψ
      ((PB).mapIso (originalAdjunctionDualKernelIso C E hO)).hom 1)).map_smul s z

private theorem productTrace_dualKernel_symm_globalAction
    (b : HR φ (complexLine C₀ w.embedding O) 0) (z : HR φ (S1).X₁ 1) :
    (s1).symm (H'map (baseAct ψ (S1).X₁
      (originalAdjunctionGlobalFunction C w.embedding b)) 1 ⊤ z) =
    originalAdjunctionGlobalFunctionH1 C w.embedding b ((s1).symm z) := by
  rw [(productTraceGlobal% unitProductH1_asAct)]
  apply (s1).injective
  rw [LinearEquiv.apply_symm_apply, productTrace_dualKernel_globalAction,
    LinearEquiv.apply_symm_apply]

/-- FIRST literal boundary product--trace square. This is the exact receiver
for the q-arrow in the fixed original adjunction diagram, with no supplied
commutation, scalar, trace or pairing premise. -/
theorem originalAdjunctionProductTrace_q
    (r : HR φ (S1).X₃ 0) (b : HR φ (complexLine C₀ w.embedding O) 0) :
    PB0 (PointPair.seqδ φ S1 hs1
      (originalAdjunctionSupportedProduct C E w.embedding r (PointPair.seqG φ S0 0 b)))
        (originalAdjunctionPointUnitH0 C w.embedding) =
    PB0 (PointPair.seqδ φ S1 hs1 r) b := by
  rw [productTrace_supportedProduct_q, productTrace_delta_globalAction]
  change originalPointSerrePairing0 C O hO w.embedding
      ((s1).symm (H'map (baseAct ψ (S1).X₁
        (originalAdjunctionGlobalFunction C w.embedding b)) 1 ⊤
          (PointPair.seqδ φ S1 hs1 r))) (originalAdjunctionPointUnitH0 C w.embedding) =
    originalPointSerrePairing0 C O hO w.embedding ((s1).symm (PointPair.seqδ φ S1 hs1 r)) b
  rw [productTrace_dualKernel_symm_globalAction]
  exact originalPointUnitSerreTrace_globalFunction C w.embedding b
    ((s1).symm (PointPair.seqδ φ S1 hs1 r))
end OriginalHorizontalReceiver
end ArithCoh.Faltings.RiemannRochConstruction
