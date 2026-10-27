import FaltingsRRActualFrozenSerreTensorTransport
import RequestProject.SerreLambda.LineInverseEvaluationNaturality
import RequestProject.RelativeCanonical.LocalFramePullbackSection
import RequestProject.RelativeCanonical.GeometricComplexPointSectionCoordinates

/-! SOURCE ONLY / UNCOMPILED. The inverse factor is normalized by the
ORIGINAL lineInverseEvaluation. The ideal vector is the genuine point
pullback of the SAME frozen Cartier frame on Spec of the curve stalk.
No residue, trace, metric, or source-frame scalar is assumed. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct
local macro "greenResidueLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueSelected%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedSupportCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResiduePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalLocalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)
local macro "frozenConeData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "rowCoordinateCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (greenResidueLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (greenResidueLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (greenResidueLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "I" => (greenResidueLines% actualRRPrimeNegative) C₀ p
local notation "Pp" => (greenResidueLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (greenResidueLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "dI[" q "]" => (greenResidueDatum% actualRRPrimeNegativePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "dP[" q "]" => (greenResidueDatum% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "q[" j "]" => (greenResidueOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j


variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((greenResidueLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "dG" => (greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
  (hConnected := hConnected)
local notation "UG" => (complexFibre C₀ w.embedding).basicOpen (dG).1
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local instance frozenGreenEmbeddingClosed : IsClosedImmersion iσ :=
  complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding
local notation "xj" => (q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
variable (k : C.regularImmersion.ι)
  (hk : complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) ((q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
variable (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hWG : W ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected))).1))
  (hqW : Set.range (q[j]).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))


local notation "B" => (Pσ).presheaf.stalk (iσ xj)
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "t" => actualRRFrozenGreenAmbientStalkLift
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW
local notation "tG" => actualRRFrozenGreenEquationGerm
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW


local notation "F" => actualRRFrozenAppendedStalkEquationsAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW
local notation "l" => actualRRFrozenPointLinearFamily C hregular hdim w p hp j


open CategoryTheory.Abelian ArithCoh.Faltings.RRExtraEquation
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "m" => IsLocalRing.maximalIdeal B
local notation "hl" => actualRRFrozenPointLinearFamily_regular C hregular hdim w p hp j
local notation "hlI" => actualRRFrozenPointLinearFamily_ideal C hregular hdim w p hp j
local notation "hF[" hW "]" => actualRRFrozenAppendedStalkEquationsAt_regular
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "hFI[" hW "]" => actualRRFrozenAppendedStalkEquationsAt_ideal
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "A[" hW "]" => actualRRFrozenPointEquationMatrixAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW


open CategoryTheory.Limits
local notation "R" => (Xσ).presheaf.stalk xj
local notation "ρ" => ((iσ).stalkMap xj).hom
local instance : Algebra B R := (ρ).toAlgebra
local notation "Res" => ModuleCat.restrictScalars ρ
local notation "J" => RingHom.ker ρ
local notation "hf" => actualRRFrozenOriginalStalkEquationsAt_regular
  C hregular hdim w p hp j k hk
local notation "hfJ" => actualRRFrozenOriginalStalkEquationsAt_ideal
  C hregular hdim w p hp j k hk
local notation "S" => actualRRFrozenCorrectionCartierRow C hregular hdim w p hp j
local notation "hS" => actualRRFrozenCorrectionCartierRow_shortExact C hregular hdim w p hp j
variable (hW : IsAffineOpen W)
local notation "T" => cartierRow F
local notation "hT" => cartierRow_shortExact F hF[hW]


open ArithCoh.Geom ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.OriginalAdjunctionTensorCover
local notation "i₀" => (frozenConeData% originalPointChart) C E w.embedding j₀
local notation "V" => originalTensorCover C (k,i₀)
local notation "qπ" => (q[j]).val ≫ complexFibreι C₀ w.embedding
local notation "N" => arithmeticNormalDeterminant C
local notation "O" => arithmeticAmbientCanonical C
local notation "ω" => omegaAdj C
local notation "Iinv" => lineInverse (immersionIdealSheaf (E).ι) (E).cartier
local notation "SI" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "Fibre[" M "]" => GeometricComplexPointFibre (complexLine C₀ w.embedding M) (q[j]).val


open Opposite TopologicalSpace
local macro "inverseTransport%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenSerreTensorTransport
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "inversePointFrame%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenSerrePointFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/-- The already evaluation-normalized inverse isomorphism preserves the
literal original sheaf evaluation, not merely coordinates on one frame. -/
theorem actualRRFrozenSerreInverse_evaluation_square :
    sheafTensorMap (𝟙 I) (actualRRHorizontalInverseFixedPositiveIso
      C hregular hdim p hp).hom ≫
        ((greenResidueLines% actualRRPrimeNegativePositiveIso) C₀ hregular hdim p).hom =
      (lineInverseEvaluation I (E).cartier).hom := by
  apply sheafTensorSection_hom_ext
  intro U x y
  let c := commonFrames I I (E).cartier (E).cartier
  let H := SheafOfModules.unit C.X.ringCatSheaf
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨H.presheaf,H.isSheaf⟩
    (fun a => U ⊓ c.U a) U (fun _ => homOfLE inf_le_left) ?_ _ _ (fun a => ?_)
  · intro z hz
    obtain ⟨a,ha⟩ := Opens.mem_iSup.mp
      (show z ∈ ⨆ a,c.U a by rw [c.iSup_eq_top]; trivial)
    exact Opens.mem_iSup.mpr ⟨a,hz,ha⟩
  · have he := actualRRHorizontalInverseFixedPositiveIso_original_evaluation
      C hregular hdim p hp a (U ⊓ c.U a) inf_le_right
      (moduleRes I inf_le_left x) (moduleRes Iinv inf_le_left y)
    rw [← lineInverseEvaluation_section] at he
    simpa only [Scheme.Modules.Hom.comp_app, ModuleCat.comp_apply,
      ← app_moduleRes, inverseTransport% frozenTensorSection_restrict,
      sheafTensorSection_map, Scheme.Modules.Hom.id_app,
      ModuleCat.id_apply] using he

local notation "Γp" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)
local notation "Q" => Scheme.Modules.pullback (q[j]).val
local notation "eInv" => actualRRHorizontalInverseFixedPositiveIso C hregular hdim p hp
local notation "eI" => (dI[q[j]]).coordinate
local notation "eJ" => (inversePointFrame% frozenSerreInverseAuxiliaryCoordinate)
  C hregular hdim w p hp j
local notation "eP" => Classical.choice (geometricFibre_nonempty_linearEquiv ((PB).obj Pp)
  (pullback_locallyRankOne (complexFibreι C₀ w.embedding) Pp hPp) (q[j]).val)

/-- Evaluation of the genuine arithmetic ideal and its S6 inverse at the
original point, through the original two pullbacks and canonical Gamma unit. -/
def actualRRFrozenSerreInversePointEvaluation :
    (Fibre[I] ⊗[ℂ] Fibre[Iinv]) ≃ₗ[ℂ] ℂ :=
  ((greenResidueTensor% actualRRArithmeticTensorFibreEquiv)
    C₀ w.embedding (q[j]) I Iinv (E).cartier
    (lineInverse_locallyRankOne I (E).cartier) eI eJ).symm.trans
      (((Γp).mapIso ((Q).mapIso
        ((PB).mapIso (lineInverseEvaluation I (E).cartier) ≪≫
          pullbackUnitIso (complexFibreι C₀ w.embedding)) ≪≫
        pullbackUnitIso (q[j]).val) ≪≫ geometricComplexUnitFibreIso).toLinearEquiv)

/-- The genuine inverse evaluation is the fixed-prime evaluation after its
actual inverse isomorphism. The same tensor pullback maps occur on both sides. -/
theorem actualRRFrozenSerreInversePointEvaluation_fixed
    (x : Fibre[I]) (y : Fibre[Iinv]) :
    actualRRFrozenSerreInversePointEvaluation
      C hregular hdim hSmooth w P A hConnected p hp j (x ⊗ₜ[ℂ] y) =
    (greenResidueTensor% actualRRPrimePointEvaluation)
      C₀ w.embedding (q[j]) hregular hdim p eI eP
      (x ⊗ₜ[ℂ] ((Γp).map ((Q).map ((PB).map (eInv).hom))) y) := by
  let eT := (greenResidueTensor% actualRRArithmeticTensorFibreEquiv)
    C₀ w.embedding (q[j]) I Iinv (E).cartier
      (lineInverse_locallyRankOne I (E).cartier) eI eJ
  let eT' := (greenResidueTensor% actualRRArithmeticTensorFibreEquiv)
    C₀ w.embedding (q[j]) I Pp (E).cartier hPp eI eP
  have ht := inverseTransport% frozenArithmeticTensor_natural
    C₀ w.embedding (q[j]) I Iinv I Pp (E).cartier
      (lineInverse_locallyRankOne I (E).cartier) (E).cartier hPp
      eI eJ eI eP (𝟙 I) (eInv).hom (eT.symm (x ⊗ₜ[ℂ] y))
  have ht' : eT'.symm (x ⊗ₜ[ℂ] ((Γp).map ((Q).map ((PB).map (eInv).hom))) y) =
      ((Γp).map ((Q).map ((PB).map (sheafTensorMap (𝟙 I) (eInv).hom))))
        (eT.symm (x ⊗ₜ[ℂ] y)) := by
    apply eT'.injective
    simpa only [LinearEquiv.apply_symm_apply, Functor.map_id,
      ModuleCat.hom_id, TensorProduct.map_tmul, LinearMap.id_apply] using ht.symm
  have hs := congrArg (fun f => (Γp).map ((Q).map ((PB).map f)))
    (actualRRFrozenSerreInverse_evaluation_square C hregular hdim p hp)
  simp only [Functor.map_comp] at hs
  change _ = _ (eT'.symm (x ⊗ₜ[ℂ] ((Γp).map ((Q).map ((PB).map (eInv).hom))) y))
  rw [ht']
  simpa only [actualRRFrozenSerreInversePointEvaluation,
    greenResidueTensor% actualRRPrimePointEvaluation, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply, Iso.trans_hom, Functor.mapIso_hom,
    Functor.map_comp, ModuleCat.comp_apply] using
      congrArg (fun f => (((Γp).mapIso ((Q).mapIso
          (pullbackUnitIso (complexFibreι C₀ w.embedding)) ≪≫
            pullbackUnitIso (q[j]).val) ≪≫ geometricComplexUnitFibreIso).hom)
        (f (eT.symm (x ⊗ₜ[ℂ] y)))) hs.symm

/-- This is actual inverse evaluation ONE; it makes no statement about
residue trace. The inverse point was fixed independently by the original
positive Green frame and the evaluation-normalized inverse isomorphism. -/
theorem actualRRFrozenSerreInversePointEvaluation_green :
    actualRRFrozenSerreInversePointEvaluation
      C hregular hdim hSmooth w P A hConnected p hp j
      (actualRRCanonicalGreenIdealVector
        C hregular hdim hSmooth w P A hConnected p (q[j]) ⊗ₜ[ℂ]
       actualRRFrozenSerreInverseIdealPoint
        C hregular hdim hSmooth w P A hConnected p hp j) = 1 := by
  rw [actualRRFrozenSerreInversePointEvaluation_fixed]
  simp only [actualRRFrozenSerreInverseIdealPoint,
    ← Functor.mapIso_hom, ← Iso.toLinearEquiv_apply,
    LinearEquiv.apply_symm_apply]
  exact actualRRCanonicalGreenInverse_evaluation_one
    C hregular hdim hSmooth w P A hConnected p (q[j])

/-- Direct application of the existing local-frame unit theorem, allowing
an arbitrary source Spec R. This is only the actual composition/congruence
wrapper; it does not declare Spec(stalk) open. -/
private theorem frozenStalkFrame_section {Y Z : Scheme.{0}}
    (M : Y.Modules) (s : Z ⟶ Y) (U : Y.Opens)
    (v : Z ⟶ U.toScheme) (hv : v ≫ U.ι = s)
    (a : Γ(M,U)) (ha : Scheme.Modules.IsFrameOn a U) :
    (((Scheme.Modules.pullbackCongr hv.symm).app M ≪≫
      (Scheme.Modules.pullbackComp v U.ι).symm.app M ≪≫
      (Scheme.Modules.pullback v).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app M ≪≫
          sectionFrameRestrictionUnitIso M U a ha) ≪≫ pullbackUnitIso v).hom).app (s ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M).app U a) = 1 := by
  subst s
  simpa only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_refl,
    Category.id_comp, Scheme.Modules.Hom.comp_app, ModuleCat.comp_apply] using
      localFramePullback_unit_generator M U a ha v

/-- The literal two-step point pullback sends an actual section already
of coefficient one at Spec R to coefficient one at Spec ℂ. The only input
normalization is the displayed genuine frame equation, proved below for tG. -/
private theorem frozenPointOfStalkFrame_section {Y : Scheme.{0}}
    (M : Y.Modules) (R₀ : CommRingCat) (s : Spec R₀ ⟶ Y)
    (r₀ : Spec (CommRingCat.of ℂ) ⟶ Spec R₀)
    (p₀ : Spec (CommRingCat.of ℂ) ⟶ Y) (hp₀ : r₀ ≫ s = p₀)
    (e : (Scheme.Modules.pullback s).obj M ≅ SheafOfModules.unit (Spec R₀).ringCatSheaf)
    (U : Y.Opens) (hpU : Set.range p₀ ⊆ (U : Set Y)) (a : Γ(M,U))
    (ha : e.hom.app (s ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M).app U a) = 1) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullbackCongr hp₀.symm).app M ≪≫
        (Scheme.Modules.pullbackComp r₀ s).symm.app M ≪≫
        (Scheme.Modules.pullback r₀).mapIso e ≪≫ pullbackUnitIso r₀) ≪≫
      geometricComplexUnitFibreIso).hom
        (geometricComplexPointSection M p₀ U hpU a) = 1 := by
  subst p₀
  let ηs := (Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M
  let ηr := (Scheme.Modules.pullbackPushforwardAdjunction r₀).unit.app
    ((Scheme.Modules.pullback s).obj M)
  let ept := (Scheme.Modules.pullbackComp r₀ s).symm.app M ≪≫
    (Scheme.Modules.pullback r₀).mapIso e ≪≫ pullbackUnitIso r₀
  have hc := congrArg (fun f => (f).app U a) (originalPullbackComp_unit r₀ s M)
  have hn := pullbackUnit_naturality r₀ e.hom (s ⁻¹ᵁ U) (ηs.app U a)
  have hu : (pullbackUnitIso r₀).hom.app (r₀ ⁻¹ᵁ (s ⁻¹ᵁ U))
      (((Scheme.Modules.pullbackPushforwardAdjunction r₀).unit.app
        (SheafOfModules.unit (Spec R₀).ringCatSheaf)).app (s ⁻¹ᵁ U) 1) =
      r₀.app (s ⁻¹ᵁ U) 1 := by
    exact congrArg (fun f => (f).app (s ⁻¹ᵁ U)
      (1 : Γ(Spec R₀,s ⁻¹ᵁ U)))
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        r₀.toRingCatSheafHom)
  have hpre : ept.hom.app ((r₀ ≫ s) ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction (r₀ ≫ s)).unit.app M).app U a) = 1 := by
    change (pullbackUnitIso r₀).hom.app _
      (((Scheme.Modules.pullback r₀).map e.hom).app _
        (((Scheme.Modules.pullbackComp r₀ s).inv.app M).app _
          (((Scheme.Modules.pullbackPushforwardAdjunction (r₀ ≫ s)).unit.app M).app U a))) = _
    rw [show ((Scheme.Modules.pullbackComp r₀ s).inv.app M).app _
        (((Scheme.Modules.pullbackPushforwardAdjunction (r₀ ≫ s)).unit.app M).app U a) =
        ηr.app (s ⁻¹ᵁ U) (ηs.app U a) by
      simpa only [Scheme.Modules.Hom.comp_app, ModuleCat.comp_apply,
        Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app, ModuleCat.id_apply] using hc]
    rw [hn, ha]
    change (pullbackUnitIso r₀).hom.app _
      (((Scheme.Modules.pullbackPushforwardAdjunction r₀).unit.app
        (SheafOfModules.unit (Spec R₀).ringCatSheaf)).app (s ⁻¹ᵁ U) 1) = 1
    exact hu.trans ((r₀.app (s ⁻¹ᵁ U)).hom.map_one)
  let htop : ⊤ ≤ (r₀ ≫ s) ⁻¹ᵁ U := fun z _ => hpU ⟨z,rfl⟩
  have hn' := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf ept.hom).naturality (homOfLE htop).op)
    (((Scheme.Modules.pullbackPushforwardAdjunction (r₀ ≫ s)).unit.app M).app U a)
  change geometricComplexUnitFibreIso.hom
    (ept.hom.app ⊤ (geometricComplexPointSection M (r₀ ≫ s) U hpU a)) = 1
  rw [show ept.hom.app ⊤ (geometricComplexPointSection M (r₀ ≫ s) U hpU a) =
      (Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op
        (ept.hom.app ((r₀ ≫ s) ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction (r₀ ≫ s)).unit.app M).app U a))
      from hn']
  rw [hpre, map_one, geometricComplexUnitFibreIso_hom_apply, map_one]

local notation "s" => (Xσ).fromSpecStalk xj
local notation "εR" => Scheme.stalkClosedPointTo (q[j]).val
local notation "rR" => Spec.map εR
local notation "Jp" => (q[j]).val.ker
local notation "vW" => W.fromSpecStalkOfMem xj (hqW ⟨_,rfl⟩)
local notation "tW" => (Xσ).presheaf.map (homOfLE hWG).op (dG).2.2.1
local notation "eG" => actualRRFrozenCartierIdealPullbackFrame
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW

/-- The point frame is literally the point pullback of the frame used for
the Data36 source coefficient, not a newly selected point frame. -/
def actualRRFrozenSerreIdealStalkPointFrame :
    GeometricComplexPointFibre (Jp).toModules (q[j]).val ≃ₗ[ℂ] ℂ :=
  ((Γp).mapIso
    ((Scheme.Modules.pullbackCongr
      (Scheme.Spec_stalkClosedPointTo_fromSpecStalk (q[j]).val).symm).app (Jp).toModules ≪≫
      (Scheme.Modules.pullbackComp rR s).symm.app (Jp).toModules ≪≫
      (Scheme.Modules.pullback rR).mapIso eG ≪≫ pullbackUnitIso rR) ≪≫
    geometricComplexUnitFibreIso).toLinearEquiv

/-- The SAME actual frozen regular-equation section has coordinate one in
the pulled-back Spec(stalk) frame. Its structure-sheaf inclusion has value
zero at the point; that zero is never mistaken for this ideal-fibre vector. -/
theorem actualRRFrozenSerreIdealStalkPointFrame_section :
    actualRRFrozenSerreIdealStalkPointFrame
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW
      (geometricComplexPointSection (Jp).toModules (q[j]).val W hqW
        ((Jp).regularEquationSection ⟨W,hW⟩ tW
          (actualRRCanonicalFrozenGreenEquation_ideal
            C hregular hdim hSmooth w P A hConnected p hp j W hW hWG))) = 1 := by
  let a := (Jp).regularEquationSection ⟨W,hW⟩ tW
    (actualRRCanonicalFrozenGreenEquation_ideal
      C hregular hdim hSmooth w P A hConnected p hp j W hW hWG)
  have ha := (Jp).isFrameOn_regularEquationSection ⟨W,hW⟩
    (actualRRCanonicalFrozenGreenEquation_regular
      C hregular hdim hSmooth w P A hConnected p hp j W hW hWG)
    (actualRRCanonicalFrozenGreenEquation_ideal
      C hregular hdim hSmooth w P A hConnected p hp j W hW hWG)
  have hs := frozenStalkFrame_section (Jp).toModules s W vW
    (W.fromSpecStalkOfMem_ι xj (hqW ⟨_,rfl⟩)) a ha
  change (eG).hom.app (s ⁻¹ᵁ W)
    (((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app (Jp).toModules).app W a) = 1 at hs
  exact frozenPointOfStalkFrame_section (Jp).toModules R s rR (q[j]).val
    (Scheme.Spec_stalkClosedPointTo_fromSpecStalk (q[j]).val) eG W hqW a hs

/-- Genuine arithmetic ideal vector obtained from the inverse of the
actual Spec(stalk) frame, then the SAME selected arithmetic ideal point map. -/
def actualRRFrozenSerreIdealPointGenerator : Fibre[I] :=
  (actualRRCanonicalSelectedArithmeticIdealPointEquiv
    C hregular hdim hSmooth w P A hConnected p hp j).symm
      ((actualRRFrozenSerreIdealStalkPointFrame
        C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW).symm 1)

/-- Literal same-vector attachment; no new source frame or scalar appears. -/
theorem actualRRFrozenSerreIdealPointGenerator_eq_green :
    actualRRFrozenSerreIdealPointGenerator
      C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW =
    actualRRCanonicalGreenIdealVector
      C hregular hdim hSmooth w P A hConnected p (q[j]) := by
  apply (actualRRCanonicalSelectedArithmeticIdealPointEquiv
    C hregular hdim hSmooth w P A hConnected p hp j).injective
  apply (actualRRFrozenSerreIdealStalkPointFrame
    C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW).injective
  simp only [actualRRFrozenSerreIdealPointGenerator,
    LinearEquiv.apply_symm_apply]
  rw [actualRRCanonicalGreenIdealVector_restricted_section,
    actualRRFrozenSerreIdealStalkPointFrame_section]

/-- Required inverse-factor normalization on the actual pulled-back ideal
generator. This is exactly the original evaluation used by the arithmetic
S6 frame-change formula, with both genuine point factors still visible. -/
theorem actualRRFrozenSerreIdealPointGenerator_inverse_evaluation :
    actualRRFrozenSerreInversePointEvaluation
      C hregular hdim hSmooth w P A hConnected p hp j
      (actualRRFrozenSerreIdealPointGenerator
        C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW hW ⊗ₜ[ℂ]
       actualRRFrozenSerreInverseIdealPoint
        C hregular hdim hSmooth w P A hConnected p hp j) = 1 := by
  rw [actualRRFrozenSerreIdealPointGenerator_eq_green]
  exact actualRRFrozenSerreInversePointEvaluation_green
    C hregular hdim hSmooth w P A hConnected p hp j

end ArithCoh.Faltings.RiemannRochConstruction
