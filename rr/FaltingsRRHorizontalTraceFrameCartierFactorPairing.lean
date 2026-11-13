import FaltingsRRHorizontalTraceFramePointTensor
import FaltingsRRHorizontalTraceFrameCartierFactor
import FaltingsRRActualCanonicalGreenResidueVector
import RequestProject.SerreLambda.LineInverseEvaluationNaturality
import RequestProject.SerreLambda.ExtAtlasRefinedFrameTransition

/-! Phase A3, (R3), pairing half (P1): at the support point the dP coordinate of
`f t₀` is inverse to the dI coordinate of the point value of the Cartier frame.
The two vectors pair to one under the original evaluation, because `f`
preserves the original inverse evaluation and the frame and its dual pair to
one on `W`. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.Geom
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct
local macro "cpLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cpTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cpReceiver%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cpGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "Γp" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)
namespace ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCartierPairing

/-- The canonical pullback unit on an arbitrary open. -/
theorem pullbackUnitIso_unit_app {S T : Scheme.{0}} (f : S ⟶ T) (W : T.Opens)
    (s : Γ(T, W)) :
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit T.ringCatSheaf)).app W s) = f.app W s := by
  have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom
  rw [Adjunction.homEquiv_unit] at h
  exact ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k W) h) s

/-- The unit coordinate of the point value of the pulled-back unit section `1`. -/
theorem unitChain_one {X Y : Scheme.{0}} (ι : Y ⟶ X) (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (W : X.Opens) (hU : Set.range q ⊆ ((ι ⁻¹ᵁ W : Y.Opens) : Set Y)) :
    geometricComplexUnitFibreIso.hom ((Γp).map ((Scheme.Modules.pullback q).map
        (pullbackUnitIso ι).hom ≫ (pullbackUnitIso q).hom)
      (geometricComplexPointSection ((Scheme.Modules.pullback ι).obj
          (SheafOfModules.unit X.ringCatSheaf)) q (ι ⁻¹ᵁ W) hU
        (((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
          (SheafOfModules.unit X.ringCatSheaf)).app W (1 : Γ(X, W))))) = 1 := by
  rw [Functor.map_comp, ConcreteCategory.comp_apply, TraceFramePointNorms.pointMap_section,
    pullbackUnitIso_unit_app, map_one]
  have htop : ⊤ ≤ q ⁻¹ᵁ (ι ⁻¹ᵁ W) := fun z _ => hU ⟨z, rfl⟩
  change geometricComplexUnitFibreIso.hom ((pullbackUnitIso q).hom.app ⊤
    (moduleRes _ htop (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
      (SheafOfModules.unit Y.ringCatSheaf)).app (ι ⁻¹ᵁ W) (1 : Γ(Y, ι ⁻¹ᵁ W))))) = 1
  rw [app_moduleRes, pullbackUnitIso_unit_app, map_one, geometricComplexUnitFibreIso_hom_apply]
  change (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op 1) = 1
  rw [map_one, map_one]

/-- The unit chain of an evaluation `ev : M ≅ 𝒪` on the point value of a section
evaluating to one. -/
theorem unitChain_eval {X Y : Scheme.{0}} (ι : Y ⟶ X) (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    {M : X.Modules} (ev : M ≅ SheafOfModules.unit X.ringCatSheaf)
    (W : X.Opens) (hU : Set.range q ⊆ ((ι ⁻¹ᵁ W : Y.Opens) : Set Y)) (T : Γ(M, W))
    (hT : ev.hom.app W T = (1 : Γ(X, W))) :
    ((Γp).mapIso ((Scheme.Modules.pullback q).mapIso
        ((Scheme.Modules.pullback ι).mapIso ev ≪≫ pullbackUnitIso ι) ≪≫ pullbackUnitIso q) ≪≫
      geometricComplexUnitFibreIso).toLinearEquiv
      (geometricComplexPointSection ((Scheme.Modules.pullback ι).obj M) q (ι ⁻¹ᵁ W) hU
        (((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app M).app W T)) = 1 := by
  rw [Iso.toLinearEquiv_apply]
  change geometricComplexUnitFibreIso.hom ((Γp).map ((Scheme.Modules.pullback q).map
    ((Scheme.Modules.pullback ι).map ev.hom ≫ (pullbackUnitIso ι).hom) ≫
      (pullbackUnitIso q).hom) _) = 1
  rw [Functor.map_comp (Scheme.Modules.pullback q), Category.assoc, Functor.map_comp,
    ConcreteCategory.comp_apply, TraceFramePointNorms.pointMap_section, pullbackUnit_naturality, hT]
  exact unitChain_one ι q W hU

end ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCartierPairing

namespace ArithCoh.Faltings.RiemannRochConstruction
open TraceFrameCartierPairing
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (q : ComplexRationalPoint C σ)
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)
local notation "ηι" => (Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C σ)).unit.app

/-- The inverse of the arithmetic tensor fibre comparison on point values of
pure tensor sections. -/
theorem traceFrameCartier_tensorFibre_symm
    (M N : C.X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (eM : GeometricComplexPointFibre ((PB).obj M) q.val ≃ₗ[ℂ] ℂ)
    (eN : GeometricComplexPointFibre ((PB).obj N) q.val ≃ₗ[ℂ] ℂ)
    (W : C.X.Opens)
    (hU : Set.range q.val ⊆ (((complexFibreι C σ) ⁻¹ᵁ W : (complexFibre C σ).Opens) :
      Set (complexFibre C σ)))
    (a : Γ(M, W)) (b : Γ(N, W)) :
    ((cpTensor% actualRRArithmeticTensorFibreEquiv) C σ q M N hM hN eM eN).symm
      (geometricComplexPointSection ((PB).obj M) q.val _ hU ((ηι M).app W a) ⊗ₜ[ℂ]
        geometricComplexPointSection ((PB).obj N) q.val _ hU ((ηι N).app W b)) =
    geometricComplexPointSection ((PB).obj (sheafTensor M N)) q.val _ hU
      ((ηι (sheafTensor M N)).app W (sheafTensorSection M N W (a ⊗ₜ[Γ(C.X, W)] b))) := by
  rw [LinearEquiv.symm_apply_eq]
  rw [(cpTensor% actualRRArithmeticTensorFibreEquiv.eq_1), LinearEquiv.trans_apply,
    TraceFramePointNorms.receiver_pointSection_tmul, eq_comm, LinearEquiv.symm_apply_eq]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
    smul_eq_mul]

end ArithCoh.Faltings.RiemannRochConstruction

namespace ArithCoh.Faltings.RiemannRochConstruction
open TraceFrameCartierPairing
local notation "dCoord" => (cpGreen% ActualRRPointGreenDatum.coordinate)
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : ((cpLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (cpLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (cpLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "I" => immersionIdealSheaf (E).ι
local notation "Pp" => (cpLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "fE" => actualRRHorizontalInverseFixedPositiveIso C hregular hdim p hp

/-- The evaluation-normalized inverse iso preserves the original evaluation, as
sheaf maps (ported from the unbuilt `FaltingsRRActualFrozenSerreInverseEvaluation`). -/
theorem actualRRCartierFactor_evaluation_square :
    sheafTensorMap (𝟙 I) (fE).hom ≫
        ((cpLines% actualRRPrimeNegativePositiveIso) C₀ hregular hdim p).hom =
      (lineInverseEvaluation I (E).cartier).hom := by
  apply sheafTensorSection_hom_ext
  intro U x y
  let c := commonFrames I I (E).cartier (E).cartier
  let H : C.X.Modules := SheafOfModules.unit C.X.ringCatSheaf
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨H.presheaf, H.isSheaf⟩
    (fun a => U ⊓ c.U a) U (fun _ => homOfLE inf_le_left) ?_ _ _ (fun a => ?_)
  · intro z hz
    obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show z ∈ ⨆ a, c.U a by rw [c.iSup_eq_top]; trivial)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, hz, ha⟩
  · have he := actualRRHorizontalInverseFixedPositiveIso_original_evaluation
      C hregular hdim p hp a (U ⊓ c.U a) inf_le_right
      (moduleRes I inf_le_left x) (moduleRes (lineInverse I (E).cartier) inf_le_left y)
    rw [← lineInverseEvaluation_section] at he
    change moduleRes H (inf_le_left : U ⊓ c.U a ≤ U)
        ((sheafTensorMap (𝟙 I) (fE).hom ≫
          ((cpLines% actualRRPrimeNegativePositiveIso) C₀ hregular hdim p).hom).app U
          (sheafTensorSection _ _ U (x ⊗ₜ[Γ(C.X, U)] y))) =
      moduleRes H (inf_le_left : U ⊓ c.U a ≤ U)
        ((lineInverseEvaluation I (E).cartier).hom.app U
          (sheafTensorSection _ _ U (x ⊗ₜ[Γ(C.X, U)] y)))
    rw [← app_moduleRes, ← app_moduleRes, TraceFramePointNorms.tensorSection_restrict,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, sheafTensorSection_map,
      Scheme.Modules.Hom.id_app]
    exact he

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve)
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
attribute [local instance] coordinateAlgebra
local instance cpGenericField : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance cpGenericFinite : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance cpGenericSeparable : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
variable (w : InfinitePlace K)
  (i : actualHorizontalResidueSupportIndex C
    ((cpLines% actualRRHorizontalCartier) C.toProjectiveFlatRelativeCurve hregular hdim p hp) w.embedding)
local notation "qi" => primeHorizontalOriginalPoint C₀ E w.embedding i
local notation "Wc" => actualRRCartierFactorOpen C hregular hdim hSmooth p hp w i
local notation "xc" => (frrResidueChart C E).k.2.2
local notation "ιw" => complexFibreι C₀ w.embedding
local notation "hWc" => actualRRCartierFactorOpen_cartier C hregular hdim hSmooth p hp w i

theorem actualRRCartierFactorFrame_range :
    Set.range (qi).val ⊆ ((ιw ⁻¹ᵁ Wc : (complexFibre C₀ w.embedding).Opens) :
      Set (complexFibre C₀ w.embedding)) := by
  rintro _ ⟨y, rfl⟩
  have h := actualRRCartierFactorPa_range C hregular hdim hSmooth p hp w i ⟨y, rfl⟩
  rw [actualRRCartierFactorPa_eq] at h
  exact h

/-- The point value at the support point of the original Cartier frame of `I` on `W`. -/
def actualRRCartierFactorFramePoint :
    GeometricComplexPointFibre ((Scheme.Modules.pullback ιw).obj I) (qi).val :=
  geometricComplexPointSection ((Scheme.Modules.pullback ιw).obj I) (qi).val (ιw ⁻¹ᵁ Wc)
    (actualRRCartierFactorFrame_range C hregular hdim p hp hSmooth w i)
    (((Scheme.Modules.pullbackPushforwardAdjunction ιw).unit.app I).app Wc
      (CanonicalCartierTensor.cartierFrame C E xc Wc hWc))

/-- The original frame pairs to one with its inverse-coordinate dual through `f`. -/
theorem actualRRCartierFactor_frame_evaluation :
    ((cpLines% actualRRPrimeNegativePositiveIso) C₀ hregular hdim p).hom.app Wc
      (sheafTensorSection I Pp Wc (CanonicalCartierTensor.cartierFrame C E xc Wc hWc ⊗ₜ[Γ(C.X, Wc)]
        (fE).hom.app Wc (((CanonicalCartierTensor.inverseCoordinates C E xc).e Wc hWc).symm 1))) =
      (1 : Γ(C.X, Wc)) := by
  have h := congrArg (fun φ => φ.app Wc (sheafTensorSection I (lineInverse I (E).cartier) Wc
    (CanonicalCartierTensor.cartierFrame C E xc Wc hWc ⊗ₜ[Γ(C.X, Wc)]
      ((CanonicalCartierTensor.inverseCoordinates C E xc).e Wc hWc).symm 1)))
    (actualRRCartierFactor_evaluation_square C hregular hdim p hp)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, sheafTensorSection_map,
    Scheme.Modules.Hom.id_app] at h
  refine (Eq.trans ?_ h).trans ?_
  · rfl
  rw [lineInverseEvaluation_section, lineInverseSectionPairing_coordinates I (E).cartier xc Wc hWc]
  change (lineInverseOriginalCoordinates I (E).cartier xc).e Wc hWc
      (((lineInverseOriginalCoordinates I (E).cartier xc).e Wc hWc).symm 1) *
    (CanonicalCartierTensor.inverseCoordinates C E xc).e Wc hWc
      (((CanonicalCartierTensor.inverseCoordinates C E xc).e Wc hWc).symm 1) = 1
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, mul_one]

/-- **(P1)** The dI coordinate of the Cartier frame point and the dP coordinate of
`f t₀` are inverse. -/
theorem actualRRCartierFactor_pairing :
    dCoord ((cpGreen% actualRRPrimeNegativePointGreenDatum) C₀ hregular hdim w.embedding hSmooth
        (P w) (A w) (hConnected w) p qi)
        (actualRRCartierFactorFramePoint C hregular hdim p hp hSmooth w i) *
      dCoord ((cpGreen% actualRRPrimePositivePointGreenDatum) C₀ hregular hdim w.embedding hSmooth
        (P w) (A w) (hConnected w) p qi)
        (actualRRCartierFactorPointMap C hregular hdim hSmooth p hp w i
          (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w i)) = 1 := by
  let eI := dCoord ((cpGreen% actualRRPrimeNegativePointGreenDatum) C₀ hregular hdim w.embedding
    hSmooth (P w) (A w) (hConnected w) p qi)
  let sq := actualRRCartierFactorFramePoint C hregular hdim p hp hSmooth w i
  let v := actualRRCartierFactorPointMap C hregular hdim hSmooth p hp w i
    (actualRRCartierFactorUnit C hregular hdim hSmooth p hp w i)
  let u₀ := actualRRCanonicalGreenIdealVector C hregular hdim hSmooth w (P w) (A w) (hConnected w) p qi
  let eP := Classical.choice (geometricFibre_nonempty_linearEquiv
    ((Scheme.Modules.pullback ιw).obj Pp)
    (pullback_locallyRankOne ιw Pp
      ((cpLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p)) (qi).val)
  let Ev := (cpTensor% actualRRPrimePointEvaluation) C₀ w.embedding qi hregular hdim p eI eP
  have hP := actualRRCanonicalGreenInverse_coordinate_evaluation C hregular hdim hSmooth w
    (P w) (A w) (hConnected w) p qi v
  have hsq : sq = eI sq • u₀ := by
    apply eI.injective
    change eI sq = eI (eI sq • eI.symm 1)
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hv : v = geometricComplexPointSection ((Scheme.Modules.pullback ιw).obj Pp) (qi).val
      (ιw ⁻¹ᵁ Wc) (actualRRCartierFactorFrame_range C hregular hdim p hp hSmooth w i)
      (((Scheme.Modules.pullbackPushforwardAdjunction ιw).unit.app Pp).app Wc
        ((fE).hom.app Wc (((CanonicalCartierTensor.inverseCoordinates C E xc).e Wc hWc).symm 1))) :=
    TraceFramePointNorms.pointMap_iso_section ιw fE
      (actualRRCartierFactorPa C hregular hdim hSmooth p hp w i) (qi).val
      (actualRRCartierFactorPa_eq C hregular hdim hSmooth p hp w i) Wc
      (actualRRCartierFactorPa_range C hregular hdim hSmooth p hp w i)
      (actualRRCartierFactorFrame_range C hregular hdim p hp hSmooth w i) _
  have hEv : Ev (sq ⊗ₜ[ℂ] v) = 1 := by
    rw [hv]
    change ((((cpTensor% actualRRArithmeticTensorFibreEquiv) C₀ w.embedding qi I Pp
      ((cpLines% actualRRPrimeNegative_locallyRankOne) C₀ hregular hdim p)
      ((cpLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p) eI eP).symm.trans
      ((((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        ((Scheme.Modules.pullback (qi).val).mapIso
          ((Scheme.Modules.pullback ιw).mapIso
            ((cpLines% actualRRPrimeNegativePositiveIso) C₀ hregular hdim p) ≪≫
            pullbackUnitIso ιw) ≪≫ pullbackUnitIso (qi).val) ≪≫
        geometricComplexUnitFibreIso).toLinearEquiv))) _ = 1)
    dsimp only [sq, actualRRCartierFactorFramePoint]
    rw [LinearEquiv.trans_apply, traceFrameCartier_tensorFibre_symm]
    exact unitChain_eval ιw (qi).val _ Wc _ _
      (actualRRCartierFactor_frame_evaluation C hregular hdim p hp hSmooth w i)
  calc eI sq * dCoord ((cpGreen% actualRRPrimePositivePointGreenDatum) C₀ hregular hdim
          w.embedding hSmooth (P w) (A w) (hConnected w) p qi) v
        = eI sq * Ev (u₀ ⊗ₜ[ℂ] v) := by rw [← hP]
    _ = Ev ((eI sq • u₀) ⊗ₜ[ℂ] v) := by rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]
    _ = 1 := by rw [← hsq]; exact hEv

local macro "cpPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "cpOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/-- **(R3), reduction to the frame coordinate (D).** With (P1) proved, the
factor statement follows once Codex's fibre Cartier frame is written
`s = λ · t'` near the support point with `‖λ(c)‖` the norm of the dI
coordinate of the Cartier frame point. -/
theorem actualRRTraceFrameCartierFactor_of_frameCoordinate
    (j : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length)
    (hj : (cpOrdered% actualRRHorizontalOrderedPoint) C₀ hregular hdim p hp w.embedding j =
      primeHorizontalOriginalPoint C₀ E w.embedding i)
    (W₁ : (complexFibre C₀ w.embedding).Opens)
    (h₁' : W₁ ≤ (complexFibre C₀ w.embedding).basicOpen
      ((cpPoint% actualRRHorizontalPointOriginalGreenData)
        (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P w) (A := A w)
        (hConnected := hConnected w)).1)
    (h₁U : W₁ ≤ (complexFibre C₀ w.embedding).basicOpen
      (actualRRCartierFactorPrincipal C hregular hdim hSmooth p hp w i))
    (hc₁ : (actualHorizontalResidueSupportPoint C E w.embedding i).val default ∈ W₁)
    (l : Γ(complexFibre C₀ w.embedding, W₁))
    (hs : affineSectionRestriction h₁U (actualRRCartierFactorFibreFrame C hregular hdim hSmooth p hp w i) =
      l * affineSectionRestriction h₁'
        ((cpPoint% actualRRHorizontalPointOriginalGreenData)
          (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
          (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P w) (A := A w)
          (hConnected := hConnected w)).2.2.1)
    (hD : ‖dCoord ((cpGreen% actualRRPrimeNegativePointGreenDatum) C₀ hregular hdim w.embedding
        hSmooth (P w) (A w) (hConnected w) p qi)
        (actualRRCartierFactorFramePoint C hregular hdim p hp hSmooth w i)‖ =
      ‖AffineSchemePoint.sectionEvaluation (complexFibreMap C₀ w.embedding)
        (complexRationalPointLift C₀ w.embedding W₁
          (actualHorizontalResidueSupportPoint C E w.embedding i) hc₁) l‖) :
    ActualRRTraceFrameCartierFactor C hregular hdim hSmooth P A hConnected p hp w i := by
  refine actualRRTraceFrameCartierFactor_of_localFactor C hregular hdim hSmooth P A hConnected
    p hp w i j hj W₁ h₁' h₁U hc₁ l hs ?_
  have h1 := congrArg norm (actualRRCartierFactor_pairing C hregular hdim p hp hSmooth P A
    hConnected w i)
  rw [norm_mul, norm_one, hD] at h1
  rw [mul_comm]
  exact h1

end ArithCoh.Faltings.RiemannRochConstruction
