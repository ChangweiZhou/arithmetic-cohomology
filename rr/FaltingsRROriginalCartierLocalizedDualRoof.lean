import FaltingsRROriginalCartierStalkHomConeCoordinates
import FaltingsRROriginalCartierSingletonStalkComplex
import RequestProject.SerreLambda.S3BSerreTruncationEvaluation
import RequestProject.SerreLambda.CommonTwistSerreTruncation
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! SOURCE ONLY / UNCOMPILED. The original affine truncation cone, its
actual inclusion into the full localized Hom cone, and its ORIGINAL right
quotient. All inverses below are inverses of the proven original homology
maps. No local representative, trace scalar, or new S6 projection is chosen. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex CochainComplex
open ArithCoh.PNSerre
open scoped TensorProduct
open scoped Classical

local macro "atlasStalkLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "atlasStalkOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "correction36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "signedCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedClass%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
  (p : (atlasStalkLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal = ⊥)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (atlasStalkLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (atlasStalkLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((atlasStalkLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (atlasStalkOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "P₀" => ArithCoh.Projective.space (𝓞 K) C.dimension
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "πσ" => complexProjectiveAmbientProjection C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj

variable (k : C.regularImmersion.ι)
  (hk : (complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding) ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) (((atlasStalkOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
local notation "ac" => (⟨k,hk⟩ : {a : C.regularImmersion.ι // πσ yj ∈ C.regularImmersion.U a})

local notation "U" => C.regularImmersion.U ac.1
local notation "hU" => C.regularImmersion.affine ac.1
local notation "rs" => C.regularImmersion.equations ac.1


local notation "φ" => actualRRFrozenOriginalAtlasStalkMapAt C hregular hdim w p hp j k hk
local notation "f₀" => actualRRFrozenOriginalAtlasEquationsAt C hregular hdim w p hp j k hk
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "I₀" => C.regularImmersion.ideal k
local notation "J" => RingHom.ker ((iσ).stalkMap xj).hom

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "T" => (correction36% originalPointAffineRing) C
local notation "θ" => actualRRFrozenPointChartStalkMap C hregular hdim w p hp j
local notation "ρ" => ((iσ).stalkMap xj).hom
local notation "A" => (Xσ).presheaf.stalk xj
local instance : Algebra B A := (ρ).toAlgebra
local notation "ι₀" => (correction36% originalPointAffineScalar) C E w.embedding j₀
local notation "FS" => ModuleCat.extendScalars θ
local notation "Pₐ" => (correction36% originalPointAffineSourceResolution) C E w.embedding j₀
local notation "Qₐ" => (correction36% originalPointAffineCommonResolution) C E w.embedding j₀
local notation "Kₐ" => (correction36% originalPointAffineTargetResolution) C E w.embedding j₀
local notation "fₐ" => (correction36% originalPointAffineEquations) C E w.embedding j₀
local notation "R₀" => Γ(P₀,ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))
local notation "S₀" => Γ(C.X,C.embedding ⁻¹ᵁ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension
  ((correction36% originalPointChart) C E w.embedding j₀))


open ArithCoh.Projective ArithCoh.PNSerre
local notation "i₀" => (correction36% originalPointChart) C E w.embedding j₀
local notation "V₀" => standardOpen (𝓞 K) C.dimension i₀
local notation "GI" => (Scheme.Modules.pushforward C.embedding).obj (immersionIdealSheaf (E).ι)
local notation "GO" => (Scheme.Modules.pushforward C.embedding).obj
  (SheafOfModules.unit C.X.ringCatSheaf)
local notation "ιI" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion (E).ι)
local instance : (GI).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (E).cartier
local instance : (GO).IsFinitePresentation :=
  s3bArithmeticSource_isFinitePresentation C _ (locallyRankOne_unit C.X)
local notation "QA" => commonTwistSectionResolution (𝓞 K) C.dimension GI GO ιI
  V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
local notation "Q" => actualRRFrozenCorrectionQ C hregular hdim w p hp j
local notation "DQ" => commonTwistDualSheafComplex (𝓞 K) C.dimension GI GO ιI
local notation "Ev" => SheafOfModules.evaluation (P₀).ringCatSheaf (Opposite.op V₀)
local notation "FT" => ModuleCat.extendScalars ι₀
local notation "EB" => ((FT ⋙ FS).mapHomologicalComplex (ComplexShape.up ℕ)).obj
  (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ)
local notation "HQ" => (Q).complex.linearYonedaObj B (ModuleCat.of B B)
local notation "ωFrame" => omegaCoefficientFrame (𝓞 K) C.dimension V₀ i₀ le_rfl

local instance : Algebra R₀ T := (ι₀).toAlgebra
local instance : Algebra T B := (θ).toAlgebra

local notation "PA" => s3bAffineSectionResolution (𝓞 K) C.dimension GO
  V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
local notation "P" => actualRRFrozenCorrectionP C hregular hdim w p hp j
local notation "DU" => s3bDualSheafComplex (𝓞 K) C.dimension GO
local notation "EP" => ((FT ⋙ FS).mapHomologicalComplex (ComplexShape.up ℕ)).obj
  (((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DU)
local notation "HP" => (P).complex.linearYonedaObj B (ModuleCat.of B B)
local notation "rH" => actualRRFrozenCorrectionRightHom C hregular hdim w p hp j
local notation "r" => actualRRFrozenCorrectionRight C hregular hdim w p hp j
local notation "rA" => commonTwistSectionRight (𝓞 K) C.dimension GI GO ιI V₀
local notation "RH" => affineResolutionHomRowMap Q P rH (ModuleCat.of B B)

local notation "G" => Ev ⋙ FT ⋙ FS
local notation "GZ" => (G).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "GI0" => immersionIdealSheaf (E).ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "uI" => immersionIdealInclusion (E).ι
local notation "a" => originalCartierDualSheafTruncationArrow C (E).ι (E).cartier hO
local notation "J₀" => s3bSerreTruncation C O
local notation "J₁" => arithmeticCommonTwistSerreTruncation C GI0 O (E).cartier hO uI
local notation "j₀ι" => s3bSerreTruncationι C O
local notation "j₁ι" => arithmeticCommonTwistSerreTruncationι C GI0 O (E).cartier hO uI
local notation "DUZ" => (DU).extend ComplexShape.embeddingUpNat
local notation "DQZ" => (DQ).extend ComplexShape.embeddingUpNat
local notation "rSheaf" => commonTwistDualSheafRightZ (𝓞 K) C.dimension GI GO ιI
local notation "rB" => (GZ).map rSheaf
local notation "rHom" => originalCartierStalkDualRightZ C hregular hdim w p hp j
local notation "DC" => actualRRFrozenCorrectionDualCone C hregular hdim w p hp j
local notation "c" => (C.codimension : ℤ)
local notation "S" => originalCartierDualSingleRow C (E).ι (E).cartier hO
local notation "p₀" => s3bSerreTruncationToSingle C O hO
local notation "p₁" => arithmeticCommonTwistSerreToSingle C GI0 O (E).cartier hO uI

/-- The accepted map/extension coordinate is natural for this literal
common-right map. Negative degrees are actual zero objects. -/
private theorem cartierLocalMapExtend_right :
    rB ≫ (serreMapExtendIso G DQ).hom =
      (serreMapExtendIso G DU).hom ≫ rHom := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | ofNat n =>
      simp only [HomologicalComplex.comp_f, serreMapExtendIso_hom_f,
        Functor.mapHomologicalComplex_map_f, commonTwistDualSheafRightZ,
        HomologicalComplex.extendMap_f _ _ (i := n) rfl,
        originalCartierStalkDualRightZ, originalCartierStalkDualRight,
        Functor.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc,
        Iso.inv_hom_id_assoc]
  | negSucc n =>
      exact ((G).map_isZero (serreExtend_isZero_neg DU (Int.negSucc n) (by omega))).eq_of_src _ _

/-- Only the canonical extension coordinates and the already fixed actual
stalk Hom coordinates; no independent local dual complex. -/
def originalCartierLocalizedFullConeCoordinates : mappingCone rB ⟶ DC :=
  mappingCone.map rB rHom (serreMapExtendIso G DU).hom
      (serreMapExtendIso G DQ).hom (cartierLocalMapExtend_right C hregular hdim w p hp j) ≫
    originalCartierStalkHomConeCoordinates C hregular hdim w p hp j

private theorem cartierLocalizedFullConeCoordinates_isIso :
    IsIso (originalCartierLocalizedFullConeCoordinates C hregular hdim w p hp j) := by
  let eP := (serreMapExtendIso G DU) ≪≫
    originalCartierUnitStalkHomIsoZ C hregular hdim w p hp j
  let eQ := (serreMapExtendIso G DQ) ≪≫
    originalCartierCommonStalkHomIsoZ C hregular hdim w p hp j
  let dR := actualRRFrozenCorrectionDualArrow C hregular hdim w p hp j
  have hs : rB ≫ eQ.hom = eP.hom ≫ dR := by
    dsimp only [eP,eQ,Iso.trans_hom]
    rw [← Category.assoc,cartierLocalMapExtend_right,Category.assoc,
      originalCartierStalkHomIsoZ_right]
    rfl
  have hi : dR ≫ eQ.inv = eP.inv ≫ rB := by
    apply (cancel_mono eQ.hom).mp
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rw [hs,Iso.inv_hom_id_assoc]
  let e : mappingCone rB ≅ DC :=
    { hom := mappingCone.map rB dR eP.hom eQ.hom hs
      inv := mappingCone.map dR rB eP.inv eQ.inv hi
      hom_inv_id := by
        rw [← mappingCone.map_comp]
        simp only [Iso.hom_inv_id,mappingCone.map_id]
      inv_hom_id := by
        rw [← mappingCone.map_comp]
        simp only [Iso.inv_hom_id,mappingCone.map_id] }
  have he : originalCartierLocalizedFullConeCoordinates C hregular hdim w p hp j = e.hom := by
    unfold originalCartierLocalizedFullConeCoordinates originalCartierStalkHomConeCoordinates
    rw [← mappingCone.map_comp]
    rfl
  rw [he]
  exact e.isIso_hom

/-- Canonical truncation inclusions, evaluated by the actual original
chart and both actual scalar maps. -/
def originalCartierLocalizedDualLeftRoof :
    mappingCone ((GZ).map a) ⟶ mappingCone rB :=
  mappingCone.map ((GZ).map a) rB ((GZ).map j₀ι) ((GZ).map j₁ι) (by
    rw [← (GZ).map_comp, ← (GZ).map_comp]
    congr 1
    exact CochainComplex.ιTruncLE_naturality rSheaf c)

/-- This literal left roof is a quasi-isomorphism: use the accepted two
affine inclusions and flatness of the original chart/stalk maps. -/
theorem originalCartierLocalizedDualLeftRoof_quasiIso :
    QuasiIso (originalCartierLocalizedDualLeftRoof C hregular hdim w p hp j) := by
  letI : PreservesFiniteLimits FT := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((correction36% originalPointAffineScalar_flat) C E w.embedding j₀)
  letI : PreservesFiniteLimits FS := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((correction36% originalPointStalkScalar_flat) C E w.embedding j₀)
  letI := s3bSerreTruncationι_affine_quasiIso C O hO V₀
    (standardOpen_isAffine (𝓞 K) C.dimension i₀)
  letI := arithmeticCommonTwistSerreTruncationι_affine_quasiIso C GI0 O
    (E).cartier hO uI V₀ (standardOpen_isAffine (𝓞 K) C.dimension i₀) i₀ le_rfl
  letI : QuasiIso ((GZ).map j₀ι) := inferInstance
  letI : QuasiIso ((GZ).map j₁ι) := inferInstance
  letI := HasDerivedCategory.standard (ModuleCat B)
  let square := show (GZ).map a ≫ (GZ).map j₁ι = (GZ).map j₀ι ≫ rB from by
    rw [← (GZ).map_comp, ← (GZ).map_comp]
    congr 1
    exact CochainComplex.ιTruncLE_naturality rSheaf c
  let Φ := DerivedCategory.Q.mapTriangle.map
    (mappingCone.triangleMap ((GZ).map a) rB ((GZ).map j₀ι) ((GZ).map j₁ι) square)
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _).1
  exact CategoryTheory.Pretriangulated.isIso₃_of_isIso₁₂ Φ
    ((DerivedCategory.mem_distTriang_iff _).2 ⟨_, _, (GZ).map a, ⟨Iso.refl _⟩⟩)
    ((DerivedCategory.mem_distTriang_iff _).2 ⟨_, _, rB, ⟨Iso.refl _⟩⟩)
    inferInstance inferInstance

/-- The original right sheaf-cone quotient after the actual stalk functor. -/
def originalCartierLocalizedDualRightQuotient :
    mappingCone ((GZ).map a) ⟶ (GZ).obj (S).X₃ :=
  (mappingCone.mapHomologicalComplexIso a G).inv ≫
    (GZ).map (originalCartierDualSheafConeQuotient C (E).ι (E).cartier hO)

@[reassoc] theorem originalCartierLocalizedDualRightQuotient_inr :
    mappingCone.inr ((GZ).map a) ≫
      originalCartierLocalizedDualRightQuotient C hregular hdim w p hp j =
    (GZ).map p₁ ≫ (GZ).map (S).g := by
  unfold originalCartierLocalizedDualRightQuotient
  have h := mappingCone.map_inr a G
  have hi : mappingCone.inr ((GZ).map a) ≫
      (mappingCone.mapHomologicalComplexIso a G).inv = (GZ).map (mappingCone.inr a) := by
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hi, ← (GZ).map_comp,
    originalCartierDualSheafConeQuotient_inr, (GZ).map_comp]

/-- Actual local quotient of the full ORIGINAL Hom cone. The inverse is
of the original affine left roof and the fixed coordinate isomorphism. -/
def originalCartierLocalizedHomConeQuotient : (DC).homology c ⟶ ((GZ).obj (S).X₃).homology c := by
  letI := originalCartierLocalizedDualLeftRoof_quasiIso C hregular hdim w p hp j
  letI := cartierLocalizedFullConeCoordinates_isIso C hregular hdim w p hp j
  exact inv (homologyMap (originalCartierLocalizedFullConeCoordinates C hregular hdim w p hp j) c) ≫
    inv (homologyMap (originalCartierLocalizedDualLeftRoof C hregular hdim w p hp j) c) ≫
      homologyMap (originalCartierLocalizedDualRightQuotient C hregular hdim w p hp j) c

/-- The defining left-roof identity, with every ORIGINAL factor retained. -/
@[reassoc] theorem originalCartierLocalizedHomConeQuotient_roof :
    homologyMap (originalCartierLocalizedDualLeftRoof C hregular hdim w p hp j) c ≫
      homologyMap (originalCartierLocalizedFullConeCoordinates C hregular hdim w p hp j) c ≫
        originalCartierLocalizedHomConeQuotient C hregular hdim w p hp j =
    homologyMap (originalCartierLocalizedDualRightQuotient C hregular hdim w p hp j) c := by
  letI := originalCartierLocalizedDualLeftRoof_quasiIso C hregular hdim w p hp j
  letI := cartierLocalizedFullConeCoordinates_isIso C hregular hdim w p hp j
  simp only [originalCartierLocalizedHomConeQuotient, Category.assoc,
    IsIso.hom_inv_id_assoc]

/-- Exact common-cycle readback on the local truncated second summand.
This is the local quotient, not a statement about residue or trace. -/
theorem originalCartierLocalizedHomConeQuotient_inr
    (x : ((GZ).obj J₁).homology c) :
    originalCartierLocalizedHomConeQuotient C hregular hdim w p hp j
      (homologyMap (originalCartierLocalizedFullConeCoordinates C hregular hdim w p hp j) c
        (homologyMap (originalCartierLocalizedDualLeftRoof C hregular hdim w p hp j) c
          (homologyMap (mappingCone.inr ((GZ).map a)) c x))) =
    homologyMap ((GZ).map (S).g) c (homologyMap ((GZ).map p₁) c x) := by
  have h := congrArg (fun f => f (homologyMap (mappingCone.inr ((GZ).map a)) c x))
    (originalCartierLocalizedHomConeQuotient_roof C hregular hdim w p hp j)
  simp only [ModuleCat.comp_apply] at h
  rw [h, ← ModuleCat.comp_apply, ← homologyMap_comp,
    originalCartierLocalizedDualRightQuotient_inr, homologyMap_comp, ModuleCat.comp_apply]

end ArithCoh.Faltings.RiemannRochConstruction
