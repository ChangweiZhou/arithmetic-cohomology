import FaltingsRROriginalCartierSupportedPoint
import FaltingsRROriginalSerreQuotientPointEvaluation
import FaltingsRROriginalCartierRawStalkRoof
import FaltingsRRActualRestrictionPointEvaluationEquiv
import FaltingsRRActualFrozenPacketStalkScalars

/-! SOURCE ONLY / UNCOMPILED. The original non-unit supported SI quotient
has its actual complex H0 and singleton-point readback. Restriction of scalars
is carried through its canonical homology comparison explicitly. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex CochainComplex
open ArithCoh.PNSerre
open scoped TensorProduct nonZeroDivisors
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


open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
local notation "I" => immersionIdealSheaf (E).ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "SI" => arithmeticSerreTarget C I (E).cartier
local notation "GS" => (Scheme.Modules.pushforward C.embedding).obj SI
local notation "qπ" => (qj).val ≫ complexFibreι C₀ w.embedding
local notation "qA" => qπ ≫ C.embedding
local notation "Fibre" => GeometricComplexPointFibre (complexLine C₀ w.embedding SI) (qj).val
local notation "εB" => (Scheme.stalkClosedPointTo ((qj).val ≫ iσ)).hom
local notation "εT" => (εB).comp θ
local notation "ε₀" => (εT).comp ι₀
local notation "RS" => ModuleCat.restrictScalars εB
local notation "RT" => ModuleCat.restrictScalars θ
local notation "R₀F" => ModuleCat.restrictScalars ι₀


local macro "commonPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCommonStalkTargetPoint
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "QS" => restrictQuot (E).ι SI
local notation "GQS" => (Scheme.Modules.pushforward C.embedding).obj QS
local notation "gS" => (insertionSequence (E).ι SI).g
local notation "Dσ" => arithmeticComplexSupport C₀ w.embedding E
local notation "fσ" => arithmeticComplexSupportFirst C₀ w.embedding E
local notation "iEσ" => arithmeticComplexSupportInclusion C₀ w.embedding E
local notation "rE" => actualRRRestrictionSupportPoint C₀ E w.embedding j₀
local notation "gE" => rE ≫ fσ
local notation "CU" => C.embedding ⁻¹ᵁ V₀
local notation "EU" => (E).ι ⁻¹ᵁ CU
local notation "PSI" => (Scheme.Modules.pullback (E).ι).obj SI
local notation "G" => Ev ⋙ FT ⋙ FS
local notation "GZ" => (G).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "c" => (C.codimension : ℤ)
local instance : PreservesFiniteLimits FT :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((correction36% originalPointAffineScalar_flat) C E w.embedding j₀)
local instance : PreservesFiniteLimits FS :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((correction36% originalPointStalkScalar_flat) C E w.embedding j₀)
local notation "AS" => originalCartierDualAmbientRow C (E).ι (E).cartier (locallyRankOne_unit C.X)
local notation "SS" => originalCartierDualSingleRow C (E).ι (E).cartier (locallyRankOne_unit C.X)


open Opposite ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys
open ArithCoh.PNCoh ArithCoh.TwistGeneration
local notation "R" => 𝓞 K
local notation "γ" => w.embedding.comp (algebraMap R K)
local notation "α₀" => standardChartScalar R C.dimension i₀
local notation "ρ₀" => ((θ).comp ι₀).comp α₀
local notation "β" => (θ).comp (MvPolynomial.C : ℂ →+* T)
local notation "Fℂ" => ModuleCat.extendScalars γ
local notation "FB" => ModuleCat.extendScalars ρ₀
local notation "BCℂ" => (Fℂ).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "BCB" => (FB).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "Resβ" => ModuleCat.restrictScalars β
local notation "ResβZ" => (Resβ).mapHomologicalComplex (ComplexShape.up ℤ)
local notation "TT" => originalCartierDualTranslatedRow C (E).ι (E).cartier (locallyRankOne_unit C.X)
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I (E).cartier
local notation "φσ" => baseHom (complexFibreMap C₀ w.embedding)
local notation "Qσ" => restrictQuot iEσ (complexLine C₀ w.embedding SI)
local notation "action" => baseAction (pnBase R C.dimension) GQS
local notation "cover" => pnSys R C.dimension
local macro "complexSupportedH0%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierTranslatedH0
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "complexSupportedScalar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierRawStalkComplex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "complexSupportedSingleton%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierSingletonTotal
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local instance : Algebra R ℂ := (γ).toAlgebra
local instance : Algebra ℂ B := (β).toAlgebra
local instance : Algebra R B := (ρ₀).toAlgebra
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local instance : PreservesFiniteLimits Fℂ :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- Literal dependent point transport: no new point or fibre coordinate
is selected when changing from the original split index to the ordered list. -/
def originalCartierOrderedRestrictionPointEvaluation
    (x : HR φσ Qσ 0) : Fibre := by
  simpa only [correction36% originalPoint,actualRRFrozenOriginalPointIndex_point] using
    actualRRRestrictionPointEvaluation C₀ E w.embedding SI j₀ x

/-- Its linear structure is the existing total restriction evaluation,
followed by the actual original/ordered point equality. -/
def originalCartierOrderedRestrictionPointEvaluationLinear :
    HR φσ Qσ 0 →ₗ[ℂ] Fibre := by
  simpa only [correction36% originalPoint,actualRRFrozenOriginalPointIndex_point] using
    (LinearMap.proj j₀).comp (actualRRRestrictionTotalEvaluation C₀ E w.embedding SI)

@[simp] theorem originalCartierOrderedRestrictionPointEvaluationLinear_apply
    (x : HR φσ Qσ 0) :
    originalCartierOrderedRestrictionPointEvaluationLinear C hregular hdim w p hp j x =
      originalCartierOrderedRestrictionPointEvaluation C hregular hdim w p hp j x := rfl

/-- Genuine SI pure-tensor evaluation, now in the SAME ordered point fibre
as the local supported singleton receiver. -/
theorem originalCartierSerreQuotientPointEvaluation_ordered_tmul
    (z : ℂ) (a : HR (baseHom C.f) QS 0) :
    originalCartierOrderedRestrictionPointEvaluation C hregular hdim w p hp j
      (arithmeticOriginalQuotientH0 C₀ w.embedding E SI hSI (z ⊗ₜ[R] a)) =
    z • originalCartierSupportedPointSection C hregular hdim w p hp j
      ((QS).presheaf.map (homOfLE (show CU ≤ ⊤ from le_top)).op
        (H0AddEquiv (modAb QS) ⊤ a)) := by
  have ht := originalCartierSerreQuotientPointEvaluation_tmul C E w.embedding j₀ z a
  rw [originalCartierArithmeticSupportedSerrePoint_singleton] at ht
  simpa only [originalCartierOrderedRestrictionPointEvaluation,
    originalCartierSerreSupportedPointIso,originalCartierSupportedPointSection,
    Iso.trans_hom,Iso.app_hom,Iso.symm_hom,Functor.mapIso_hom,
    Functor.map_comp,ModuleCat.comp_apply,correction36% originalPoint,
    actualRRFrozenOriginalPointIndex_point] using ht

/-- The two complex scalar maps are the same structural scalar, through
the SAME chart germ and actual complex point. -/
theorem originalCartierSupportedPoint_complexScalar (z : ℂ) : εB (β z) = z := by
  let qAσ := (qj).val ≫ iσ
  let fσ := pullback.snd (structureMap R C.dimension)
    (complexArithmeticBaseMap K w.embedding)
  have hbase : qAσ ≫ fσ = 𝟙 _ := by
    rw [qAσ,fσ,Category.assoc,complexFibreProjectiveEmbedding_base]
    exact (qj).comm
  have he := congrArg (fun e : Algebra ℂ B => e.algebraMap z)
    (actualRRFrozenAmbientComplexAlgebra_eq_structural C hregular hdim w p hp j)
  change β z = (affineSectionScalarMap fσ ⊤ ≫ (Pσ).presheaf.Γgerm yj) z at he
  rw [he]
  have hg := Scheme.germ_stalkClosedPointTo qAσ ⊤ (by trivial)
  have hb := congrArg (fun f => (f).appTop) hbase
  have hstruct : affineSectionScalarMap fσ ⊤ ≫ (Pσ).presheaf.Γgerm yj ≫
      Scheme.stalkClosedPointTo qAσ = 𝟙 (CommRingCat.of ℂ) := by
    rw [show (Pσ).presheaf.Γgerm yj = (Pσ).presheaf.germ ⊤ yj trivial from rfl,hg]
    simp only [affineSectionScalarMap,Iso.trans_hom,Functor.mapIso_hom,
      eqToIso.hom,Scheme.Hom.preimage_top,eqToHom_refl,Functor.map_id,
      Category.id_comp,Category.assoc]
    change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (fσ).appTop ≫
      qAσ.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = _
    rw [← Scheme.Hom.comp_appTop,hb]
    simp only [Scheme.Hom.id_app,Category.id_comp,Iso.inv_hom_id]
  simpa only [CommRingCat.comp_apply,CommRingCat.id_apply] using
    ConcreteCategory.congr_hom hstruct z

/-- Canonical identity on the underlying fibre, with the actual
εB∘β=id scalar proof, not a defeq assertion. -/
def originalCartierSupportedComplexRestrictionIso : (Resβ).obj ((RS).obj Fibre) ≅ Fibre :=
  LinearEquiv.toModuleIso {
    toFun := fun x => x
    invFun := fun x => x
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := by
      intro z x
      change εB (β z) • x = z • x
      rw [originalCartierSupportedPoint_complexScalar] }

/-- Exact orientation: homology of restricted scalars -> restricted
homology -> restricted actual supported point map -> original complex fibre. -/
def originalCartierComplexLocalizedSupportedPoint :
    ((ResβZ).obj ((GZ).obj (SS).X₃)).homology c ⟶ Fibre :=
  ((((GZ).obj (SS).X₃).sc c).mapHomologyIso Resβ).hom ≫
    (Resβ).map (originalCartierLocalizedSupportedPoint C hregular hdim w p hp j) ≫
      (originalCartierSupportedComplexRestrictionIso C hregular hdim w p hp j).hom

/-- Cycle projection for this actual supported single row. The restriction
homology isomorphism and the one-way evaluation comparison both keep their
canonical kernel maps; no exactness of global sections is asserted. -/
@[reassoc] private theorem cartierComplexSupportedPoint_projection :
    ((ResβZ).obj ((GZ).obj (SS).X₃)).homologyπ c ≫
      originalCartierComplexLocalizedSupportedPoint C hregular hdim w p hp j =
    ((ResβZ).obj ((GZ).obj (SS).X₃)).iCycles c ≫
      (Resβ).map ((G).map (singleObjXSelf (ComplexShape.up ℤ) c (AS).X₃).hom ≫
        originalCartierSupportedStalkPointSections C hregular hdim w p hp j) ≫
      (originalCartierSupportedComplexRestrictionIso C hregular hdim w p hp j).hom := by
  let S := ((GZ).obj (SS).X₃).sc c
  let h := S.homologyData.left
  have hπ : (S.map Resβ).homologyπ ≫ (S.mapHomologyIso Resβ).hom =
      (serreEvaluationCyclesIso Resβ S).hom ≫ (Resβ).map S.homologyπ := by
    rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq (S := S) h Resβ]
    simp only [Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc,
      ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc,
      ShortComplex.LeftHomologyData.map_π,← (Resβ).map_comp,
      ShortComplex.LeftHomologyData.π_comp_homologyIso_inv]
    have hc : (h.map Resβ).cyclesIso.hom ≫ (Resβ).map h.cyclesIso.inv =
        (serreEvaluationCyclesIso Resβ S).hom := by
      apply (cancel_mono ((Resβ).map S.iCycles)).mp
      simp only [Category.assoc,← (Resβ).map_comp,
        ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles,
        ShortComplex.LeftHomologyData.map_i,
        ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
        serreEvaluationCyclesIso_hom_i]
    simpa only [(Resβ).map_comp,Category.assoc] using
      congrArg (fun a => a ≫ (Resβ).map S.homologyπ) hc
  unfold originalCartierComplexLocalizedSupportedPoint originalCartierLocalizedSupportedPoint
  rw [← Category.assoc,hπ]
  simp only [Functor.map_comp,Category.assoc]
  rw [← (Resβ).map_comp,serreEvaluationHomologyComparison_projection]
  simp only [(Resβ).map_comp,Category.assoc]
  rw [← (G).map_comp,homologyπ_singleObjHomologySelfIso_hom,
    singleObjCyclesSelfIso_hom,(G).map_comp]
  simp only [(Resβ).map_comp,Category.assoc]
  rw [← (Resβ).map_comp,serreEvaluationCyclesIso_hom_i]
  rw [serreEvaluationCyclesIso_hom_i_assoc]
  simp only [(Resβ).map_comp,Category.assoc]

/-- Original degree-zero Cech cycle belonging to an arithmetic supported
class. This is the inverse of the existing H0 comparison, not a new gluing. -/
private def cartierSupportedArithmeticCycle (a : HR (baseHom C.f) QS 0) :=
  (fullCechTruncationKernelEquiv action cover)
    ((commonCechTruncationH0 C₀ QS).symm a)

private theorem cartierSupportedArithmeticCycle_singleton
    (a : HR (baseHom C.f) QS 0) :
    (QS).presheaf.map (homOfLE (show CU ≤ ⊤ from le_top)).op
      (H0AddEquiv (modAb QS) ⊤ a) =
    (cartierSupportedArithmeticCycle C hregular hdim w p hp j a).val.val {i₀} := by
  let z := cartierSupportedArithmeticCycle C hregular hdim w p hp j a
  let s := (fullCechSectionsEquiv action cover pnSys_cov).symm z
  have h := congrArg (fun c => (c).val.val {i₀})
    ((fullCechSectionsEquiv action cover pnSys_cov).apply_symm_apply z)
  change (sys (modAb GQS) cover).d (at0 (modAb GQS) cover s) {i₀} = _ at h
  rw [d_at0_singleton] at h
  have ha := (commonCechTruncationH0 C₀ QS).apply_symm_apply a
  rw [← ha]
  unfold commonCechTruncationH0
  simp only [LinearEquiv.trans_apply]
  rw [originalArithmeticCurveH0_sections]
  simp only [cartierSupportedArithmeticCycle,LinearEquiv.symm_apply_apply,
    fullCechTruncationKernelEquiv,LinearEquiv.apply_symm_apply]
  simpa only [CU,V₀,stdInter,Finset.inf_singleton] using h

local notation "hD" => (complexSupportedH0% cartierTranslatedH0Data)
  C w.embedding QS

/-- The literal pure tensor in the existing translated H0 data. -/
private def cartierSupportedTranslatedClass (z : ℂ) (a : HR (baseHom C.f) QS 0) :
    ((BCℂ).obj (TT).X₃).homology c :=
  (hD).homologyIso.inv (z ⊗ₜ[R]
    cartierSupportedArithmeticCycle C hregular hdim w p hp j a)

private theorem cartierSupportedTranslatedClass_H0
    (z : ℂ) (a : HR (baseHom C.f) QS 0) :
    originalCartierTranslatedArithmeticH0 C w.embedding QS
      (cartierSupportedTranslatedClass C hregular hdim w p hp j z a) = z ⊗ₜ[R] a := by
  simp only [cartierSupportedTranslatedClass,originalCartierTranslatedArithmeticH0,
    LinearEquiv.trans_apply,Iso.toLinearEquiv_apply,Iso.inv_hom_id_apply,
    LinearEquiv.baseChange_tmul,complexSupportedH0% cartierCyclesToSmart,
    cartierSupportedArithmeticCycle,LinearEquiv.symm_apply_apply,
    LinearEquiv.apply_symm_apply]

/-- On an actual pure H0 class the original single-Cech inverse and
singleton projection select precisely the original singleton section.
All map-homology and evaluation-homology comparisons are retained. -/
private theorem cartierComplexSupportedSingleton_point_one_tmul
    (a : HR (baseHom C.f) QS 0) :
    originalCartierComplexLocalizedSupportedPoint C hregular hdim w p hp j
      (homologyMap (originalCartierComplexSupportedSingleton C hregular hdim w p hp j) c
        (cartierSupportedTranslatedClass C hregular hdim w p hp j 1 a)) =
    originalCartierSupportedPointSection C hregular hdim w p hp j
      ((cartierSupportedArithmeticCycle C hregular hdim w p hp j a).val.val {i₀}) := by
  have hπ := congrArg (fun f => f ((1 : ℂ) ⊗ₜ[R]
      cartierSupportedArithmeticCycle C hregular hdim w p hp j a))
    (hD).π_comp_homologyIso_inv
  simp only [complexSupportedH0% cartierTranslatedH0Data,
    ShortComplex.LeftHomologyData.map_π,HomologicalComplex.extend.leftHomologyData_π,
    fullCechH0Data,Functor.map_id,ModuleCat.comp_apply,ModuleCat.id_apply] at hπ
  unfold cartierSupportedTranslatedClass
  rw [hπ]
  change (((BCℂ).obj (TT).X₃).homologyπ c ≫
      homologyMap (originalCartierComplexSupportedSingleton C hregular hdim w p hp j) c ≫
      originalCartierComplexLocalizedSupportedPoint C hregular hdim w p hp j)
    ((hD).cyclesIso.inv ((1 : ℂ) ⊗ₜ[R]
      cartierSupportedArithmeticCycle C hregular hdim w p hp j a)) = _
  rw [homologyπ_naturality_assoc,Category.assoc,
    cartierComplexSupportedPoint_projection]
  rw [cyclesMap_i_assoc]
  change ((hD).cyclesIso.inv ≫ ((BCℂ).obj (TT).X₃).iCycles c ≫ _)
    ((1 : ℂ) ⊗ₜ[R] cartierSupportedArithmeticCycle C hregular hdim w p hp j a) = _
  rw [ShortComplex.LeftHomologyData.cyclesIso_inv_comp_iCycles_assoc]
  unfold originalCartierComplexSupportedSingleton originalCartierLocalizedSupportedSingleton
  simp only [ModuleCat.comp_apply,HomologicalComplex.comp_f,Functor.map_comp]
  simp only [complexSupportedScalar% cartierStalkScalarChangeComplex,
    complexSupportedScalar% cartierStalkScalarChange_tmul,map_one,
    originalCartierSingletonStalkComplex,originalCartierSingletonStalkSections_one_tmul,
    ModuleCat.ExtendScalars.map_tmul,ModuleCat.extendScalarsComp_hom_app_one_tmul]
  have hs := serreCechSingleIso_hom_f R C.dimension (AS).X₃ c 0
  simp only [Nat.cast_zero,add_zero] at hs
  have hinv := congrArg (fun f => (f).f c)
    (serreCechSingleIso R C.dimension (AS).X₃ c).inv_hom_id
  simp only [HomologicalComplex.comp_f,HomologicalComplex.id_f] at hinv
  rw [hs] at hinv
  simp only [serreCechSingleRestrictionIso_hom_f,
    SerreCechSingleAux.rowXIso,serreCechComponentProjection,
    serreCechComponentIso,Nat.cast_zero,add_zero,sub_zero] at hinv
  rw [← ModuleCat.comp_apply,hinv,ModuleCat.id_apply]
  simp only [HomologicalComplex.comp_f,ModuleCat.comp_apply,
    Iso.hom_inv_id_apply,originalCartierTotalSingleton_apply,
    complexSupportedSingleton% cartierSingletonExtract,
    complexSupportedH0% cartierTranslatedH0Data,
    ShortComplex.LeftHomologyData.map_i,HomologicalComplex.extend.leftHomologyData_i,
    fullCechH0Data,ModuleCat.ExtendScalars.map_tmul,ModuleCat.ofHom_apply,
    Nat.cast_zero,sub_zero,eqToHom_refl,ModuleCat.id_apply]
  rw [originalCartierSupportedStalkPointSections_tmul]
  simp only [originalCartierSupportedComplexRestrictionIso,
    LinearEquiv.toModuleIso,map_one,mul_one,originalCartierSupportedPoint_complexScalar]

/-- The complex scalar is the original scalar action, because the actual
stalk evaluation composed with the point-chart scalar is the identity. -/
theorem originalCartierComplexSupportedSingleton_point_tmul
    (z : ℂ) (a : HR (baseHom C.f) QS 0) :
    originalCartierComplexLocalizedSupportedPoint C hregular hdim w p hp j
      (homologyMap (originalCartierComplexSupportedSingleton C hregular hdim w p hp j) c
        (cartierSupportedTranslatedClass C hregular hdim w p hp j z a)) =
    z • originalCartierSupportedPointSection C hregular hdim w p hp j
      ((cartierSupportedArithmeticCycle C hregular hdim w p hp j a).val.val {i₀}) := by
  have ht : cartierSupportedTranslatedClass C hregular hdim w p hp j z a =
      z • cartierSupportedTranslatedClass C hregular hdim w p hp j 1 a := by
    unfold cartierSupportedTranslatedClass
    rw [← map_smul]
    congr 1
    simp only [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rw [ht,map_smul,map_smul,cartierComplexSupportedSingleton_point_one_tmul]

/-- Full global receiver on EVERY actual complex supported class. The
ordered point transport is explicit in the left map; the right map retains
the canonical restriction-of-scalars homology comparison. -/
theorem originalCartierComplexSupportedSingleton_point
    (x : ((BCℂ).obj (TT).X₃).homology c) :
    originalCartierOrderedRestrictionPointEvaluation C hregular hdim w p hp j
      (originalCartierDualTranslatedQuotientPointH0 C E w.embedding x) =
    originalCartierComplexLocalizedSupportedPoint C hregular hdim w p hp j
      (homologyMap (originalCartierComplexSupportedSingleton C hregular hdim w p hp j) c x) := by
  let e := originalCartierTranslatedArithmeticH0 C w.embedding QS
  obtain ⟨y,rfl⟩ := e.symm.surjective x
  induction y using TensorProduct.induction_on with
  | zero =>
      change originalCartierOrderedRestrictionPointEvaluationLinear
        C hregular hdim w p hp j (originalCartierDualTranslatedQuotientPointH0
          C E w.embedding (e.symm 0)) = _
      simp only [map_zero]
  | add u v hu hv =>
      change originalCartierOrderedRestrictionPointEvaluationLinear
        C hregular hdim w p hp j (originalCartierDualTranslatedQuotientPointH0
          C E w.embedding (e.symm (u+v))) = _
      simpa only [map_add] using congrArg₂ (·+·) hu hv
  | tmul z a =>
      have hclass : e.symm (z ⊗ₜ[R] a) =
          cartierSupportedTranslatedClass C hregular hdim w p hp j z a := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply,cartierSupportedTranslatedClass_H0]
      rw [hclass,originalCartierComplexSupportedSingleton_point_tmul]
      unfold originalCartierDualTranslatedQuotientPointH0
      rw [LinearEquiv.trans_apply,cartierSupportedTranslatedClass_H0,
        originalCartierSerreQuotientPointEvaluation_ordered_tmul,
        cartierSupportedArithmeticCycle_singleton]

end ArithCoh.Faltings.RiemannRochConstruction
