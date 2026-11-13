import FaltingsRROriginalCartierStalkHomCoordinates
import FaltingsRROriginalCommonStalkTargetPoint
import FaltingsRRFrozenOriginalSerreBaseChange
import RequestProject.SerreLambda.AffineResolutionBaseChange
import RequestProject.SerreLambda.FramedExtBaseChange
import FaltingsRRActualFrozenSerrePointFrame
import FaltingsRROriginalCommonDualExtCoordinate
import FaltingsRRActualAmbientStalkCoefficientComparison
import RequestProject.SerreLambda.CommonTwistDualTargetNaturality
import RequestProject.Archimedean.CanonicalAmbientSectionAdjunction
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import RequestProject.SerreLambda.CommonTwistDualAffineComparison
import RequestProject.SerreLambda.AffineLineCoefficientFrames
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! PRIVATE SOURCE ONLY, UNCOMPILED. The original common projective
resolution on the adapted arithmetic affine and the original nested
point-chart resolution are connected by the SAME geometric section map.
The coefficient square is literal complementary-twist multiplication. -/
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



local notation "V" => actualRRFrozenOriginalSerreAffineOpen C hregular hdim w p hp j k hk
local notation "d" => actualRRFrozenOriginalSerreAffineFrame C hregular hdim w p hp j k hk
local notation "hVU" => actualRRFrozenOriginalSerreAffineOpen_le_originalChart C hregular hdim w p hp j k hk
local notation "ψ" => actualRRFrozenOriginalSerreAffineStalkMap C hregular hdim w p hp j k hk
local notation "hψ" => actualRRFrozenOriginalSerreAffineStalkMap_flat C hregular hdim w p hp j k hk
local notation "FB" => ModuleCat.extendScalars ψ
local notation "QV" => commonTwistSectionResolution (𝓞 K) C.dimension GI GO ιI
  V (d).affine i₀ hVU
local notation "δM" => actualRRFrozenOriginalSerreSourceBaseChange C hregular hdim w p hp j k hk
local notation "δW" => actualRRFrozenOriginalSerreOmegaBaseChange C hregular hdim w p hp j k hk
local notation "term[" n "]" => commonTwistTerm (𝓞 K) C.dimension GI GO ιI n
local notation "dual[" n "]" => commonTwistDualSheafTerm (𝓞 K) C.dimension GI GO ιI n

private instance (n : ℕ) : ((term[n]).restrict (d).affine.fromSpec).IsQuasicoherent :=
  ArithCoh.TwistGeneration.restrict_isQuasicoherent (term[n]) (d).affine.fromSpec
private instance (n : ℕ) : ((term[n]).restrict
    (standardOpen_isAffine (𝓞 K) C.dimension i₀).fromSpec).IsQuasicoherent :=
  ArithCoh.TwistGeneration.restrict_isQuasicoherent (term[n])
    (standardOpen_isAffine (𝓞 K) C.dimension i₀).fromSpec

/-- The original section comparison in every resolution column. -/
def originalCartierRefinedCommonResolutionTerm (n : ℕ) :
    (FB).obj ((QV).complex.X n) ≅ (Q).complex.X n :=
  actualRRFrozenOriginalSerreSectionsBaseChange C hregular hdim w p hp j k hk (term[n])

/-- The actual differential commutation is the already constructed
naturality for its literal original sheaf arrow. -/
def originalCartierRefinedCommonResolutionMap :
    (affineResolutionExtendScalars ψ hψ QV).complex ⟶ (Q).complex where
  f n := (originalCartierRefinedCommonResolutionTerm C hregular hdim w p hp j k hk n).hom
  comm' n m hnm := by
    change m+1=n at hnm
    subst n
    simpa only [commonTwistSectionComplex_d,
      affineResolutionExtendScalars_complex,Functor.mapHomologicalComplex_obj_d,
      originalCartierRefinedCommonResolutionTerm,correction36% originalPointAffineCommonResolution,
      actualRRFrozenCorrectionQ,Functor.mapProjectiveResolution] using
      (actualRRFrozenOriginalSerreSectionsBaseChange_natural C hregular hdim w p hp j k hk
        (commonTwistDifferential (𝓞 K) C.dimension GI GO ιI m)).symm

/-- The SAME source map, not merely an arbitrary resolution lift. -/
theorem originalCartierRefinedCommonResolutionMap_augmentation :
    (originalCartierRefinedCommonResolutionMap C hregular hdim w p hp j k hk).f 0 ≫
      (Q).π.f 0 = (FB).map ((QV).π.f 0) ≫ (δM).hom := by
  simpa only [originalCartierRefinedCommonResolutionMap,
    originalCartierRefinedCommonResolutionTerm,actualRRFrozenOriginalSerreSourceBaseChange,
    commonTwistSectionResolution,commonTwistSectionAugmentation_f_zero,
    actualRRFrozenCorrectionQ,correction36% originalPointAffineCommonResolution,
    Functor.mapProjectiveResolution,Functor.mapHomologicalComplex_map_f] using
    (actualRRFrozenOriginalSerreSectionsBaseChange_natural C hregular hdim w p hp j k hk
      (commonTwistAugmentation (𝓞 K) C.dimension GI GO ιI)).symm

private def frozenCommonRestrictedHom (n : ℕ) (z : Γ(dual[n],V₀)) :
    (QV).complex.X n ⟶ ModuleCat.of Γ(P₀,V) Γ(omegaPN (𝓞 K) C.dimension,V) :=
  commonTwistDualSheafHomEquiv (𝓞 K) C.dimension GI GO ιI V i₀ hVU n
    ((dual[n]).presheaf.map (homOfLE hVU).op z)

private def frozenCommonOriginalStalkHom (n : ℕ) (z : Γ(dual[n],V₀)) :
    (Q).complex.X n ⟶ ModuleCat.of B B :=
  originalCartierCommonStalkHomTerm C hregular hdim w p hp j n
    ((1:B) ⊗ₜ[T] ((1:T) ⊗ₜ[R₀] z))

/-- The terminal square is the original Hom evaluation restricted on both
arguments. No compatibility assumption is inserted in the Ext application. -/
theorem originalCartierRefinedCommonHom_terminal (n : ℕ) (z : Γ(dual[n],V₀)) :
    (originalCartierRefinedCommonResolutionMap C hregular hdim w p hp j k hk).f n ≫
      frozenCommonOriginalStalkHom C hregular hdim w p hp j n z =
    (FB).map (frozenCommonRestrictedHom C hregular hdim w p hp j k hk n z) ≫ (δW).hom := by
  let e := originalCartierRefinedCommonResolutionTerm C hregular hdim w p hp j k hk n
  apply (cancel_epi e.inv).1
  change e.inv ≫ e.hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]
  apply ModuleCat.ExtendScalars.hom_ext
  apply ModuleCat.ExtendScalars.hom_ext
  intro v
  have hv := actualRRFrozenOriginalSerreSectionsBaseChange_restrict
    C hregular hdim w p hp j k hk (term[n]) v
  have he : e.inv ((1:B) ⊗ₜ[T] ((1:T) ⊗ₜ[R₀] v)) =
      (1:B) ⊗ₜ[Γ(P₀,V),ψ] ((term[n]).presheaf.map (homOfLE hVU).op v) := by
    rw [← hv]
    exact Iso.hom_inv_id_apply e _
  simp only [ModuleCat.comp_apply,he,ModuleCat.ExtendScalars.map_tmul,
    frozenCommonOriginalStalkHom,originalCartierCommonStalkHomTerm_tmul,
    one_mul,frozenCommonRestrictedHom]
  have hr := twistSumSectionHomEquiv_res
    (fun _ : Fin (commonTwistPresentation (𝓞 K) C.dimension GI GO ιI n).rank =>
      -((commonTwistPresentation (𝓞 K) C.dimension GI GO ιI n).degree:ℤ))
    (-((C.dimension:ℤ)+1)) i₀ le_rfl hVU z v
  change (omegaPN (𝓞 K) C.dimension).presheaf.map (homOfLE hVU).op
    (commonTwistDualSheafHomEquiv (𝓞 K) C.dimension GI GO ιI V₀ i₀ le_rfl n z v) = _ at hr
  rw [← hr,actualRRFrozenOriginalSerreOmegaBaseChange_restrict]
  rfl

private theorem frozenCommonRestrictedHom_closed
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) :
    (QV).complex.d (C.codimension+1) C.codimension ≫
      frozenCommonRestrictedHom C hregular hdim w p hp j k hk C.codimension z = 0 := by
  have hr := (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
    C.codimension).val.naturality (homOfLE hVU).op
  have hv := congrArg (fun u => u z) hr
  simp only [ConcreteCategory.comp_apply,hz,map_zero] at hv
  change (commonTwistDualSheafHomRow (𝓞 K) C.dimension GI GO ιI V).d
    C.codimension (C.codimension+1)
      (commonTwistDualSheafHomEquiv (𝓞 K) C.dimension GI GO ιI V i₀ hVU
        C.codimension ((dual[C.codimension]).presheaf.map (homOfLE hVU).op z)) = 0
  rw [commonTwistDualSheafHomEquiv_d,
    ← commonTwistDualSheafDifferential_app]
  rw [hv,map_zero]

private theorem frozenCommonOriginalStalkHom_closed
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) :
    (Q).complex.d (C.codimension+1) C.codimension ≫
      frozenCommonOriginalStalkHom C hregular hdim w p hp j C.codimension z = 0 := by
  let e := originalCartierCommonStalkHomIso C hregular hdim w p hp j
  let zB : (EB).X C.codimension := (1:B) ⊗ₜ[T] ((1:T) ⊗ₜ[R₀] z)
  have hzB : (EB).d C.codimension (C.codimension+1) zB = 0 := by
    change ((FS).map ((FT).map (s3bAffineSectionMap V₀
      (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI C.codimension))))
      ((1:B) ⊗ₜ[T] ((1:T) ⊗ₜ[R₀] z)) = 0
    simp only [ModuleCat.ExtendScalars.map_tmul,s3bAffineSectionMap_apply,hz,
      TensorProduct.tmul_zero]
  have he := congrArg (fun m => m zB) (e.hom.comm C.codimension (C.codimension+1))
  change ((HQ).d C.codimension (C.codimension+1)) (e.hom.f C.codimension zB) =
      e.hom.f (C.codimension+1) ((EB).d C.codimension (C.codimension+1) zB) at he
  rw [hzB,map_zero] at he
  exact he

/-- The original point-chart cochain represents the exact base change of
its adapted-affine Ext class. It is the actual resolution and coefficient
square above, not an arbitrary resolution lift or supplied compatibility. -/
theorem originalCartierCommonStalkExt_restricted_cycle
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) :
    (Q).extMk (frozenCommonOriginalStalkHom C hregular hdim w p hp j C.codimension z)
      (C.codimension+1) rfl
      (frozenCommonOriginalStalkHom_closed C hregular hdim w p hp j z hz) =
    extOfBaseChangeIsos ψ hψ δM δW C.codimension
      ((QV).extMk
        (frozenCommonRestrictedHom C hregular hdim w p hp j k hk C.codimension z)
        (C.codimension+1) rfl
        (frozenCommonRestrictedHom_closed C hregular hdim w p hp j k hk z hz)) := by
  apply extOfBaseChangeIsos_eq_of_square ψ hψ δM δW
  exact equationExtExtendScalars_extMk_naturality ψ hψ QV Q (δM).hom
    (originalCartierRefinedCommonResolutionMap C hregular hdim w p hp j k hk)
    (originalCartierRefinedCommonResolutionMap_augmentation C hregular hdim w p hp j k hk)
    (δW).hom
    (frozenCommonRestrictedHom C hregular hdim w p hp j k hk C.codimension z)
    (frozenCommonOriginalStalkHom C hregular hdim w p hp j C.codimension z)
    (frozenCommonRestrictedHom_closed C hregular hdim w p hp j k hk z hz)
    (frozenCommonOriginalStalkHom_closed C hregular hdim w p hp j z hz)
    (originalCartierRefinedCommonHom_terminal C hregular hdim w p hp j k hk
      C.codimension z)


local notation "DU" => ((Ev).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ

private instance : PreservesFiniteLimits FT :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((correction36% originalPointAffineScalar_flat) C E w.embedding j₀)
private instance : PreservesFiniteLimits FS :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((correction36% originalPointStalkScalar_flat) C E w.embedding j₀)

/-- The original section cocycle class, with no choice of Ext coordinates. -/
def originalCartierCommonSectionCycleClass
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) : (DU).homology C.codimension :=
  (DU).homologyπ C.codimension
    (((DU).sc C.codimension).moduleCatCyclesIso.inv ⟨z,hz⟩)

/-- Scalar extension of that SAME class through the original flat maps. -/
def originalCartierCommonExtendedCycleClass
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) : (EB).homology C.codimension :=
  (((DU).sc C.codimension).mapHomologyIso (FT ⋙ FS)).inv
    ((1:B) ⊗ₜ[T] ((1:T) ⊗ₜ[R₀]
      originalCartierCommonSectionCycleClass C hregular hdim w p hp j z hz))

/-- The canonical flat homology comparison maps the literal section class
onto the literal Hom-row class. This is just the kernel inclusion and
homology projection square for the already fixed chain isomorphism. -/
theorem originalCartierCommonExtendedCycleClass_hom
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) :
    homologyMap (originalCartierCommonStalkHomIso C hregular hdim w p hp j).hom
      C.codimension
      (originalCartierCommonExtendedCycleClass C hregular hdim w p hp j z hz) =
    (Q).linearYonedaHomologyClass
      (frozenCommonOriginalStalkHom C hregular hdim w p hp j C.codimension z)
      (frozenCommonOriginalStalkHom_closed C hregular hdim w p hp j z hz) := by
  let S := (DU).sc C.codimension
  let m := S.moduleCatLeftHomologyData
  let mB := m.map (FT ⋙ FS)
  let v : m.K := ⟨z,hz⟩
  let vB : mB.K := (1:B) ⊗ₜ[T] ((1:T) ⊗ₜ[R₀] v)
  let e := originalCartierCommonStalkHomIso C hregular hdim w p hp j
  let φ := (shortComplexFunctor (ModuleCat B) (ComplexShape.up ℕ)
    C.codimension).map e.hom
  have hclass : originalCartierCommonExtendedCycleClass C hregular hdim w p hp j z hz =
      ((EB).sc C.codimension).homologyπ (mB.cyclesIso.inv vB) := by
    unfold originalCartierCommonExtendedCycleClass originalCartierCommonSectionCycleClass
    rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq (S := S) m (FT ⋙ FS)]
    change mB.homologyIso.inv
      ((FT ⋙ FS).map m.homologyIso.hom
        ((1:B) ⊗ₜ[T] ((1:T) ⊗ₜ[R₀]
          (S.homologyπ (S.moduleCatCyclesIso.inv v))))) = _
    simp only [Functor.comp_map,ModuleCat.ExtendScalars.map_tmul]
    have hm := congrArg (fun f => f v)
      (congrArg (fun f => S.moduleCatCyclesIso.inv ≫ f)
        m.homologyπ_comp_homologyIso_hom)
    simp only [Category.assoc,Iso.inv_hom_id_assoc,ModuleCat.comp_apply] at hm
    rw [hm]
    change (mB.π ≫ mB.homologyIso.inv) vB = _
    rw [mB.π_comp_homologyIso_inv]
    rfl
  rw [hclass,(Q).linearYonedaHomologyClass_eq]
  change (((EB).sc C.codimension).homologyπ ≫ ShortComplex.homologyMap φ)
      (mB.cyclesIso.inv vB) = _
  rw [ShortComplex.homologyπ_naturality]
  congr 1
  apply (ModuleCat.mono_iff_injective (((HQ).sc C.codimension).iCycles)).mp inferInstance
  have hc := congrArg (fun f => f (mB.cyclesIso.inv vB))
    (ShortComplex.cyclesMap_i φ)
  have hm := congrArg (fun f => f vB) mB.cyclesIso_inv_comp_iCycles
  have hq := congrArg (fun f => f
      ((Q).linearYonedaCocycle
        (frozenCommonOriginalStalkHom C hregular hdim w p hp j C.codimension z)
        (frozenCommonOriginalStalkHom_closed C hregular hdim w p hp j z hz)))
    ((HQ).sc C.codimension).moduleCatCyclesIso_inv_iCycles
  simp only [ModuleCat.comp_apply] at hc hm hq
  rw [hc,hm,hq]
  change e.hom.f C.codimension
    ((FT ⋙ FS).map m.i vB) = _
  simp only [Functor.comp_map,ModuleCat.ExtendScalars.map_tmul]
  rfl

/-- Thus the actual original common homology class has exactly the
base-changed arithmetic Ext representative, not an arbitrary scalar multiple. -/
theorem originalCartierCommonStalkExt_extended_cycle
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) :
    originalCartierCommonStalkExt C hregular hdim w p hp j
      (originalCartierCommonExtendedCycleClass C hregular hdim w p hp j z hz) =
    extOfBaseChangeIsos ψ hψ δM δW C.codimension
      ((QV).extMk
        (frozenCommonRestrictedHom C hregular hdim w p hp j k hk C.codimension z)
        (C.codimension+1) rfl
        (frozenCommonRestrictedHom_closed C hregular hdim w p hp j k hk z hz)) := by
  change (Q).homologyLinearYonedaEquivExt (ModuleCat.of B B) C.codimension
    (homologyMap (originalCartierCommonStalkHomIso C hregular hdim w p hp j).hom
      C.codimension _) = _
  rw [originalCartierCommonExtendedCycleClass_hom,
    (Q).homologyLinearYonedaEquivExt_class]
  exact originalCartierCommonStalkExt_restricted_cycle
    C hregular hdim w p hp j k hk z hz


local notation "EvV" => SheafOfModules.evaluation (P₀).ringCatSheaf (Opposite.op V)
local notation "DV" => ((EvV).mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ

/-- The literal restriction of the same closed section. -/
def originalCartierCommonRestrictedCycleClass
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) : (DV).homology C.codimension :=
  (DV).homologyπ C.codimension (((DV).sc C.codimension).moduleCatCyclesIso.inv
    ⟨(dual[C.codimension]).presheaf.map (homOfLE hVU).op z,by
      have hn := congrArg (fun f => f z)
        ((commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
          C.codimension).val.naturality (homOfLE hVU).op)
      simpa only [ConcreteCategory.comp_apply,hz,map_zero] using hn.symm⟩)

/-- The affine Hom-row class of this restriction is the exact Extmk used
in the geometric base-change square. -/
theorem originalCartierCommonRestrictedCycleClass_ext
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) :
    commonTwistDualSectionExtEquiv (𝓞 K) C.dimension GI GO ιI V (d).affine
      i₀ hVU C.codimension
      (originalCartierCommonRestrictedCycleClass C hregular hdim w p hp j k hk z hz) =
    (QV).extMk
      (frozenCommonRestrictedHom C hregular hdim w p hp j k hk C.codimension z)
      (C.codimension+1) rfl
      (frozenCommonRestrictedHom_closed C hregular hdim w p hp j k hk z hz) := by
  let e := commonTwistDualSheafEvaluationIso (𝓞 K) C.dimension GI GO ιI V i₀ hVU
  let φ := (shortComplexFunctor (ModuleCat Γ(P₀,V)) (ComplexShape.up ℕ)
    C.codimension).map e.hom
  change (QV).homologyLinearYonedaEquivExt _ C.codimension
    (ShortComplex.homologyMap φ (((DV).sc C.codimension).homologyπ _)) = _
  rw [← ModuleCat.comp_apply,ShortComplex.homologyπ_naturality,ModuleCat.comp_apply]
  have hc : ShortComplex.cyclesMap φ
      (((DV).sc C.codimension).moduleCatCyclesIso.inv
        ⟨(dual[C.codimension]).presheaf.map (homOfLE hVU).op z, _⟩) =
      (((QV).complex.linearYonedaObj Γ(P₀,V) (ModuleCat.of Γ(P₀,V)
        Γ(omegaPN (𝓞 K) C.dimension,V))).sc C.codimension).moduleCatCyclesIso.inv
          ((QV).linearYonedaCocycle
            (frozenCommonRestrictedHom C hregular hdim w p hp j k hk C.codimension z)
            (frozenCommonRestrictedHom_closed C hregular hdim w p hp j k hk z hz)) := by
    apply (ModuleCat.mono_iff_injective
      ((commonTwistDualSheafHomRow (𝓞 K) C.dimension GI GO ιI V).sc
        C.codimension).iCycles).mp inferInstance
    rw [← ModuleCat.comp_apply,ShortComplex.cyclesMap_i]
    simp only [ModuleCat.comp_apply,← ModuleCat.comp_apply,
      ShortComplex.moduleCatCyclesIso_inv_iCycles]
    rfl
  rw [hc,← (QV).linearYonedaHomologyClass_eq,(QV).homologyLinearYonedaEquivExt_class]

/-- The complete actual homology/base-change attachment, expressed using
only the original common Ext equivalence on the actual refined affine. -/
theorem originalCartierCommonStalkExt_restricted_class
    (z : Γ(dual[C.codimension],V₀))
    (hz : (commonTwistDualSheafDifferential (𝓞 K) C.dimension GI GO ιI
      C.codimension).app V₀ z = 0) :
    originalCartierCommonStalkExt C hregular hdim w p hp j
      (originalCartierCommonExtendedCycleClass C hregular hdim w p hp j z hz) =
    extOfBaseChangeIsos ψ hψ δM δW C.codimension
      (commonTwistDualSectionExtEquiv (𝓞 K) C.dimension GI GO ιI V (d).affine
        i₀ hVU C.codimension
        (originalCartierCommonRestrictedCycleClass C hregular hdim w p hp j k hk z hz)) := by
  rw [originalCartierCommonRestrictedCycleClass_ext]
  exact originalCartierCommonStalkExt_extended_cycle
    C hregular hdim w p hp j k hk z hz

end ArithCoh.Faltings.RiemannRochConstruction
