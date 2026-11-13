import FaltingsRRFrozenOriginalSerreAffineFrame
import FaltingsRROriginalPointStalkSectionsNaturality
import FaltingsRRActualAmbientStalkCoefficientComparison
import FaltingsRRActualFrozenCartierBoundary
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnitCore
import RequestProject.Archimedean.AffineTildePullbackScalarCoordinate

/-! SOURCE ONLY, UNCOMPILED. The fixed adapted Serre affine neighbourhood
and the original point chart have ONE actual Spec(B) pullback. The source
comparison uses their genuine affine section isomorphisms and Data36's
original nested coefficient isomorphism. The omega coefficient is exactly
the original omegaPN-i0 frame extended to B. No Green ideal-frame equation
or Ext/trace identity is assumed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex CochainComplex
open ArithCoh.PNSerre ArithCoh.Projective TopologicalSpace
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
local macro "serreFrameAtlas%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualOriginalAtlasStalkFamilyAt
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

local notation "Uatlas" => C.regularImmersion.U ac.1
local notation "hUatlas" => C.regularImmersion.affine ac.1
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
local notation "i₀" => (correction36% originalPointChart) C E w.embedding j₀
local notation "I" => immersionIdealSheaf (E).ι
local notation "y" => complexFibreι C₀ w.embedding xj
local instance : IsClosedImmersion C.embedding := C.closed

open ArithCoh.Archimedean.H1BaseChange
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
open scoped ChangeOfRings
local notation "U₀" => standardOpen (𝓞 K) C.dimension i₀
local notation "hU₀" => standardOpen_isAffine (𝓞 K) C.dimension i₀
local notation "V" => actualRRFrozenOriginalSerreAffineOpen C hregular hdim w p hp j k hk
local notation "hV" => actualRRFrozenOriginalSerreAffineOpen_isAffine C hregular hdim w p hp j k hk
local notation "hVU" => actualRRFrozenOriginalSerreAffineOpen_le_originalChart C hregular hdim w p hp j k hk
local notation "hyV" => actualRRFrozenOriginalSerreAffineOpen_projection_mem C hregular hdim w p hp j k hk
local notation "γV" => actualRRFrozenOriginalSerreAffineStalkMap C hregular hdim w p hp j k hk
local notation "sB" => (Pσ).fromSpecStalk yj ≫ πσ
local notation "T" => (correction36% originalPointAffineRing) C
local notation "θ" => actualRRFrozenPointChartStalkMap C hregular hdim w p hp j
local notation "ι₀" => (correction36% originalPointAffineScalar) C E w.embedding j₀
local notation "GI" => (Scheme.Modules.pushforward C.embedding).obj I
local notation "S" => actualRRFrozenCorrectionCartierRow C hregular hdim w p hp j
local instance : (GI).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I (E).cartier
local instance : IsAffineHom πσ := by
  change IsAffineHom (pullback.fst _ (complexArithmeticBaseMap K w.embedding))
  infer_instance

private theorem frozenSerrePoint_mem_originalChart : πσ yj ∈ U₀ := hVU hyV

private def frozenSerreOpenScalar (W : (P₀).Opens) (hy : πσ yj ∈ W) : Γ(P₀,W) →+* B :=
  ((πσ).stalkMap yj).hom.comp ((P₀).presheaf.germ W (πσ yj) hy).hom

private theorem frozenSerreOpenScalar_spec (W : (P₀).Opens) (hW : IsAffineOpen W)
    (hy : πσ yj ∈ W) :
    Spec.map (CommRingCat.ofHom (frozenSerreOpenScalar C hregular hdim w p hp j W hy)) ≫
      hW.fromSpec = sB := by
  have hg := Scheme.Hom.germ_stalkMap πσ W yj hy
  unfold frozenSerreOpenScalar
  rw [show ((πσ).stalkMap yj).hom.comp ((P₀).presheaf.germ W (πσ yj) hy).hom =
      ((Pσ).presheaf.germ (πσ ⁻¹ᵁ W) yj hy).hom.comp ((πσ).app W).hom from
    congrArg (fun z => z.hom) hg]
  change Spec.map ((πσ).app W ≫ (Pσ).presheaf.germ (πσ ⁻¹ᵁ W) yj hy) ≫ hW.fromSpec = _
  rw [Spec.map_comp_assoc, IsAffineOpen.SpecMap_appLE_fromSpec πσ hW
    (hW.preimage πσ) le_rfl]
  rw [← Category.assoc, ← IsAffineOpen.fromSpecStalk,
    IsAffineOpen.fromSpecStalk_eq_fromSpecStalk]

private theorem frozenSerreOpen_preimage (W : (P₀).Opens) (hy : πσ yj ∈ W) :
    ⊤ ≤ sB ⁻¹ᵁ W := by
  apply (Scheme.preimage_eq_top_of_closedPoint_mem sB ?_).ge
  simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] using hy

/-- Canonical pullback composition for this SAME Spec(B) morphism. -/
private def frozenSerreOpenRestrictionIso (W : (P₀).Opens) (hW : IsAffineOpen W)
    (hy : πσ yj ∈ W) (N : (P₀).Modules) :
    (Scheme.Modules.pullback sB).obj N ≅
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
        (frozenSerreOpenScalar C hregular hdim w p hp j W hy)))).obj
        (N.restrict hW.fromSpec) :=
  (Scheme.Modules.pullbackCongr
    (frozenSerreOpenScalar_spec C hregular hdim w p hp j W hW hy).symm).app N ≪≫
    (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom
      (frozenSerreOpenScalar C hregular hdim w p hp j W hy))) hW.fromSpec).symm.app N ≪≫
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (frozenSerreOpenScalar C hregular hdim w p hp j W hy)))).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hW.fromSpec).symm.app N)

private theorem frozenSerreOpenRestrictionIso_section (W : (P₀).Opens)
    (hW : IsAffineOpen W) (hy : πσ yj ∈ W) (N : (P₀).Modules) (v : Γ(N,W)) :
    (frozenSerreOpenRestrictionIso C hregular hdim w p hp j W hW hy N).hom.app ⊤
      (unitTop sB N W (frozenSerreOpen_preimage C hregular hdim w p hp j W hy) v) =
    affinePullbackSectionsUnit (CommRingCat.ofHom
      (frozenSerreOpenScalar C hregular hdim w p hp j W hy)) (N.restrict hW.fromSpec)
      ((affineOpenSectionsIso N W hW).inv v) := by
  unfold frozenSerreOpenRestrictionIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [unitTop_congr, unitTop_comp_full _ hW.fromSpec N W
    (by rw [hW.fromSpec_preimage_self]), unitTop_natural,
    ← affineOpenSectionsIso_inv_unitTop N W hW v,
    ← affinePullbackSectionsUnit_eq_unitTop]

private def frozenSerreOpenTensorIso (W : (P₀).Opens) (hW : IsAffineOpen W)
    (hy : πσ yj ∈ W) (N : (P₀).Modules) [(N.restrict hW.fromSpec).IsQuasicoherent] :
    (ModuleCat.extendScalars (frozenSerreOpenScalar C hregular hdim w p hp j W hy)).obj
      (ModuleCat.of Γ(P₀,W) Γ(N,W)) ≅
      (moduleSpecΓFunctor (R := B)).obj ((Scheme.Modules.pullback sB).obj N) :=
  (ModuleCat.extendScalars (frozenSerreOpenScalar C hregular hdim w p hp j W hy)).mapIso
      (affineOpenSectionsIso N W hW).symm ≪≫
    affinePullbackSectionsIso (CommRingCat.ofHom
      (frozenSerreOpenScalar C hregular hdim w p hp j W hy)) (N.restrict hW.fromSpec) ≪≫
    (moduleSpecΓFunctor (R := B)).mapIso
      (frozenSerreOpenRestrictionIso C hregular hdim w p hp j W hW hy N).symm

private theorem frozenSerreOpenTensorIso_one_tmul (W : (P₀).Opens)
    (hW : IsAffineOpen W) (hy : πσ yj ∈ W) (N : (P₀).Modules)
    [(N.restrict hW.fromSpec).IsQuasicoherent] (v : Γ(N,W)) :
    (frozenSerreOpenTensorIso C hregular hdim w p hp j W hW hy N).hom
      ((1:B) ⊗ₜ[Γ(P₀,W),frozenSerreOpenScalar C hregular hdim w p hp j W hy] v) =
      unitTop sB N W (frozenSerreOpen_preimage C hregular hdim w p hp j W hy) v := by
  let e := (moduleSpecΓFunctor (R := B)).mapIso
    (frozenSerreOpenRestrictionIso C hregular hdim w p hp j W hW hy N)
  apply e.toLinearEquiv.injective
  change e.hom (e.inv ((affinePullbackSectionsIso _ _).hom
    ((1:B) ⊗ₜ ((affineOpenSectionsIso N W hW).inv v)))) = _
  rw [Iso.inv_hom_id_apply, affinePullbackSectionsIso_one_tmul]
  exact (frozenSerreOpenRestrictionIso_section C hregular hdim w p hp j W hW hy N v).symm

private theorem frozenSerreOriginalScalar_eq :
    frozenSerreOpenScalar C hregular hdim w p hp j U₀
      (frozenSerrePoint_mem_originalChart C hregular hdim w p hp j k hk) = (θ).comp ι₀ := by
  have h := originalPointCombinedStalkScalar_eq_germ C E w.embedding j₀
  have h' : (θ).comp ι₀ = ((Pσ).presheaf.germ (πσ ⁻¹ᵁ U₀) yj
      (frozenSerrePoint_mem_originalChart C hregular hdim w p hp j k hk)).hom.comp
        ((πσ).app U₀).hom := by
    simpa only [correction36% originalPointCombinedStalkScalar,
      actualRRFrozenPointChartStalkMap,correction36% originalPointStalkScalar,
      correction36% originalPointAmbientStalk,correction36% originalAmbientPoint,
      correction36% originalPoint,← actualRRFrozenOriginalPointIndex_point
        C hregular hdim w p hp j,Scheme.Hom.comp_apply] using h
  exact (congrArg (fun z => z.hom) (Scheme.Hom.germ_stalkMap πσ U₀ yj
    (frozenSerrePoint_mem_originalChart C hregular hdim w p hp j k hk))).trans h'.symm

/-- Data36 itself, after only the recorded original-point equality. -/
private def frozenSerreOriginalNestedGeometricIso (N : (P₀).Modules)
    [(N.restrict (hU₀).fromSpec).IsQuasicoherent] :
    (ModuleCat.extendScalars θ).obj ((ModuleCat.extendScalars ι₀).obj
      (ModuleCat.of Γ(P₀,U₀) Γ(N,U₀))) ≅
    (moduleSpecΓFunctor (R := B)).obj
      ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom ((θ).comp ι₀)))).obj
        (N.restrict (hU₀).fromSpec)) := by
  simpa only [correction36% originalPointStalkGeometricSections,
    correction36% originalPointCombinedStalkScalar,
    actualRRFrozenPointChartStalkMap,correction36% originalPointStalkScalar,
    correction36% originalPointAmbientStalk,correction36% originalAmbientPoint,
    correction36% originalPoint,← actualRRFrozenOriginalPointIndex_point
      C hregular hdim w p hp j,Scheme.Hom.comp_apply] using
    ((correction36% originalPointStalkGeometricSectionsIso) C E w.embedding j₀ N)

private def frozenSerreOriginalNestedTensorIso (N : (P₀).Modules)
    [(N.restrict (hU₀).fromSpec).IsQuasicoherent] :
    (ModuleCat.extendScalars θ).obj ((ModuleCat.extendScalars ι₀).obj
      (ModuleCat.of Γ(P₀,U₀) Γ(N,U₀))) ≅
    (moduleSpecΓFunctor (R := B)).obj ((Scheme.Modules.pullback sB).obj N) :=
  frozenSerreOriginalNestedGeometricIso C hregular hdim w p hp j N ≪≫
    (moduleSpecΓFunctor (R := B)).mapIso
      ((Scheme.Modules.pullbackCongr (congrArg (fun γ => Spec.map (CommRingCat.ofHom γ))
        (frozenSerreOriginalScalar_eq C hregular hdim w p hp j k hk).symm)).app
          (N.restrict (hU₀).fromSpec) ≪≫
        (frozenSerreOpenRestrictionIso C hregular hdim w p hp j U₀ hU₀
          (frozenSerrePoint_mem_originalChart C hregular hdim w p hp j k hk) N).symm)

private theorem frozenSerreOriginalNestedTensorIso_one_tmul (N : (P₀).Modules)
    [(N.restrict (hU₀).fromSpec).IsQuasicoherent] (v : Γ(N,U₀)) :
    (frozenSerreOriginalNestedTensorIso C hregular hdim w p hp j k hk N).hom
      ((1:B) ⊗ₜ[T,θ] ((1:T) ⊗ₜ[Γ(P₀,U₀),ι₀] v)) =
      unitTop sB N U₀ (frozenSerreOpen_preimage C hregular hdim w p hp j U₀
        (frozenSerrePoint_mem_originalChart C hregular hdim w p hp j k hk)) v := by
  have h0 : (frozenSerreOriginalNestedGeometricIso C hregular hdim w p hp j N).hom
      ((1:B) ⊗ₜ[T,θ] ((1:T) ⊗ₜ[Γ(P₀,U₀),ι₀] v)) =
      affinePullbackSectionsUnit (CommRingCat.ofHom ((θ).comp ι₀))
        (N.restrict (hU₀).fromSpec) ((affineOpenSectionsIso N U₀ hU₀).inv v) := by
    simpa only [frozenSerreOriginalNestedGeometricIso,
      correction36% originalPointStalkGeometricSections,
      correction36% originalPointCombinedStalkScalar,
      actualRRFrozenPointChartStalkMap,correction36% originalPointStalkScalar,
      correction36% originalPointAmbientStalk,correction36% originalAmbientPoint,
      correction36% originalPoint,← actualRRFrozenOriginalPointIndex_point
        C hregular hdim w p hp j,Scheme.Hom.comp_apply] using
      ((correction36% originalPointStalkGeometricSectionsIso_one_tmul)
        C E w.embedding j₀ N v)
  let e := (moduleSpecΓFunctor (R := B)).mapIso
    (frozenSerreOpenRestrictionIso C hregular hdim w p hp j U₀ hU₀
      (frozenSerrePoint_mem_originalChart C hregular hdim w p hp j k hk) N)
  apply e.toLinearEquiv.injective
  simp only [frozenSerreOriginalNestedTensorIso, Iso.trans_hom,
    Functor.mapIso_hom, Functor.map_comp, ModuleCat.comp_apply]
  rw [Iso.inv_hom_id_apply, h0,
    frozenSerreOpenRestrictionIso_section,
    affinePullbackSectionsUnit_eq_unitTop, unitTop_congr]
  rw [← affinePullbackSectionsUnit_eq_unitTop]

private theorem frozenSerreOpenTensorIso_natural (W : (P₀).Opens)
    (hW : IsAffineOpen W) (hy : πσ yj ∈ W) {N N' : (P₀).Modules}
    [(N.restrict hW.fromSpec).IsQuasicoherent]
    [(N'.restrict hW.fromSpec).IsQuasicoherent] (u : N ⟶ N') :
    (ModuleCat.extendScalars (frozenSerreOpenScalar C hregular hdim w p hp j W hy)).map
        (s3bAffineSectionMap W u) ≫
      (frozenSerreOpenTensorIso C hregular hdim w p hp j W hW hy N').hom =
    (frozenSerreOpenTensorIso C hregular hdim w p hp j W hW hy N).hom ≫
      (moduleSpecΓFunctor (R := B)).map ((Scheme.Modules.pullback sB).map u) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro v
  simpa only [ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul,
    frozenSerreOpenTensorIso_one_tmul, s3bAffineSectionMap] using
    (unitTop_natural sB u W
      (frozenSerreOpen_preimage C hregular hdim w p hp j W hy) v).symm

private theorem frozenSerreOriginalNestedTensorIso_natural {N N' : (P₀).Modules}
    [(N.restrict (hU₀).fromSpec).IsQuasicoherent]
    [(N'.restrict (hU₀).fromSpec).IsQuasicoherent] (u : N ⟶ N') :
    (ModuleCat.extendScalars θ).map
        ((ModuleCat.extendScalars ι₀).map (s3bAffineSectionMap U₀ u)) ≫
      (frozenSerreOriginalNestedTensorIso C hregular hdim w p hp j k hk N').hom =
    (frozenSerreOriginalNestedTensorIso C hregular hdim w p hp j k hk N).hom ≫
      (moduleSpecΓFunctor (R := B)).map ((Scheme.Modules.pullback sB).map u) := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul t v =>
      have ht : (1:B) ⊗ₜ[T,θ] (t ⊗ₜ[Γ(P₀,U₀),ι₀] v) =
          θ t • ((1:B) ⊗ₜ[T,θ] ((1:T) ⊗ₜ[Γ(P₀,U₀),ι₀] v)) := by
        simp only [TensorProduct.smul_tmul', TensorProduct.tmul_smul,
          Algebra.smul_def, mul_one, one_mul]
      have hn := unitTop_natural sB u U₀
        (frozenSerreOpen_preimage C hregular hdim w p hp j U₀
          (frozenSerrePoint_mem_originalChart C hregular hdim w p hp j k hk)) v
      simp only [ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul]
      rw [ht]
      simpa only [map_smul, frozenSerreOriginalNestedTensorIso_one_tmul,
        s3bAffineSectionMap, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        one_mul] using congrArg (fun z => θ t • z) hn.symm

/-- δN retains the SAME genuine Spec(B) pullback on the two affine opens.
This natural coefficient comparison is used on the original resolution
terms as well as on I; it makes no choice of coefficient frame. -/
def actualRRFrozenOriginalSerreSectionsBaseChange (N : (P₀).Modules)
    [(N.restrict (hV).fromSpec).IsQuasicoherent]
    [(N.restrict (hU₀).fromSpec).IsQuasicoherent] :
    (ModuleCat.extendScalars γV).obj (ModuleCat.of Γ(P₀,V) Γ(N,V)) ≅
      (ModuleCat.extendScalars θ).obj ((ModuleCat.extendScalars ι₀).obj
        (ModuleCat.of Γ(P₀,U₀) Γ(N,U₀))) :=
  frozenSerreOpenTensorIso C hregular hdim w p hp j V hV hyV N ≪≫
    (frozenSerreOriginalNestedTensorIso C hregular hdim w p hp j k hk N).symm

@[reassoc] theorem actualRRFrozenOriginalSerreSectionsBaseChange_natural
    {N N' : (P₀).Modules}
    [(N.restrict (hV).fromSpec).IsQuasicoherent]
    [(N.restrict (hU₀).fromSpec).IsQuasicoherent]
    [(N'.restrict (hV).fromSpec).IsQuasicoherent]
    [(N'.restrict (hU₀).fromSpec).IsQuasicoherent] (u : N ⟶ N') :
    (ModuleCat.extendScalars γV).map (s3bAffineSectionMap V u) ≫
      (actualRRFrozenOriginalSerreSectionsBaseChange C hregular hdim w p hp j k hk N').hom =
    (actualRRFrozenOriginalSerreSectionsBaseChange C hregular hdim w p hp j k hk N).hom ≫
      (ModuleCat.extendScalars θ).map
        ((ModuleCat.extendScalars ι₀).map (s3bAffineSectionMap U₀ u)) := by
  apply (cancel_mono
    (frozenSerreOriginalNestedTensorIso C hregular hdim w p hp j k hk N').hom).1
  simp only [actualRRFrozenOriginalSerreSectionsBaseChange, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [frozenSerreOriginalNestedTensorIso_natural]
  simp only [← Category.assoc, Iso.inv_hom_id_assoc]
  exact frozenSerreOpenTensorIso_natural C hregular hdim w p hp j V hV hyV u

/-- The restriction of an original U0-section has its literal old nested
one-tensor coordinate. This is a section-unit identity, not frame equality. -/
theorem actualRRFrozenOriginalSerreSectionsBaseChange_restrict
    (N : (P₀).Modules)
    [(N.restrict (hV).fromSpec).IsQuasicoherent]
    [(N.restrict (hU₀).fromSpec).IsQuasicoherent] (v : Γ(N,U₀)) :
    (actualRRFrozenOriginalSerreSectionsBaseChange C hregular hdim w p hp j k hk N).hom
      ((1:B) ⊗ₜ[Γ(P₀,V),γV] (N.presheaf.map (homOfLE hVU).op v)) =
      (1:B) ⊗ₜ[T,θ] ((1:T) ⊗ₜ[Γ(P₀,U₀),ι₀] v) := by
  apply (frozenSerreOriginalNestedTensorIso C hregular hdim w p hp j k hk N).toLinearEquiv.injective
  simp only [actualRRFrozenOriginalSerreSectionsBaseChange, Iso.trans_hom,
    Iso.symm_hom, ModuleCat.comp_apply, Iso.inv_hom_id_apply,
    frozenSerreOpenTensorIso_one_tmul, frozenSerreOriginalNestedTensorIso_one_tmul]
  unfold unitTop
  rw [unit_restrict]
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  congr 2

/-- δM: the actual refined affine source isomorphism, ending at the SAME
original Q coefficient module. No frame is inserted in this definition. -/
def actualRRFrozenOriginalSerreSourceBaseChange :
    (ModuleCat.extendScalars γV).obj (ModuleCat.of Γ(P₀,V) Γ(GI,V)) ≅ (S).X₁ := by
  letI : ((GI).restrict (hV).fromSpec).IsQuasicoherent :=
    ArithCoh.TwistGeneration.restrict_isQuasicoherent GI (hV).fromSpec
  letI : ((GI).restrict (hU₀).fromSpec).IsQuasicoherent :=
    ArithCoh.TwistGeneration.restrict_isQuasicoherent GI (hU₀).fromSpec
  exact actualRRFrozenOriginalSerreSectionsBaseChange C hregular hdim w p hp j k hk GI

/-- δW: lift the SAME original omegaPN-i0 coefficient frame, then multiply
B⊗Γ(V)Γ(V). In particular this is not a Green-normalized ideal frame. -/
def actualRRFrozenOriginalSerreOmegaBaseChange :
    (ModuleCat.extendScalars γV).obj
      (ModuleCat.of Γ(P₀,V) Γ(omegaPN (𝓞 K) C.dimension,V)) ≅ ModuleCat.of B B :=
  (ModuleCat.extendScalars γV).mapIso
      (omegaCoefficientFrame (𝓞 K) C.dimension V i₀ hVU) ≪≫
    affineScalarTensorIso (CommRingCat.ofHom γV)

theorem actualRRFrozenOriginalSerreOmegaBaseChange_tmul
    (b : B) (v : Γ(omegaPN (𝓞 K) C.dimension,V)) :
    (actualRRFrozenOriginalSerreOmegaBaseChange C hregular hdim w p hp j k hk).hom
      (b ⊗ₜ[Γ(P₀,V),γV] v) =
      b * γV ((omegaCoefficientFrame (𝓞 K) C.dimension V i₀ hVU).hom v) := by
  simp only [actualRRFrozenOriginalSerreOmegaBaseChange, Iso.trans_hom,
    Functor.mapIso_hom, ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul,
    affineScalarTensorIso_hom_tmul, CommRingCat.ofHom_hom]

theorem actualRRFrozenOriginalSerreOmegaBaseChange_frame :
    (actualRRFrozenOriginalSerreOmegaBaseChange C hregular hdim w p hp j k hk).hom
      ((1:B) ⊗ₜ[Γ(P₀,V),γV]
        ((omegaCoefficientFrame (𝓞 K) C.dimension V i₀ hVU).inv 1)) = 1 := by
  rw [actualRRFrozenOriginalSerreOmegaBaseChange_tmul, Iso.inv_hom_id_apply,
    map_one, one_mul]

/-- The literal original omega coefficient restriction square, retaining
the coefficient germ on the SAME adapted affine neighbourhood. -/
theorem actualRRFrozenOriginalSerreOmegaBaseChange_restrict
    (v : Γ(omegaPN (𝓞 K) C.dimension,U₀)) :
    (actualRRFrozenOriginalSerreOmegaBaseChange C hregular hdim w p hp j k hk).hom
      ((1:B) ⊗ₜ[Γ(P₀,V),γV]
        ((omegaPN (𝓞 K) C.dimension).presheaf.map (homOfLE hVU).op v)) =
      ((θ).comp ι₀) ((omegaCoefficientFrame (𝓞 K) C.dimension U₀ i₀ le_rfl).hom v) := by
  rw [actualRRFrozenOriginalSerreOmegaBaseChange_tmul, one_mul,
    omegaCoefficientFrame_restrict]
  change ((πσ).stalkMap yj).hom
      ((P₀).presheaf.germ V (πσ yj) hyV
        ((P₀).presheaf.map (homOfLE hVU).op
          ((omegaCoefficientFrame (𝓞 K) C.dimension U₀ i₀ le_rfl).hom v))) = _
  rw [(P₀).presheaf.germ_res_apply]
  exact congrArg (fun γ => γ
      ((omegaCoefficientFrame (𝓞 K) C.dimension U₀ i₀ le_rfl).hom v))
    (frozenSerreOriginalScalar_eq C hregular hdim w p hp j k hk)

end ArithCoh.Faltings.RiemannRochConstruction
