import FaltingsRRPointOriginalData36
import FaltingsRRActualSelectedIdealStalkModule
import FaltingsRRActualMeetingQuotientDonorPrefix
import RequestProject.ClosedImmersion.AffineBaseChange
import RequestProject.ClosedImmersion.AffinePushforward
import RequestProject.ClosedImmersion.LocalFrameQuasicoherent
import RequestProject.ClosedImmersion.ClosedImmersionPushforwardQuasicoherentCore
import RequestProject.Archimedean.H1BaseChange.AffinePullbackSectionGeneratorNaturality
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
SOURCE ONLY, UNCOMPILED. The particular Data36 arithmetic ambient-chart
pullback at B is compared with the SAME curve-stalk pullback at A. The ring
pushout is obtained from the actual embedding's section and stalk kernels.
No map Spec B -> curve, Ab-stalk module upgrade, or base-change premise is used.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.ClosedImmersion ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean.H1BaseChange
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open scoped TensorProduct ChangeOfRings
local macro "ambient36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RRPointOriginalApplication
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_separable C₀ E
variable (k : (primeHorizontalPointIndex K (primeHorizontalGenericField (C.toProjectiveFlatRelativeCurve) E)))
local notation "q" => primeHorizontalOriginalPoint C₀ E σ k
local notation "Xσ" => complexFibre C₀ σ
local notation "Pσ" => complexProjectiveAmbient C₀ σ
local notation "iσ" => complexFibreProjectiveEmbedding C₀ σ
local notation "πσ" => complexProjectiveAmbientProjection C₀ σ
local notation "ι" => complexFibreι C₀ σ
local notation "x" => (q).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "A" => (Xσ).presheaf.stalk x
local notation "B" => (ambient36% originalPointAmbientStalk) C E σ k
local notation "c" => (ambient36% originalPointChart) C E σ k
local notation "U" => standardOpen (𝓞 K) C.dimension c
local notation "hU" => standardOpen_isAffine (𝓞 K) C.dimension c
local notation "V" => C.embedding ⁻¹ᵁ U
local notation "hV" => (hU).preimage C.embedding
local notation "R₀" => Γ(space (𝓞 K) C.dimension,U)
local notation "S₀" => Γ(C.X,V)
local notation "φ" => (C.embedding.app U).hom
local notation "θ" => (ambient36% originalPointCombinedStalkScalar) C E σ k
local notation "ρ" => ((iσ).stalkMap x).hom
local notation "sA" => (Xσ).fromSpecStalk x
local instance : IsClosedImmersion C.embedding := C.closed
local instance : IsClosedImmersion iσ := complexFibreProjectiveEmbedding_isClosedImmersion C₀ σ
local instance : IsAffineHom πσ := by
  change IsAffineHom (pullback.fst _ (complexArithmeticBaseMap K σ))
  infer_instance

/-- Both polynomial coordinate changes cancel: Data36's scalar is the
literal original ambient projection followed by its actual germ. -/
theorem originalPointCombinedStalkScalar_eq_germ :
    θ = (((Pσ).presheaf.germ (πσ ⁻¹ᵁ U) (iσ x)
      ((ambient36% originalPointAmbient_mem_chart) C E σ k)).hom).comp
        ((πσ).app U).hom := by
  ext a
  dsimp only [ambient36% originalPointCombinedStalkScalar,
    ambient36% originalPointStalkScalar, ambient36% originalPointAffineScalar,
    originalToPolynomial, RingHom.comp_apply, CommRingCat.hom_comp,
    CommRingCat.ofHom_hom, ConcreteCategory.comp_apply]
  rw [AlgEquiv.apply_symm_apply]

private theorem originalPointCurveStalk_mem : ι x ∈ V := by
  have hx := (ambient36% originalPointAmbient_mem_chart) C E σ k
  change πσ (iσ x) ∈ U at hx
  change C.embedding (ι x) ∈ U
  simpa only [← Scheme.Hom.comp_apply, complexFibreProjectiveEmbedding_projection] using hx

private theorem originalPointCurveStalk_preimage : ⊤ ≤ (sA ≫ ι) ⁻¹ᵁ V := by
  apply (Scheme.preimage_eq_top_of_closedPoint_mem (sA ≫ ι) ?_).ge
  simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] using
    originalPointCurveStalk_mem C E σ k

/-- The actual S0→A scalar, defined before forming any tensor comparison. -/
def originalPointCurveStalkScalar : S₀ →+* A :=
  (canonicalSectionScalarMap (sA ≫ ι) V (originalPointCurveStalk_preimage C E σ k)).hom
local notation "ψ" => originalPointCurveStalkScalar C E σ k

private theorem originalPointCurveStalkScalar_spec :
    Spec.map (CommRingCat.ofHom ψ) ≫ (hV).fromSpec = sA ≫ ι := by
  unfold originalPointCurveStalkScalar canonicalSectionScalarMap
  rw [Spec.map_comp_assoc, IsAffineOpen.SpecMap_appLE_fromSpec
    (sA ≫ ι) hV (isAffineOpen_top _) (originalPointCurveStalk_preimage C E σ k)]
  rw [IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

private theorem originalPointCombinedStalkScalar_spec :
    Spec.map (CommRingCat.ofHom θ) ≫ (hU).fromSpec = (Pσ).fromSpecStalk (iσ x) ≫ πσ := by
  rw [originalPointCombinedStalkScalar_eq_germ]
  change Spec.map ((πσ).app U ≫ (Pσ).presheaf.germ (πσ ⁻¹ᵁ U) (iσ x)
    ((ambient36% originalPointAmbient_mem_chart) C E σ k)) ≫ (hU).fromSpec = _
  rw [Spec.map_comp_assoc, IsAffineOpen.SpecMap_appLE_fromSpec πσ hU
    ((hU).preimage πσ) le_rfl]
  rw [← Category.assoc, ← IsAffineOpen.fromSpecStalk,
    IsAffineOpen.fromSpecStalk_eq_fromSpecStalk]

/-- The exact scalar square of the original embedding, its actual complex
pullback and the two genuine stalk maps. -/
theorem originalPointCurveStalkScalar_square : (ψ).comp φ = (ρ).comp θ := by
  suffices h : CommRingCat.ofHom ((ψ).comp φ) = CommRingCat.ofHom ((ρ).comp θ) from
    congrArg CommRingCat.Hom.hom h
  apply Spec.map_injective
  apply (cancel_mono (hU).fromSpec).1
  change Spec.map (CommRingCat.ofHom φ ≫ CommRingCat.ofHom ψ) ≫ (hU).fromSpec =
    Spec.map (CommRingCat.ofHom θ ≫ CommRingCat.ofHom ρ) ≫ (hU).fromSpec
  rw [Spec.map_comp_assoc, IsAffineOpen.SpecMap_appLE_fromSpec C.embedding hU hV le_rfl]
  rw [← Category.assoc, originalPointCurveStalkScalar_spec, Category.assoc,
    ← complexFibreProjectiveEmbedding_projection]
  rw [Spec.map_comp_assoc, originalPointCombinedStalkScalar_spec,
    ← Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk]
  simp only [Category.assoc]

/-- The SAME Data36 scalar maps the old embedding ideal to the kernel of
the actual curve-stalk quotient. No regular-equation replacement is needed. -/
theorem originalPointCombinedStalkScalar_kernel :
    RingHom.ker ρ = (RingHom.ker φ).map θ := by
  have hk := closedPullback_app_kernel_on_affineOpen
    (complexFibreProjectiveEmbedding_isPullback C₀ σ) U hU
  have hl := closedImmersion_stalkMap_kernel_on_affineOpen iσ (πσ ⁻¹ᵁ U)
    ((hU).preimage πσ) x ((ambient36% originalPointAmbient_mem_chart) C E σ k)
  rw [hl, hk, Ideal.map_map, originalPointCombinedStalkScalar_eq_germ]

local instance : Algebra R₀ S₀ := (φ).toAlgebra
local instance : Algebra R₀ B := (θ).toAlgebra
local instance : Algebra B A := (ρ).toAlgebra
local instance : Algebra S₀ A := (ψ).toAlgebra
local instance : Algebra R₀ A := ((ρ).comp θ).toAlgebra
local instance : IsScalarTower R₀ B A := IsScalarTower.of_algebraMap_eq fun _ => rfl
local instance : IsScalarTower R₀ S₀ A :=
  IsScalarTower.of_algebraMap_eq fun z => congrArg (fun f : R₀ →+* A => f z)
    (originalPointCurveStalkScalar_square C E σ k).symm

/-- The old affine quotient as its actual S0 algebra, without a selected
basis or normalization scalar. -/
private def originalPointArithmeticQuotientAlgEquiv :
    (R₀ ⧸ RingHom.ker φ) ≃ₐ[R₀] S₀ :=
  AlgEquiv.ofRingEquiv (f := (φ).quotientKerEquivOfSurjective (C.embedding.app_surjective U hU))
    (fun z => RingHom.quotientKerEquivOfSurjective_apply_mk _ z)

/-- Literal tensor quotient/localization comparison B⊗R0 S0→A. -/
def originalPointAmbientCurveStalkTensorEquiv : (B ⊗[R₀] S₀) ≃ₐ[B] A := by
  let I := RingHom.ker φ
  let e₀ := Algebra.TensorProduct.congr (AlgEquiv.refl B B)
    (originalPointArithmeticQuotientAlgEquiv C E σ k).symm
  let e₁ := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B I).symm
  let e₂ : (B ⧸ I.map θ) ≃ₐ[B] (B ⧸ RingHom.ker ρ) :=
    Ideal.quotientEquivAlgOfEq B (originalPointCombinedStalkScalar_kernel C E σ k).symm
  let e₃ : (B ⧸ RingHom.ker ρ) ≃ₐ[B] A :=
    AlgEquiv.ofRingEquiv
      (f := (ρ).quotientKerEquivOfSurjective ((iσ).stalkMap_surjective x))
      (fun z => RingHom.quotientKerEquivOfSurjective_apply_mk _ z)
  exact e₀.trans (e₁.trans (e₂.trans e₃))

/-- The ring equivalence preserves both actual arrows, not merely kernels. -/
theorem originalPointAmbientCurveStalkTensorEquiv_tmul (b : B) (z : S₀) :
    originalPointAmbientCurveStalkTensorEquiv C E σ k (b ⊗ₜ[R₀] z) = ρ b * ψ z := by
  obtain ⟨r, rfl⟩ := C.embedding.app_surjective U hU z
  unfold originalPointAmbientCurveStalkTensorEquiv originalPointArithmeticQuotientAlgEquiv
  simp only [AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.refl_apply, AlgEquiv.ofRingEquiv_apply,
    RingHom.quotientKerEquivOfSurjective_symm_apply,
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul,
    Ideal.quotientEquivAlgOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  change ρ (θ r * b) = ρ b * ψ (φ r)
  rw [map_mul, ← RingHom.comp_apply, ← originalPointCurveStalkScalar_square]
  simp only [RingHom.comp_apply, mul_comm]

/-- The actual scalar square is a pushout, as a CONSEQUENCE of the original
kernel formulas. This is not an extra argument to the coefficient receiver. -/
theorem originalPointAmbientCurveStalk_isPushout : Algebra.IsPushout R₀ B S₀ A := by
  rw [Algebra.isPushout_iff]
  refine IsBaseChange.of_equiv (originalPointAmbientCurveStalkTensorEquiv C E σ k).toLinearEquiv ?_
  intro z
  simpa only [map_one, one_mul] using
    originalPointAmbientCurveStalkTensorEquiv_tmul C E σ k 1 z

/-! The remaining maps are only the two existing affine section comparisons
and the just-proved SAME ring pushout. The raw direct-image section module
is definitionally restriction of scalars of the curve section module. -/

private def pointSectionMap {Y : Scheme} (W : Y.Opens)
    {N M : Y.Modules} (u : N ⟶ M) :
    ModuleCat.of Γ(Y,W) Γ(N,W) ⟶ ModuleCat.of Γ(Y,W) Γ(M,W) :=
  ModuleCat.ofHom { toFun := u.app W
    map_add' := map_add (u.app W).hom
    map_smul' := fun a z => u.app_smul a z }

/-- Naturality of the original affine-open restriction on sections. -/
private theorem pointAffineOpenSections_natural {Y : Scheme} (W : Y.Opens)
    (hW : IsAffineOpen W) {N M : Y.Modules} (u : N ⟶ M) :
    (moduleSpecΓFunctor (R := Γ(Y,W))).map
        ((Scheme.Modules.restrictFunctor hW.fromSpec).map u) ≫
      (affineOpenSectionsIso M W hW).hom =
    (affineOpenSectionsIso N W hW).hom ≫ pointSectionMap W u := by
  apply ModuleCat.hom_ext
  ext z
  dsimp only [affineOpenSectionsIso, originalAffineSectionsLinearIso,
    Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, pointSectionMap,
    ModuleCat.ofHom_apply]
  simp only [Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.restrictAppIso, Scheme.Modules.restrict_map,
    Iso.trans_hom, ModuleCat.comp_apply]
  simp only [← CategoryTheory.NatTrans.naturality_apply]

/-- Naturality of the existing affine tensor comparison, proved on its
actual adjunction-unit generators. No square is an input. -/
private theorem pointAffinePullbackSections_natural {R S : CommRingCat}
    (a : R ⟶ S) {N M : (Spec R).Modules}
    [N.IsQuasicoherent] [M.IsQuasicoherent] (u : N ⟶ M) :
    (ModuleCat.extendScalars a.hom).map ((moduleSpecΓFunctor (R := R)).map u) ≫
      (affinePullbackSectionsIso a M).hom =
    (affinePullbackSectionsIso a N).hom ≫
      (moduleSpecΓFunctor (R := S)).map ((Scheme.Modules.pullback (Spec.map a)).map u) := by
  have hn : affinePullbackSectionsUnit a N ≫
      (ModuleCat.restrictScalars a.hom).map
        ((moduleSpecΓFunctor (R := S)).map
          ((Scheme.Modules.pullback (Spec.map a)).map u)) =
      (moduleSpecΓFunctor (R := R)).map u ≫ affinePullbackSectionsUnit a M := by
    dsimp only [affinePullbackSectionsUnit]
    have h := (ArithCoh.RelativeCanonical.affinePushforwardSectionsNatIso a).hom.naturality
      ((Scheme.Modules.pullback (Spec.map a)).map u)
    simp only [Functor.comp_map] at h
    rw [Category.assoc, ← h, ← Functor.map_comp_assoc,
      ← (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map a)).unit.naturality]
    simp only [Functor.map_comp, Functor.id_map, Category.assoc]
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  simpa only [ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul,
    affinePullbackSectionsIso_one_tmul] using
      (congrArg (fun f => f z) hn).symm

private theorem originalPointCurveChart_quasicoherent
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (N.restrict (hV).fromSpec).IsQuasicoherent := by
  exact isQuasicoherent_of_localRankOneFrames _
    (locallyRankOne_of_iso ((Scheme.Modules.restrictFunctorIsoPullback (hV).fromSpec).app N)
      (pullback_locallyRankOne (hV).fromSpec N hN))

private theorem originalPointAmbientChart_quasicoherent
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ((arithmeticSerrePushforward C₀ N hN).restrict (hU).fromSpec).IsQuasicoherent := by
  letI : N.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames N hN
  letI : ((Scheme.Modules.pushforward C.embedding).obj N).IsQuasicoherent :=
    closedImmersion_pushforward_isQuasicoherent_of_isQuasicoherent C.embedding N
  exact ArithCoh.TwistGeneration.restrict_isQuasicoherent
    ((Scheme.Modules.pushforward C.embedding).obj N) (hU).fromSpec

/-- Same old arithmetic ambient chart tensor, before the Data36 two-step
polynomial scalar presentation. -/
private def originalPointAmbientStalkSectionsTensorIso
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (ModuleCat.extendScalars θ).obj
      (ModuleCat.of R₀ Γ(arithmeticSerrePushforward C₀ N hN,U)) ≅
    (ambient36% originalPointStalkGeometricSections) C E σ k
      (arithmeticSerrePushforward C₀ N hN) := by
  letI := originalPointAmbientChart_quasicoherent C E σ k N hN
  exact (ModuleCat.extendScalars θ).mapIso
      (affineOpenSectionsIso (arithmeticSerrePushforward C₀ N hN) U hU).symm ≪≫
    affinePullbackSectionsIso (CommRingCat.ofHom θ)
      ((arithmeticSerrePushforward C₀ N hN).restrict (hU).fromSpec)

/-- Actual curve-stalk pullback expressed through the SAME original curve
chart. This is a natural isomorphism, so its arrow square is not assumed. -/
private def originalPointCurveStalkRestrictionIso :
    Scheme.Modules.restrictFunctor (hV).fromSpec ⋙
      Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom ψ)) ≅
    Scheme.Modules.pullback ι ⋙ Scheme.Modules.pullback sA :=
  isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback (hV).fromSpec)
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom ψ))) ≪≫
    Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom ψ)) (hV).fromSpec ≪≫
    Scheme.Modules.pullbackCongr (originalPointCurveStalkScalar_spec C E σ k) ≪≫
    (Scheme.Modules.pullbackComp sA ι).symm

private def originalPointCurveStalkSectionsTensorIso
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (ModuleCat.extendScalars ψ).obj (ModuleCat.of S₀ Γ(N,V)) ≅
    (moduleSpecΓFunctor (R := A)).obj
      ((Scheme.Modules.pullback sA).obj ((Scheme.Modules.pullback ι).obj N)) := by
  letI := originalPointCurveChart_quasicoherent C E σ k N hN
  exact (ModuleCat.extendScalars ψ).mapIso (affineOpenSectionsIso N V hV).symm ≪≫
    affinePullbackSectionsIso (CommRingCat.ofHom ψ) (N.restrict (hV).fromSpec) ≪≫
    (moduleSpecΓFunctor (R := A)).mapIso
      ((originalPointCurveStalkRestrictionIso C E σ k).app N)

/-- The actual B-linear closed-immersion coefficient comparison. Source is
literally Data36's genuine ambient pullback sections. Target is restriction
of scalars of genuine curve-stalk pullback sections, never an Ab stalk. -/
def originalPointStalkCoefficientComparison
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (ambient36% originalPointStalkGeometricSections) C E σ k
      (arithmeticSerrePushforward C₀ N hN) ≅
    (ModuleCat.restrictScalars ρ).obj
      ((moduleSpecΓFunctor (R := A)).obj
        ((Scheme.Modules.pullback sA).obj ((Scheme.Modules.pullback ι).obj N))) := by
  letI := originalPointAmbientCurveStalk_isPushout C E σ k
  let M := ModuleCat.of S₀ Γ(N,V)
  letI : Module R₀ M := Module.compHom M φ
  letI : IsScalarTower R₀ S₀ M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact (originalPointAmbientStalkSectionsTensorIso C E σ k N hN).symm ≪≫
    (Algebra.IsPushout.cancelBaseChange R₀ B S₀ A M).symm.toModuleIso ≪≫
    (ModuleCat.restrictScalars ρ).mapIso
      (originalPointCurveStalkSectionsTensorIso C E σ k N hN)

/-- The comparison retains the literal section generators and both scalar
maps. It is not an independently chosen equivalence of coefficient lines. -/
theorem originalPointStalkCoefficientComparison_one_tmul
    (N : C.X.Modules) (hN : LocallyRankOne N) (z : Γ(N,V)) :
    (originalPointStalkCoefficientComparison C E σ k N hN).hom
      ((originalPointAmbientStalkSectionsTensorIso C E σ k N hN).hom
        ((1 : B) ⊗ₜ[R₀,θ] z)) =
    (originalPointCurveStalkSectionsTensorIso C E σ k N hN).hom
      ((1 : A) ⊗ₜ[S₀,ψ] z) := by
  letI := originalPointAmbientCurveStalk_isPushout C E σ k
  simp only [originalPointStalkCoefficientComparison, Iso.trans_hom,
    ModuleCat.comp_apply, Iso.inv_hom_id_apply, Functor.mapIso_hom,
    Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one]

private theorem originalPointAmbientStalkSectionsTensorIso_natural
    (N M : C.X.Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M)
    (u : N ⟶ M) :
    (ModuleCat.extendScalars θ).map
      (pointSectionMap U ((Scheme.Modules.pushforward C.embedding).map u)) ≫
      (originalPointAmbientStalkSectionsTensorIso C E σ k M hM).hom =
    (originalPointAmbientStalkSectionsTensorIso C E σ k N hN).hom ≫
      (ambient36% originalPointStalkGeometricSectionMap) C E σ k
        ((Scheme.Modules.pushforward C.embedding).map u) := by
  letI := originalPointAmbientChart_quasicoherent C E σ k N hN
  letI := originalPointAmbientChart_quasicoherent C E σ k M hM
  have h := pointAffineOpenSections_natural U hU
    ((Scheme.Modules.pushforward C.embedding).map u)
  have hinv := congrArg (fun v =>
    (affineOpenSectionsIso (arithmeticSerrePushforward C₀ N hN) U hU).inv ≫ v ≫
      (affineOpenSectionsIso (arithmeticSerrePushforward C₀ M hM) U hU).inv) h
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc] at hinv
  dsimp only [originalPointAmbientStalkSectionsTensorIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, ambient36% originalPointStalkGeometricSectionMap]
  rw [← Category.assoc, ← Functor.map_comp, ← hinv, Functor.map_comp]
  rw [Category.assoc, pointAffinePullbackSections_natural]
  simp only [Category.assoc]

private theorem originalPointCurveStalkSectionsTensorIso_natural
    (N M : C.X.Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M)
    (u : N ⟶ M) :
    (ModuleCat.extendScalars ψ).map (pointSectionMap V u) ≫
      (originalPointCurveStalkSectionsTensorIso C E σ k M hM).hom =
    (originalPointCurveStalkSectionsTensorIso C E σ k N hN).hom ≫
      (moduleSpecΓFunctor (R := A)).map
        ((Scheme.Modules.pullback sA).map ((Scheme.Modules.pullback ι).map u)) := by
  letI := originalPointCurveChart_quasicoherent C E σ k N hN
  letI := originalPointCurveChart_quasicoherent C E σ k M hM
  have h := pointAffineOpenSections_natural V hV u
  have hinv := congrArg (fun v => (affineOpenSectionsIso N V hV).inv ≫ v ≫
    (affineOpenSectionsIso M V hV).inv) h
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc] at hinv
  have hr := (originalPointCurveStalkRestrictionIso C E σ k).hom.naturality u
  simp only [Functor.comp_map] at hr
  dsimp only [originalPointCurveStalkSectionsTensorIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← Functor.map_comp, ← hinv, Functor.map_comp]
  rw [Category.assoc, pointAffinePullbackSections_natural]
  simp only [Category.assoc]
  rw [← Functor.map_comp, hr, Functor.map_comp]
  simp only [Category.assoc]

/-- Naturality on the original arithmetic coefficient arrow, including the
actual ideal inclusion. The proof reduces to one-tensors of old sections. -/
theorem originalPointStalkCoefficientComparison_natural
    (N M : C.X.Modules) (hN : LocallyRankOne N) (hM : LocallyRankOne M)
    (u : N ⟶ M) :
    (ambient36% originalPointStalkGeometricSectionMap) C E σ k
        ((Scheme.Modules.pushforward C.embedding).map u) ≫
      (originalPointStalkCoefficientComparison C E σ k M hM).hom =
    (originalPointStalkCoefficientComparison C E σ k N hN).hom ≫
      (ModuleCat.restrictScalars ρ).map
        ((moduleSpecΓFunctor (R := A)).map
          ((Scheme.Modules.pullback sA).map ((Scheme.Modules.pullback ι).map u))) := by
  apply (cancel_epi (originalPointAmbientStalkSectionsTensorIso C E σ k N hN).hom).1
  rw [← Category.assoc, ← originalPointAmbientStalkSectionsTensorIso_natural]
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  have ht := congrArg (fun v => v ((1 : A) ⊗ₜ[S₀,ψ] z))
    (originalPointCurveStalkSectionsTensorIso_natural C E σ k N M hN hM u)
  simpa only [Category.assoc, ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul,
    originalPointStalkCoefficientComparison_one_tmul, pointSectionMap,
    ModuleCat.ofHom_apply, Scheme.Modules.pushforward_map_app] using ht

/-- The exact B-linear original ideal/unit inclusion square, ready for the
actual P/Q augmentations of Data36. -/
theorem originalPointStalkCoefficientComparison_inclusion :
    (ambient36% originalPointStalkGeometricSectionMap) C E σ k
      ((Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion E.ι)) ≫
      (originalPointStalkCoefficientComparison C E σ k
        (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X)).hom =
    (originalPointStalkCoefficientComparison C E σ k
      (immersionIdealSheaf E.ι) E.cartier).hom ≫
      (ModuleCat.restrictScalars ρ).map
        ((moduleSpecΓFunctor (R := A)).map
          ((Scheme.Modules.pullback sA).map
            ((Scheme.Modules.pullback ι).map (immersionIdealInclusion E.ι)))) :=
  originalPointStalkCoefficientComparison_natural C E σ k
    (immersionIdealSheaf E.ι) (SheafOfModules.unit C.X.ringCatSheaf)
    E.cartier (locallyRankOne_unit C.X) (immersionIdealInclusion E.ι)

end ArithCoh.Faltings.RRPointOriginalApplication
