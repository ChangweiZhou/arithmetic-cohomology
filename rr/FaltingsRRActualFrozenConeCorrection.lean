import FaltingsRRPointOriginalData36
import FaltingsRRActualAmbientStalkCoefficientComparison
import FaltingsRRActualFrozenPointDifferential
import FaltingsRREquationResolutionScalarExtension
import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-! SOURCE ONLY / UNCOMPILED. The actual original localized P, Q, κ and H.
The primitive is the literal liftHomotopy component against the old equation
resolution, whose degree N term is zero. No trace value, local scalar, or
existence of a primitive is supplied as a premise. This file does not yet
identify the corrected cycle with the original sheaf quotient roof. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus ArithCoh.SerreLambda
open ArithCoh.Faltings.RRPointOriginalApplication
open CategoryTheory.Abelian HomologicalComplex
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

private theorem frozenCorrectionScalar_flat : (θ).Flat := by
  simpa only [actualRRFrozenPointChartStalkMap,correction36% originalPointStalkScalar,
    correction36% originalPointAmbientStalk,correction36% originalAmbientPoint,
    correction36% originalPoint,← actualRRFrozenOriginalPointIndex_point
      C hregular hdim w p hp j,Scheme.Hom.comp_apply] using
    (correction36% originalPointStalkScalar_flat) C E w.embedding j₀

private instance : PreservesFiniteLimits FS :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (frozenCorrectionScalar_flat C hregular hdim w p hp j)
private instance : (FS).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (ModuleCat.extendRestrictScalarsAdj θ)

/-- SAME source resolutions, localized along the actual ambient chart germ. -/
def actualRRFrozenCorrectionP := (FS).mapProjectiveResolution Pₐ
def actualRRFrozenCorrectionQ := (FS).mapProjectiveResolution Qₐ
local notation "P" => actualRRFrozenCorrectionP C hregular hdim w p hp j
local notation "Q" => actualRRFrozenCorrectionQ C hregular hdim w p hp j
local notation "M" => (FS).obj ((ModuleCat.extendScalars ι₀).obj (ModuleCat.of R₀ S₀))

private def frozenCorrectionUnitIso : M ≅ (ModuleCat.restrictScalars ρ).obj (ModuleCat.of A A) := by
  let e := (ModuleCat.extendScalarsComp ι₀ θ).symm.app (ModuleCat.of R₀ S₀)
  refine e ≪≫ ?_
  simpa only [correction36% originalPointCombinedStalkScalar,
    actualRRFrozenPointChartStalkMap,correction36% originalPointStalkScalar,
    correction36% originalPointAmbientStalk,correction36% originalAmbientPoint,
    correction36% originalPoint,← actualRRFrozenOriginalPointIndex_point
      C hregular hdim w p hp j,Scheme.Hom.comp_apply] using
    (originalPointAmbientCurveStalkTensorEquiv C E w.embedding j₀).toLinearEquiv.toModuleIso

private def frozenCorrectionOldQuotientIso :
    equationSyzygy f 0 ≅ (ModuleCat.restrictScalars ρ).obj (ModuleCat.of A A) := by
  let e₀ := Ideal.quotientEquivAlgOfEq B
    (actualRRFrozenOriginalStalkEquationsAt_ideal C hregular hdim w p hp j k hk)
  let e₁ : (B ⧸ RingHom.ker ρ) ≃ₐ[B] A :=
    AlgEquiv.ofRingEquiv (f := (ρ).quotientKerEquivOfSurjective
      ((iσ).stalkMap_surjective xj))
      (fun z => RingHom.quotientKerEquivOfSurjective_apply_mk _ z)
  exact (e₀.trans e₁).toLinearEquiv.toModuleIso

/-- The old regular-family receiver uses the original ordered atlas equations. -/
def actualRRFrozenCorrectionOldResolution :=
  equationChainProjectiveResolution f
    (actualRRFrozenOriginalStalkEquationsAt_regular C hregular hdim w p hp j k hk)
local notation "L" => actualRRFrozenCorrectionOldResolution C hregular hdim w p hp j k hk

private def frozenCorrectionCoefficientIso : M ≅ equationSyzygy f 0 :=
  frozenCorrectionUnitIso C hregular hdim w p hp j ≪≫
    (frozenCorrectionOldQuotientIso C hregular hdim w p hp j k hk).symm
local notation "e" => frozenCorrectionCoefficientIso C hregular hdim w p hp j k hk

private theorem frozenCorrectionPoint_regular :
    RegularEquationFamily C.dimension (θ ∘ fₐ) := by
  simpa only [actualRRFrozenPointChartStalkMap,correction36% originalPointStalkScalar,
    correction36% originalPointStalkLinearEquations,
    correction36% originalPointAmbientStalk,correction36% originalAmbientPoint,
    correction36% originalPoint,← actualRRFrozenOriginalPointIndex_point
      C hregular hdim w p hp j,Scheme.Hom.comp_apply] using
    (correction36% originalPointStalkLinearEquations_regular) C E w.embedding j₀

private def frozenCorrectionPointResolution :=
  equationChainProjectiveResolution (θ ∘ fₐ)
    (frozenCorrectionPoint_regular C hregular hdim w p hp j)
local notation "KP" => frozenCorrectionPointResolution C hregular hdim w p hp j

/-- The unchanged original point augmentation, including its canonical
scalar-extension quotient map. -/
private def frozenCorrectionPointAugmentation : M ⟶ equationSyzygy (θ ∘ fₐ) 0 :=
  (FS).map ((correction36% originalPointAffineAugmentationMap) C E w.embedding j₀) ≫
    (equationQuotientScalarIso θ fₐ).hom
local notation "β" => frozenCorrectionPointAugmentation C hregular hdim w p hp j

private def frozenCorrectionKappa : ProjectiveResolution.Hom P KP β where
  hom := ((FS).mapHomologicalComplex (ComplexShape.down ℕ)).map
      ((correction36% originalPointAffineKappaHom) C E w.embedding j₀).hom ≫
    (equationResolutionScalarHom θ (frozenCorrectionScalar_flat C hregular hdim w p hp j)
      fₐ ((correction36% originalPointAffineEquations_regular) C E w.embedding j₀)
      (frozenCorrectionPoint_regular C hregular hdim w p hp j)).hom
  hom_f_zero_comp_π_f_zero := by
    simp only [HomologicalComplex.comp_f,Category.assoc]
    rw [(equationResolutionScalarHom θ
      (frozenCorrectionScalar_flat C hregular hdim w p hp j) fₐ
      ((correction36% originalPointAffineEquations_regular) C E w.embedding j₀)
      (frozenCorrectionPoint_regular C hregular hdim w p hp j)).hom_f_zero_comp_π_f_zero]
    have h := congrArg (FS).map
      ((correction36% originalPointAffineKappaHom) C E w.embedding j₀).hom_f_zero_comp_π_f_zero
    simpa only [Functor.map_comp,Functor.mapProjectiveResolution,
      Functor.mapHomologicalComplex_map_f,Functor.mapHomologicalComplex_obj_X,
      frozenCorrectionPointAugmentation,Category.assoc] using
      congrArg (fun u => u ≫ (equationQuotientScalarIso θ fₐ).hom) h
local notation "κ" => frozenCorrectionKappa C hregular hdim w p hp j

/-- Both lifts have the SAME actual augmentation β. The intermediate arrow
(e).inv≫β is forced by β and the canonical coefficient iso; it does not fix
or choose a trace value. -/
private def frozenCorrectionFactoredKappa : (P).complex ⟶ (KP).complex :=
  ProjectiveResolution.lift (e).hom P L ≫ ProjectiveResolution.lift ((e).inv ≫ β) L KP

private theorem frozenCorrectionFactoredKappa_augmentation :
    frozenCorrectionFactoredKappa C hregular hdim w p hp j k hk ≫ (KP).π =
      (P).π ≫ (ChainComplex.single₀ (ModuleCat B)).map β := by
  rw [frozenCorrectionFactoredKappa,Category.assoc,ProjectiveResolution.lift_commutes,
    ← Category.assoc,ProjectiveResolution.lift_commutes,Category.assoc,
    ← Functor.map_comp]
  simp only [← Category.assoc,Iso.hom_inv_id,Category.id_comp]

private def frozenCorrectionHomotopy : Homotopy (κ).hom
    (frozenCorrectionFactoredKappa C hregular hdim w p hp j k hk) :=
  ProjectiveResolution.liftHomotopy β (κ).hom
    (frozenCorrectionFactoredKappa C hregular hdim w p hp j k hk)
    (κ).hom_comp_π
    (frozenCorrectionFactoredKappa_augmentation C hregular hdim w p hp j k hk)

private def frozenCorrectionTop : (KP).complex.X C.dimension ⟶ ModuleCat.of B B :=
  ModuleCat.ofHom
    (((-1 : B)^((correction36% originalPointLaurentTopExponent) C E w.embedding j₀)) •
      (equationTopHomEquiv B C.dimension).symm 1)

private theorem frozenCorrectionFactoredKappa_top :
    (frozenCorrectionFactoredKappa C hregular hdim w p hp j k hk).f C.dimension = 0 := by
  letI := equationTerm_subsingleton B C.codimension C.dimension
    (by have h := C.codimension_add_one; omega)
  apply ModuleCat.hom_ext
  ext x
  change (ProjectiveResolution.lift ((e).inv ≫ β) L KP).f C.dimension
    ((ProjectiveResolution.lift (e).hom P L).f C.dimension x) = 0
  rw [Subsingleton.elim ((ProjectiveResolution.lift (e).hom P L).f C.dimension x) 0,
    map_zero]

/-- The actual primitive used by the original local cone. Its only choice is
the existing augmentation-preserving resolution homotopy, not a scalar. -/
def actualRRFrozenCorrectionPrimitive :
    (P).complex.X C.codimension ⟶ ModuleCat.of B B :=
  (frozenCorrectionHomotopy C hregular hdim w p hp j k hk).hom
    C.codimension C.dimension ≫ frozenCorrectionTop C hregular hdim w p hp j

/-- The raw Hom equation has PLUS d_P^t u. In the total convention its
horizontal coefficient is minus one in degree c; that conversion is separate. -/
theorem actualRRFrozenCorrectionPrimitive_differential :
    (P).complex.d C.dimension C.codimension ≫
      actualRRFrozenCorrectionPrimitive C hregular hdim w p hp j k hk =
    (κ).hom.f C.dimension ≫ frozenCorrectionTop C hregular hdim w p hp j := by
  have h := (frozenCorrectionHomotopy C hregular hdim w p hp j k hk).comm C.dimension
  rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel C.dimension C.codimension by
      have h := C.codimension_add_one
      simp only [ComplexShape.down_Rel]
      omega),
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (C.dimension+1) C.dimension by simp),
    frozenCorrectionFactoredKappa_top] at h
  have ht : (KP).complex.d (C.dimension+1) C.dimension ≫
      frozenCorrectionTop C hregular hdim w p hp j = 0 :=
    equationChainProjectiveResolution_top_closed _ _ _
  have hh := congrArg (fun a => a ≫ frozenCorrectionTop C hregular hdim w p hp j) h
  simpa only [Preadditive.add_comp,Category.assoc,ht,Category.comp_zero,
    Category.zero_comp,add_zero,actualRRFrozenCorrectionPrimitive] using hh.symm


/-- The actual common-right map, not multiplication by a freshly chosen
local equation. Its augmentation square was already proved in Data36. -/
def actualRRFrozenCorrectionRight : (Q).complex ⟶ (P).complex :=
  ((FS).mapHomologicalComplex (ComplexShape.down ℕ)).map
    ((correction36% originalPointAffineRight) C E w.embedding j₀)
local notation "r" => actualRRFrozenCorrectionRight C hregular hdim w p hp j

private def frozenCorrectionEquationScalar :
    ((FS).mapProjectiveResolution Kₐ).complex ⟶ (KP).complex :=
  (equationResolutionScalarHom θ (frozenCorrectionScalar_flat C hregular hdim w p hp j)
    fₐ ((correction36% originalPointAffineEquations_regular) C E w.embedding j₀)
    (frozenCorrectionPoint_regular C hregular hdim w p hp j)).hom

/-- H is the SAME homogeneous comparison homotopy, after canonical tensor
of equation terms. Its top component is not chosen from an Ext class. -/
def actualRRFrozenCorrectionH (n : ℕ) : (Q).complex.X n ⟶ (KP).complex.X (n+1) :=
  (FS).map ((correction36% originalPointAffineH) C E w.embedding j₀ n) ≫
    (frozenCorrectionEquationScalar C hregular hdim w p hp j).f (n+1)

private theorem frozenCorrectionH_succ (n : ℕ) :
    actualRRFrozenCorrectionH C hregular hdim w p hp j (n+1) ≫
      (KP).complex.d (n+2) (n+1) =
    (r).f (n+1) ≫ (κ).hom.f (n+1) -
      (Q).complex.d (n+1) n ≫ actualRRFrozenCorrectionH C hregular hdim w p hp j n := by
  have h := congrArg (FS).map
    ((correction36% originalPointAffineH_succ) C E w.embedding j₀ n)
  rw [Functor.map_sub,Functor.map_comp,Functor.map_comp,Functor.map_comp] at h
  rw [actualRRFrozenCorrectionH,Category.assoc,
    ← (frozenCorrectionEquationScalar C hregular hdim w p hp j).comm]
  rw [← Category.assoc,h,Preadditive.sub_comp]
  rfl

private def frozenCorrectionTopAtSucc :
    (KP).complex.X (C.codimension+1) ⟶ ModuleCat.of B B :=
  eqToHom (congrArg (KP).complex.X C.codimension_add_one) ≫
    frozenCorrectionTop C hregular hdim w p hp j

/-- The raw top H functional and its mandatory original right-map correction. -/
def actualRRFrozenCorrectionCycle :
    (Q).complex.X C.codimension ⟶ ModuleCat.of B B :=
  actualRRFrozenCorrectionH C hregular hdim w p hp j C.codimension ≫
      frozenCorrectionTopAtSucc C hregular hdim w p hp j -
    (r).f C.codimension ≫ actualRRFrozenCorrectionPrimitive C hregular hdim w p hp j k hk

/-- Exact closedness of H_c^t y_N - r_c^t u. No primitive equation is an
argument: it is the output of the actual liftHomotopy above. -/
theorem actualRRFrozenCorrectionCycle_closed :
    (Q).complex.d (C.codimension+1) C.codimension ≫
      actualRRFrozenCorrectionCycle C hregular hdim w p hp j k hk = 0 := by
  have hH := congrArg (fun a => a ≫
      frozenCorrectionTopAtSucc C hregular hdim w p hp j)
    (frozenCorrectionH_succ C hregular hdim w p hp j C.codimension)
  have hzero : (KP).complex.d (C.codimension+2) (C.codimension+1) ≫
      frozenCorrectionTopAtSucc C hregular hdim w p hp j = 0 := by
    have h := equationChainProjectiveResolution_top_closed (θ ∘ fₐ)
      (frozenCorrectionPoint_regular C hregular hdim w p hp j)
      (frozenCorrectionTop C hregular hdim w p hp j).hom
    simpa only [frozenCorrectionTopAtSucc,C.codimension_add_one,eqToHom_refl,
      Category.id_comp] using h
  simp only [Preadditive.sub_comp,Category.assoc,hzero,Category.comp_zero] at hH
  have hu : (P).complex.d (C.codimension+1) C.codimension ≫
      actualRRFrozenCorrectionPrimitive C hregular hdim w p hp j k hk =
      (κ).hom.f (C.codimension+1) ≫ frozenCorrectionTopAtSucc C hregular hdim w p hp j := by
    simpa only [frozenCorrectionTopAtSucc,C.codimension_add_one,eqToHom_refl,
      Category.id_comp] using
      actualRRFrozenCorrectionPrimitive_differential C hregular hdim w p hp j k hk
  rw [actualRRFrozenCorrectionCycle,Preadditive.comp_sub]
  rw [← Category.assoc,(r).comm,Category.assoc,hu]
  exact (sub_eq_zero.mp hH.symm).symm |> sub_eq_zero.mpr

/-- The original Ext class represented by that actual common-resolution
cycle. This is not yet identified with its supported S6 section coordinate. -/
def actualRRFrozenCorrectionExtClass :=
  (Q).extMk (actualRRFrozenCorrectionCycle C hregular hdim w p hp j k hk)
    (C.codimension+1) rfl
    (actualRRFrozenCorrectionCycle_closed C hregular hdim w p hp j k hk)


local notation "Rₐ" => (correction36% originalPointAffineConeResolution) C E w.embedding j₀
/-- The original whole Cartier cone resolution, with no quotient replacement. -/
def actualRRFrozenCorrectionConeResolution := (FS).mapProjectiveResolution Rₐ
local notation "RC" => actualRRFrozenCorrectionConeResolution C hregular hdim w p hp j

private def frozenCorrectionAffineFirst : (n : ℕ) → (Rₐ).complex.X n ⟶ (Pₐ).complex.X n
  | 0 => 𝟙 _
  | n+1 => ModuleCat.ofHom (LinearMap.fst T _ _)
private def frozenCorrectionAffineSecond (n : ℕ) :
    (Rₐ).complex.X (n+1) ⟶ (Qₐ).complex.X n :=
  ModuleCat.ofHom (LinearMap.snd T _ _)

/-- Exact first projection, including the exceptional degree-zero term. -/
def actualRRFrozenCorrectionConeFirst (n : ℕ) : (RC).complex.X n ⟶ (P).complex.X n :=
  (FS).map (frozenCorrectionAffineFirst C hregular hdim w p hp j n)
/-- Exact shifted Q projection in the original P-first, Q-second order. -/
def actualRRFrozenCorrectionConeSecond (n : ℕ) : (RC).complex.X (n+1) ⟶ (Q).complex.X n :=
  (FS).map (frozenCorrectionAffineSecond C hregular hdim w p hp j n)
local notation "prP" => actualRRFrozenCorrectionConeFirst C hregular hdim w p hp j
local notation "prQ" => actualRRFrozenCorrectionConeSecond C hregular hdim w p hp j

private theorem frozenCorrectionCone_first_d (n : ℕ) :
    (RC).complex.d (n+1) n ≫ prP n =
      prP (n+1) ≫ (P).complex.d (n+1) n + prQ n ≫ (r).f n := by
  change (FS).map ((Rₐ).complex.d (n+1) n) ≫ (FS).map _ =
    (FS).map _ ≫ (FS).map _ + (FS).map _ ≫ (FS).map _
  rw [← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,← Functor.map_add]
  apply congrArg (FS).map
  apply ModuleCat.hom_ext
  ext x
  cases n <;> rfl

private def frozenCorrectionConeKappa (n : ℕ) : (RC).complex.X n ⟶ (KP).complex.X n :=
  (FS).map (((correction36% originalPointAffineConeKappaHom) C E w.embedding j₀).hom.f n) ≫
    (frozenCorrectionEquationScalar C hregular hdim w p hp j).f n

private theorem frozenCorrectionConeKappa_succ (n : ℕ) :
    frozenCorrectionConeKappa C hregular hdim w p hp j (n+1) =
      prP (n+1) ≫ (κ).hom.f (n+1) +
        prQ n ≫ actualRRFrozenCorrectionH C hregular hdim w p hp j n := by
  unfold frozenCorrectionConeKappa actualRRFrozenCorrectionH
  change (FS).map _ ≫ _ = (FS).map _ ≫ ((FS).map _ ≫ _) + (FS).map _ ≫ ((FS).map _ ≫ _)
  rw [← Category.assoc,← Category.assoc,← Functor.map_comp,← Functor.map_comp,
    ← Preadditive.add_comp,← Functor.map_add]
  congr 2
  apply ModuleCat.hom_ext
  ext x
  rfl

/-- The actual cone top functional, in the original c+1 index. -/
def actualRRFrozenCorrectionRawTop : (RC).complex.X (C.codimension+1) ⟶ ModuleCat.of B B :=
  frozenCorrectionConeKappa C hregular hdim w p hp j (C.codimension+1) ≫
    frozenCorrectionTopAtSucc C hregular hdim w p hp j

/-- The literal cochain whose coboundary is subtracted. It is zero on the
shifted Q summand, even in the c=0 case where that summand is absent. -/
def actualRRFrozenCorrectionConePrimitive : (RC).complex.X C.codimension ⟶ ModuleCat.of B B :=
  prP C.codimension ≫ actualRRFrozenCorrectionPrimitive C hregular hdim w p hp j k hk

/-- The mandatory TWO-summand quotient computation. The raw cone class is
cohomologous to its actual closed common cycle; the original r^t u term is
present and forced by the first projection of the cone differential. -/
theorem actualRRFrozenCorrectionRawTop_sub_boundary :
    actualRRFrozenCorrectionRawTop C hregular hdim w p hp j -
      (RC).complex.d (C.codimension+1) C.codimension ≫
        actualRRFrozenCorrectionConePrimitive C hregular hdim w p hp j k hk =
    prQ C.codimension ≫ actualRRFrozenCorrectionCycle C hregular hdim w p hp j k hk := by
  have hu : (P).complex.d (C.codimension+1) C.codimension ≫
      actualRRFrozenCorrectionPrimitive C hregular hdim w p hp j k hk =
      (κ).hom.f (C.codimension+1) ≫ frozenCorrectionTopAtSucc C hregular hdim w p hp j := by
    simpa only [frozenCorrectionTopAtSucc,C.codimension_add_one,eqToHom_refl,
      Category.id_comp] using
      actualRRFrozenCorrectionPrimitive_differential C hregular hdim w p hp j k hk
  rw [actualRRFrozenCorrectionRawTop,frozenCorrectionConeKappa_succ,
    Preadditive.add_comp,actualRRFrozenCorrectionConePrimitive,← Category.assoc,
    frozenCorrectionCone_first_d,Preadditive.add_comp,
    actualRRFrozenCorrectionCycle,Preadditive.comp_sub]
  simp only [Category.assoc,hu]
  abel

private theorem frozenCorrectionCone_second_d (n : ℕ) :
    (RC).complex.d (n+2) (n+1) ≫ prQ n =
      -(prQ (n+1) ≫ (Q).complex.d (n+1) n) := by
  change (FS).map _ ≫ (FS).map _ = -((FS).map _ ≫ (FS).map _)
  rw [← Functor.map_comp,← Functor.map_comp,← Functor.map_neg]
  apply congrArg (FS).map
  apply ModuleCat.hom_ext
  ext x
  rfl

private theorem frozenCorrectionCone_cycle_closed :
    (RC).complex.d (C.codimension+2) (C.codimension+1) ≫
      (prQ C.codimension ≫ actualRRFrozenCorrectionCycle C hregular hdim w p hp j k hk) = 0 := by
  rw [← Category.assoc,frozenCorrectionCone_second_d,Preadditive.neg_comp,
    Category.assoc,actualRRFrozenCorrectionCycle_closed,Category.comp_zero,neg_zero]

private theorem frozenCorrectionRawTop_closed :
    (RC).complex.d (C.codimension+2) (C.codimension+1) ≫
      actualRRFrozenCorrectionRawTop C hregular hdim w p hp j = 0 := by
  have h := actualRRFrozenCorrectionRawTop_sub_boundary C hregular hdim w p hp j k hk
  rw [sub_eq_iff_eq_add] at h
  rw [h,Preadditive.comp_add,frozenCorrectionCone_cycle_closed,
    ← Category.assoc,HomologicalComplex.d_comp_d,Category.zero_comp,add_zero]

/-- The actual equality in categorical Ext follows by the EXISTING extMk
coboundary criterion. No arbitrary quasi-isomorphism is used to normalize it. -/
theorem actualRRFrozenCorrectionRawTop_extMk :
    (RC).extMk (actualRRFrozenCorrectionRawTop C hregular hdim w p hp j)
      (C.codimension+2) (by omega)
      (frozenCorrectionRawTop_closed C hregular hdim w p hp j k hk) =
    (RC).extMk (prQ C.codimension ≫ actualRRFrozenCorrectionCycle C hregular hdim w p hp j k hk)
      (C.codimension+2) (by omega)
      (frozenCorrectionCone_cycle_closed C hregular hdim w p hp j k hk) := by
  apply sub_eq_zero.mp
  rw [ProjectiveResolution.sub_extMk]
  apply ((RC).extMk_eq_zero_iff _ _ _ _ C.codimension rfl).2
  refine ⟨actualRRFrozenCorrectionConePrimitive C hregular hdim w p hp j k hk,?_⟩
  have h := actualRRFrozenCorrectionRawTop_sub_boundary C hregular hdim w p hp j k hk
  exact sub_eq_iff_eq_add.mp h |> fun h => by rw [h]; abel

end ArithCoh.Faltings.RiemannRochConstruction
