import FaltingsRRResidueCanonicalNorm07

/-!
# Residue norm on `omegaAdj`: chart-independence, part VIII (common frame value)

For a principal refinement `(a, r)` of the chart `i` and a common affine open `W`
in its range, the Kähler image in `Ω[Γ(W)]` of the explicit frame differential
`frameDifferential` is the image of a common-receiver frame lift
(`kaehlerMap_frameDifferential_eq`). Since the frame lift on the common receiver is
unique (`commonFrameLift_unique`), two principal refinements with the same `(i, k)`
give the same value (`kaehlerMap_frameDifferential_indep`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Faltings.ResidueCanonicalNorm

section CommonKaehler

open ArithCoh.Archimedean.ComplexFibreExtendedConormal

variable {A R : CommRingCat.{0}} [Algebra ℂ A] [Algebra ℂ R] (F : A ⟶ R)
  (hF : ∀ c : ℂ, F (algebraMap ℂ A c) = algebraMap ℂ R c)

/-- The canonical map from the scalar extension of `Ω[A]` to `Ω[R]`. -/
def commonKaehlerMap :
    (ModuleCat.extendScalars F.hom).obj (ModuleCat.of A (KaehlerDifferential ℂ A)) →ₗ[R]
      KaehlerDifferential ℂ R := by
  letI : Algebra A R := F.hom.toAlgebra
  haveI : IsScalarTower ℂ A R := IsScalarTower.of_algebraMap_eq fun c => (hF c).symm
  exact (KaehlerDifferential.mapBaseChange ℂ A R).comp
    (LinearEquiv.refl R (R ⊗[A] KaehlerDifferential ℂ A)).toLinearMap

theorem commonKaehlerMap_one_tmul_D (x : A) :
    commonKaehlerMap F hF ((1 : R) ⊗ₜ[A, F.hom] KaehlerDifferential.D ℂ A x) =
      KaehlerDifferential.D ℂ R (F x) := by
  letI : Algebra A R := F.hom.toAlgebra
  haveI : IsScalarTower ℂ A R := IsScalarTower.of_algebraMap_eq fun c => (hF c).symm
  change KaehlerDifferential.mapBaseChange ℂ A R ((1 : R) ⊗ₜ[A] KaehlerDifferential.D ℂ A x) = _
  rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  rfl

end CommonKaehler

section Principal

open ArithCoh.Curves ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))
local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)
variable (a : chartRing C.toProjectiveFlatRelativeCurve σ i) (r : principalRing C σ i a)
local instance : Algebra ℂ (principalRing C σ i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _
local instance : Algebra ℂ (localizedRing C σ i a r) :=
  ((algebraMap (principalRing C σ i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C σ i a))).toAlgebra
variable (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) (hW : IsAffineOpen W)
variable (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
local instance : Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W

attribute [-instance] OreLocalization.instSMulOfIsScalarTower

/-- The common-open ring map of a principal refinement. -/
abbrev principalCommonMap :
    localizedRing C σ i a r ⟶ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W) :=
  commonRefinementRingMap (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)) W hW hRange

theorem principalComposite_scalar (c : ℂ) :
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)
        (algebraMap ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) c) =
      algebraMap ℂ (localizedRing C σ i a r) c := by
  let g := complexFibreMap C.toProjectiveFlatRelativeCurve σ
  let U := complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i
  have hδ : affineSectionScalarMap g U ≫
      (principalRestriction C σ i a ≫ localizationMap C σ i a r) =
      CommRingCat.ofHom (algebraMap ℂ (localizedRing C σ i a r)) := by
    rw [← Category.assoc]
    change (affineSectionScalarMap g U ≫
      affineSectionRestriction
        ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le a)) ≫
      localizationMap C σ i a r = _
    rw [affineSectionScalarMap_restrict]
    rfl
  exact congrArg (fun φ => φ.hom c) hδ

theorem principalCommon_scalar (c : ℂ) :
    ((principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
        principalCommonMap C σ i a r W hW hRange)
        (algebraMap ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) c) =
      algebraMap ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W) c := by
  have h2 := congrArg (fun φ => φ.hom c)
    (commonRefinementRingMap_scalar (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a ≫ localizationMap C σ i a r)) W hW hRange
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r))
  change principalCommonMap C σ i a r W hW hRange
    ((principalRestriction C σ i a ≫ localizationMap C σ i a r)
      (algebraMap ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) c)) = _
  rw [principalComposite_scalar]
  exact h2

/-- The Kähler map of a principal refinement to the common open. -/
abbrev principalKaehlerMap :=
  letI : Algebra (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
    (principalCommonMap C σ i a r W hW hRange).hom.toAlgebra
  letI : IsScalarTower ℂ (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
    commonRefinementScalarTower _ W hW hRange
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  KaehlerDifferential.map ℂ ℂ (localizedRing C σ i a r)
    Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W)

theorem principalKaehlerMap_smul (t : localizedRing C σ i a r)
    (m : KaehlerDifferential ℂ (localizedRing C σ i a r)) :
    principalKaehlerMap C σ i a r W hW hRange (t • m) =
      principalCommonMap C σ i a r W hW hRange t • principalKaehlerMap C σ i a r W hW hRange m := by
  letI : Algebra (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
    (principalCommonMap C σ i a r W hW hRange).hom.toAlgebra
  letI : IsScalarTower ℂ (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
    commonRefinementScalarTower _ W hW hRange
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  exact (KaehlerDifferential.map ℂ ℂ (localizedRing C σ i a r)
    Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W)).map_smul t m

theorem principalKaehlerMap_D (x : localizedRing C σ i a r) :
    principalKaehlerMap C σ i a r W hW hRange (KaehlerDifferential.D ℂ _ x) =
      KaehlerDifferential.D ℂ _ (principalCommonMap C σ i a r W hW hRange x) := by
  letI : Algebra (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
    (principalCommonMap C σ i a r W hW hRange).hom.toAlgebra
  letI : IsScalarTower ℂ (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
    commonRefinementScalarTower _ W hW hRange
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  exact KaehlerDifferential.map_D ℂ ℂ _ _ x

/-- The common Kähler map of the composite refinement. -/
abbrev principalCommonKaehlerMap :=
  commonKaehlerMap ((principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
    principalCommonMap C σ i a r W hW hRange) (principalCommon_scalar C σ i a r W hW hRange)

theorem principalReceiver_D (x : chartRing C.toProjectiveFlatRelativeCurve σ i) :
    principalKaehlerReceiverEquiv C σ i a r
      ((1 : localizedRing C σ i a r) ⊗ₜ[principalRing C σ i a, (localizationMap C σ i a r).hom]
        ((1 : principalRing C σ i a) ⊗ₜ[chartRing C.toProjectiveFlatRelativeCurve σ i,
          (principalRestriction C σ i a).hom] KaehlerDifferential.D ℂ _ x)) =
      KaehlerDifferential.D ℂ _ ((principalRestriction C σ i a ≫ localizationMap C σ i a r) x) := by
  letI : Algebra (chartRing C.toProjectiveFlatRelativeCurve σ i) (principalRing C σ i a) :=
    (principalRestriction C σ i a).hom.toAlgebra
  refine @BundledDoubleEtaleKaehler.bundledDoubleEtaleKaehlerEquiv_D
    (chartRing C.toProjectiveFlatRelativeCurve σ i)
    (principalRing C σ i a) (localizedRing C σ i a r)
    (principalRestriction C σ i a) (localizationMap C σ i a r) _ _ _ ?_ ?_ ?_ ?_ x

/-- Base case: the Kähler comparison on original exact differentials. -/
theorem kaehlerMap_receiver_D (x : chartRing C.toProjectiveFlatRelativeCurve σ i) :
    principalKaehlerMap C σ i a r W hW hRange (principalKaehlerReceiverEquiv C σ i a r
      ((1 : localizedRing C σ i a r) ⊗ₜ[principalRing C σ i a, (localizationMap C σ i a r).hom]
        ((1 : principalRing C σ i a) ⊗ₜ[chartRing C.toProjectiveFlatRelativeCurve σ i,
          (principalRestriction C σ i a).hom] KaehlerDifferential.D ℂ _ x))) =
    principalCommonKaehlerMap C σ i a r W hW hRange
      (nestedToCommon (principalRestriction C σ i a) (localizationMap C σ i a r)
        (principalCommonMap C σ i a r W hW hRange) _
        ((1 : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W)) ⊗ₜ[localizedRing C σ i a r,
          (principalCommonMap C σ i a r W hW hRange).hom]
          ((1 : localizedRing C σ i a r) ⊗ₜ[principalRing C σ i a, (localizationMap C σ i a r).hom]
            ((1 : principalRing C σ i a) ⊗ₜ[chartRing C.toProjectiveFlatRelativeCurve σ i,
              (principalRestriction C σ i a).hom] KaehlerDifferential.D ℂ _ x)))) := by
  rw [principalReceiver_D, principalKaehlerMap_D]
  erw [← ModuleCat.extendScalarsComp_hom_app_one_tmul (principalRestriction C σ i a).hom
    (localizationMap C σ i a r).hom (ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
      (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))
    (KaehlerDifferential.D ℂ _ x)]
  erw [nestedToCommon_one_tmul_one_tmul]
  rw [commonKaehlerMap_one_tmul_D]
  rfl

theorem receiverKaehler_smul (t : localizedRing C σ i a r)
    (z : nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)) :
    principalKaehlerMap C σ i a r W hW hRange (principalKaehlerReceiverEquiv C σ i a r (t • z)) =
      principalCommonMap C σ i a r W hW hRange t •
        principalKaehlerMap C σ i a r W hW hRange (principalKaehlerReceiverEquiv C σ i a r z) := by
  rw [LinearEquiv.map_smul, principalKaehlerMap_smul]

theorem commonKaehler_smul (t : localizedRing C σ i a r)
    (z : nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)) :
    principalCommonKaehlerMap C σ i a r W hW hRange
      (nestedToCommon (principalRestriction C σ i a) (localizationMap C σ i a r)
        (principalCommonMap C σ i a r W hW hRange) _
        ((1 : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W)) ⊗ₜ[localizedRing C σ i a r,
          (principalCommonMap C σ i a r W hW hRange).hom] (t • z))) =
    principalCommonMap C σ i a r W hW hRange t •
      principalCommonKaehlerMap C σ i a r W hW hRange
      (nestedToCommon (principalRestriction C σ i a) (localizationMap C σ i a r)
        (principalCommonMap C σ i a r W hW hRange) _
        ((1 : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W)) ⊗ₜ[localizedRing C σ i a r,
          (principalCommonMap C σ i a r W hW hRange).hom] z)) := by
  erw [extendScalars_one_tmul_smul (principalCommonMap C σ i a r W hW hRange) t z]
  rw [map_smul, map_smul]

/-- **Kähler comparison.** The Kähler image on the common open of the receiver value of a
nested differential is its common-receiver image. -/
theorem kaehlerMap_receiver
    (z : nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)) :
    principalKaehlerMap C σ i a r W hW hRange (principalKaehlerReceiverEquiv C σ i a r z) =
    principalCommonKaehlerMap C σ i a r W hW hRange
      (nestedToCommon (principalRestriction C σ i a) (localizationMap C σ i a r)
        (principalCommonMap C σ i a r W hW hRange) _
        ((1 : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W)) ⊗ₜ[localizedRing C σ i a r,
          (principalCommonMap C σ i a r W hW hRange).hom] z)) := by
  -- level 1: original differentials
  have L1 : ∀ ω : KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i),
      principalKaehlerMap C σ i a r W hW hRange (principalKaehlerReceiverEquiv C σ i a r
        ((1 : localizedRing C σ i a r) ⊗ₜ[principalRing C σ i a, (localizationMap C σ i a r).hom]
          ((1 : principalRing C σ i a) ⊗ₜ[chartRing C.toProjectiveFlatRelativeCurve σ i,
            (principalRestriction C σ i a).hom] ω))) =
      principalCommonKaehlerMap C σ i a r W hW hRange
        (nestedToCommon (principalRestriction C σ i a) (localizationMap C σ i a r)
          (principalCommonMap C σ i a r W hW hRange) _
          ((1 : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W)) ⊗ₜ[localizedRing C σ i a r,
            (principalCommonMap C σ i a r W hW hRange).hom]
            ((1 : localizedRing C σ i a r) ⊗ₜ[principalRing C σ i a, (localizationMap C σ i a r).hom]
              ((1 : principalRing C σ i a) ⊗ₜ[chartRing C.toProjectiveFlatRelativeCurve σ i,
                (principalRestriction C σ i a).hom] ω)))) := by
    intro ω
    have hmem : ω ∈ Submodule.span (chartRing C.toProjectiveFlatRelativeCurve σ i)
        (Set.range (KaehlerDifferential.D ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      exact kaehlerMap_receiver_D C σ i a r W hW hRange u
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y _ _ hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | smul c x _ hx =>
      erw [extendScalars_one_tmul_smul (M := ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
          (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))
          (principalRestriction C σ i a) c x,
        extendScalars_one_tmul_smul (M := (ModuleCat.extendScalars (principalRestriction C σ i a).hom).obj
          (ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
          (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i))))
          (localizationMap C σ i a r)]
      rw [receiverKaehler_smul, commonKaehler_smul, hx]
  -- level 2
  have L2 : ∀ w : (ModuleCat.extendScalars (principalRestriction C σ i a).hom).obj
      (ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
        (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i))),
      principalKaehlerMap C σ i a r W hW hRange (principalKaehlerReceiverEquiv C σ i a r
        ((1 : localizedRing C σ i a r) ⊗ₜ[principalRing C σ i a, (localizationMap C σ i a r).hom]
          w)) =
      principalCommonKaehlerMap C σ i a r W hW hRange
        (nestedToCommon (principalRestriction C σ i a) (localizationMap C σ i a r)
          (principalCommonMap C σ i a r W hW hRange) _
          ((1 : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W)) ⊗ₜ[localizedRing C σ i a r,
            (principalCommonMap C σ i a r W hW hRange).hom]
            ((1 : localizedRing C σ i a r) ⊗ₜ[principalRing C σ i a, (localizationMap C σ i a r).hom]
              w))) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul s ω =>
      have h1 := ModuleCat.ExtendScalars.smul_tmul (f := (principalRestriction C σ i a).hom)
        (M := ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
          (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i))) s 1 ω
      rw [mul_one] at h1
      rw [← h1]
      erw [extendScalars_one_tmul_smul (localizationMap C σ i a r)]
      rw [receiverKaehler_smul, commonKaehler_smul, L1]
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | tmul t w =>
    have h1 := ModuleCat.ExtendScalars.smul_tmul (f := (localizationMap C σ i a r).hom)
      (M := (ModuleCat.extendScalars (principalRestriction C σ i a).hom).obj
        (ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
          (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))) t 1 w
    rw [mul_one] at h1
    rw [← h1, receiverKaehler_smul, commonKaehler_smul, L2]

end Principal

end ArithCoh.Faltings.ResidueCanonicalNorm
