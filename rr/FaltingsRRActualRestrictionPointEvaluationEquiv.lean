import FaltingsRRActualRestrictionGreenFrame
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! SOURCE-ONLY. The inverse of the already fixed original support evaluation.
The gluing body is the existing original disjoint-support gluing construction,
now applied to the actual arbitrary coefficient N instead of the Serre target.
No new split, fibre coordinate, metric, or comparison map is chosen. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.SerreLambda
open scoped Classical
local macro "restrictionSections%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ) (N : C.X.Modules)
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
attribute [local instance] instFieldPrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
  instFiniteDimensionalPrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
  instIsSeparablePrimeHorizontalGenericField_faltingsRRActualRestrictionGreenFrame
local notation "J" =>
  @primeHorizontalPointIndex K (primeHorizontalGenericField C E) _ _ _ σ.toAlgebra
local notation "Dσ" => arithmeticComplexSupport C σ E
local notation "iσ" => arithmeticComplexSupportInclusion C σ E
local notation "pσ" => primeHorizontalOriginalPoint C E σ
local notation "eσ" => primeHorizontalOriginalSupportSplit C E σ ≪≫
  primeHorizontalActualSupportIso C E σ
local notation "Wσ" => complexLine C σ N
local notation "Fσ" => (Scheme.Modules.pullback iσ).obj Wσ
local instance : Algebra ℂ Γ(Dσ, ⊤) := (arithmeticComplexSupportMap C σ E).sectionsAlgebra ⊤
local instance : Module ℂ Γ(Fσ, ⊤) := Module.compHom _ (algebraMap ℂ Γ(Dσ, ⊤))

private instance actualRRRestrictionSupportPoint_open (j : J) :
    IsOpenImmersion (actualRRRestrictionSupportPoint C E σ j) := by
  dsimp only [actualRRRestrictionSupportPoint]
  infer_instance
private abbrev actualRRRestrictionSupportOpen (j : J) : (Dσ).Opens :=
  actualRRRestrictionSupportPoint C E σ j ''ᵁ (⊤ : (Spec (CommRingCat.of ℂ)).Opens)

private theorem actualRRRestrictionSupportPoint_base (j : J) :
    actualRRRestrictionSupportPoint C E σ j ≫ arithmeticComplexSupportMap C σ E =
      𝟙 (Spec (CommRingCat.of ℂ)) := by
  rw [← arithmeticComplexSupportInclusion_map C σ E, ← Category.assoc]
  have h := primeHorizontalActualSupport_component C E σ j
  change actualRRRestrictionSupportPoint C E σ j ≫ iσ = (pσ j).val at h
  rw [h]
  exact (pσ j).property

/-- EXACT forward fibre comparison used in actualRRRestrictionPointEvaluation. -/
private def actualRRRestrictionSupportFibreIso (j : J) :
    (Scheme.Modules.pullback (actualRRRestrictionSupportPoint C E σ j)).obj Fσ ≅
      (Scheme.Modules.pullback (pσ j).val).obj Wσ :=
  (Scheme.Modules.pullbackComp (actualRRRestrictionSupportPoint C E σ j) iσ).app Wσ ≪≫
    (Scheme.Modules.pullbackCongr
      (actualRRRestrictionPointEvaluation._proof_5 C E σ j)).app Wσ

private def actualRRRestrictionSupportLocalSection (j : J)
    (v : GeometricComplexPointFibre Wσ (pσ j).val) :
    Γ(Fσ, actualRRRestrictionSupportOpen C E σ j) :=
  ((Scheme.Modules.restrictFunctorIsoPullback
    (actualRRRestrictionSupportPoint C E σ j)).inv.app Fσ).app ⊤
      ((actualRRRestrictionSupportFibreIso C E σ N j).inv.app ⊤ v)

private theorem actualRRRestrictionSupportLocalSection_injective (j : J) :
    Function.Injective (actualRRRestrictionSupportLocalSection C E σ N j) :=
  (ConcreteCategory.bijective_of_isIso
    (((Scheme.Modules.restrictFunctorIsoPullback
      (actualRRRestrictionSupportPoint C E σ j)).inv.app Fσ).app ⊤)).1.comp
    (ConcreteCategory.bijective_of_isIso
      ((actualRRRestrictionSupportFibreIso C E σ N j).inv.app ⊤)).1

private def actualRRRestrictionSectionsPointEvaluation (j : J) :
    Γ(Fσ, ⊤) →ₗ[ℂ] GeometricComplexPointFibre Wσ (pσ j).val where
  toFun s := ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (actualRRRestrictionSupportFibreIso C E σ N j)).hom
    (((Scheme.Modules.pullbackPushforwardAdjunction
        (actualRRRestrictionSupportPoint C E σ j)).unit.app Fσ).app ⊤ s)
  map_add' s t := by
    simp only [map_add]
  map_smul' c s := by
    let r := actualRRRestrictionSupportPoint C E σ j
    let u := (Scheme.Modules.pullbackPushforwardAdjunction r).unit.app Fσ
    have hc : r.appTop (algebraMap ℂ Γ(Dσ, ⊤) c) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c := by
      have hle : (arithmeticComplexSupportMap C σ E).appLE ⊤ ⊤ le_top =
          (arithmeticComplexSupportMap C σ E).appTop :=
        Scheme.Hom.appLE_eq_app (arithmeticComplexSupportMap C σ E) (U := ⊤)
      have halg : algebraMap ℂ Γ(Dσ, ⊤) c =
          baseHom (arithmeticComplexSupportMap C σ E) c := by
        change ((arithmeticComplexSupportMap C σ E).appLE ⊤ ⊤ le_top).hom
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) = _
        rw [hle]
        rfl
      have hcomp := congrArg (fun φ : ℂ →+* Γ(Spec (CommRingCat.of ℂ), ⊤) => φ c)
        (ArithCoh.ClosedImmersion.baseHom_comp r (arithmeticComplexSupportMap C σ E))
      rw [halg]
      refine hcomp.symm.trans ?_
      dsimp only
      rw [actualRRRestrictionSupportPoint_base C E σ j]
      rfl
    change ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        (actualRRRestrictionSupportFibreIso C E σ N j)).hom
      (u.app ⊤ ((algebraMap ℂ Γ(Dσ, ⊤) c) • s)) = _
    rw [Scheme.Modules.Hom.app_smul]
    change ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        (actualRRRestrictionSupportFibreIso C E σ N j)).hom
      ((r.appTop (algebraMap ℂ Γ(Dσ, ⊤) c)) •
        (show Γ((Scheme.Modules.pullback r).obj Fσ, ⊤) from u.app ⊤ s)) = _
    rw [hc]
    exact ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (actualRRRestrictionSupportFibreIso C E σ N j)).hom.hom.map_smul c (u.app ⊤ s)

/-- The adjunction unit is restriction after the ORIGINAL restriction/pullback
comparison. This is the exact normalization needed to reuse the gluing body. -/
private theorem actualRRRestrictionSupportLocalSection_evaluation
    (j : J) (s : Γ(Fσ, ⊤)) :
    actualRRRestrictionSupportLocalSection C E σ N j
        (actualRRRestrictionSectionsPointEvaluation C E σ N j s) =
      (Fσ).presheaf.map
        (homOfLE (show actualRRRestrictionSupportOpen C E σ j ≤ ⊤ from le_top)).op s := by
  let r := actualRRRestrictionSupportPoint C E σ j
  have hu := congrArg (fun f : Fσ ⟶ (Scheme.Modules.pushforward r).obj
      ((Scheme.Modules.pullback r).obj Fσ) => f.app ⊤ s)
    (Adjunction.unit_leftAdjointUniq_hom_app
      (Scheme.Modules.restrictAdjunction r)
      (Scheme.Modules.pullbackPushforwardAdjunction r) Fσ)
  have hunit : ((Scheme.Modules.restrictFunctorIsoPullback r).hom.app Fσ).app ⊤
      ((Fσ).presheaf.map (homOfLE (show actualRRRestrictionSupportOpen C E σ j ≤ ⊤
        from le_top)).op s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app Fσ).app ⊤ s) := by
    simpa only [Scheme.Modules.restrictFunctorIsoPullback,
      Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply,
      Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Hom.preimage_top] using hu
  simp only [actualRRRestrictionSupportLocalSection,
    actualRRRestrictionSectionsPointEvaluation, LinearMap.coe_mk, AddHom.coe_mk]
  change ((Scheme.Modules.restrictFunctorIsoPullback r).inv.app Fσ).app ⊤
      ((actualRRRestrictionSupportFibreIso C E σ N j).inv.app ⊤
        ((actualRRRestrictionSupportFibreIso C E σ N j).hom.app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app Fσ).app ⊤ s))) = _
  have hinv : ∀ y, (actualRRRestrictionSupportFibreIso C E σ N j).inv.app ⊤
      ((actualRRRestrictionSupportFibreIso C E σ N j).hom.app ⊤ y) = y := by
    intro y
    rw [← AddCommGrpCat.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
      Scheme.Modules.Hom.id_app, AddCommGrpCat.id_apply]
  rw [hinv, ← hunit]
  rw [← AddCommGrpCat.comp_apply, ← Scheme.Modules.Hom.comp_app,
    Iso.hom_inv_id_app, Scheme.Modules.Hom.id_app, AddCommGrpCat.id_apply]

private theorem actualRRRestrictionSupportOpen_cover :
    (⊤ : (Dσ).Opens) ≤ ⨆ j : J, actualRRRestrictionSupportOpen C E σ j := by
  intro z _
  obtain ⟨y, hy⟩ := (eσ).hom.homeomorph.surjective z
  obtain ⟨⟨j, u⟩, hu⟩ := (AlgebraicGeometry.sigmaMk
    (fun _ : J => Spec (CommRingCat.of ℂ))).surjective y
  apply TopologicalSpace.Opens.mem_iSup.mpr
  refine ⟨j, u, trivial, ?_⟩
  change (eσ).hom (Sigma.ι (fun _ : J => Spec (CommRingCat.of ℂ)) j u) = z
  rw [← AlgebraicGeometry.sigmaMk_mk, hu]
  exact hy

private theorem actualRRRestrictionSupportOpen_inf (j k : J) (hjk : j ≠ k) :
    actualRRRestrictionSupportOpen C E σ j ⊓ actualRRRestrictionSupportOpen C E σ k = ⊥ := by
  apply le_antisymm _ bot_le
  rintro z ⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩
  have h := (eσ).hom.homeomorph.injective (hu.trans hv.symm)
  have h' := (AlgebraicGeometry.sigmaι_eq_iff
    (fun _ : J => Spec (CommRingCat.of ℂ)) j k u v).mp h
  exact (hjk (congrArg Sigma.fst h')).elim

private theorem actualRRRestrictionSupportSections_glue
    (v : ∀ j : J, GeometricComplexPointFibre Wσ (pσ j).val) :
    ∃! s : Γ(Fσ, ⊤), ∀ j : J,
      (Fσ).presheaf.map
          (homOfLE (show actualRRRestrictionSupportOpen C E σ j ≤ ⊤ from le_top)).op s =
        actualRRRestrictionSupportLocalSection C E σ N j (v j) := by
  let U := actualRRRestrictionSupportOpen C E σ
  let sf := fun j => actualRRRestrictionSupportLocalSection C E σ N j (v j)
  have hcompat : TopCat.Presheaf.IsCompatible (modAb Fσ).1 U sf := by
    intro j k
    by_cases hjk : j = k
    · subst k
      rfl
    · apply (Fσ).isSheaf.section_ext
      intro z hz
      have hbot : U j ⊓ U k = ⊥ := actualRRRestrictionSupportOpen_inf C E σ j k hjk
      rw [hbot] at hz
      exact hz.elim
  exact TopCat.Sheaf.existsUnique_gluing' (modAb Fσ) U ⊤ (fun _ => homOfLE le_top)
    (actualRRRestrictionSupportOpen_cover C E σ) sf hcompat

/-- The underlying function of the sections evaluation. -/
private def actualRRRestrictionSectionsPointFun (j : J) (s : Γ(Fσ, ⊤)) :
    GeometricComplexPointFibre Wσ (pσ j).val :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (actualRRRestrictionSupportFibreIso C E σ N j)).hom
    (((Scheme.Modules.pullbackPushforwardAdjunction
        (actualRRRestrictionSupportPoint C E σ j)).unit.app Fσ).app ⊤ s)

private theorem actualRRRestrictionSectionsPointEvaluation_fun (j : J) (s : Γ(Fσ, ⊤)) :
    actualRRRestrictionSectionsPointEvaluation C E σ N j s =
      actualRRRestrictionSectionsPointFun C E σ N j s := rfl

/-- The literal readback of the fixed GreenFrame point evaluation through the
original section comparison; both sides use the same support-component proof. -/
private theorem actualRRRestrictionPointEvaluation_fun (j : J)
    (x : HR (baseHom (complexFibreMap C σ)) (restrictQuot iσ Wσ) 0) :
    actualRRRestrictionPointEvaluation C E σ N j x =
      actualRRRestrictionSectionsPointFun C E σ N j ((restrictionSections%) C σ E N x) := by
  unfold actualRRRestrictionPointEvaluation actualRRRestrictionSectionsPointFun
    actualRRRestrictionSupportFibreIso
  rfl

private theorem actualRRRestrictionPointEvaluation_sections (j : J)
    (x : HR (baseHom (complexFibreMap C σ)) (restrictQuot iσ Wσ) 0) :
    actualRRRestrictionPointEvaluation C E σ N j x =
      actualRRRestrictionSectionsPointEvaluation C E σ N j ((restrictionSections%) C σ E N x) := by
  rw [actualRRRestrictionSectionsPointEvaluation_fun]
  exact actualRRRestrictionPointEvaluation_fun C E σ N j x

/-- Total ORIGINAL evaluation on H0, not a replacement evaluation. -/
def actualRRRestrictionTotalEvaluation :
    HR (baseHom (complexFibreMap C σ)) (restrictQuot iσ Wσ) 0 →ₗ[ℂ]
      (∀ j : J, GeometricComplexPointFibre Wσ (pσ j).val) :=
  (LinearMap.pi (actualRRRestrictionSectionsPointEvaluation C E σ N)).comp
    ((restrictionSections%) C σ E N).toLinearMap

private theorem actualRRRestrictionTotalEvaluation_sections
    (x : HR (baseHom (complexFibreMap C σ)) (restrictQuot iσ Wσ) 0) (j : J) :
    actualRRRestrictionTotalEvaluation C E σ N x j =
      actualRRRestrictionSectionsPointEvaluation C E σ N j ((restrictionSections%) C σ E N x) := by
  unfold actualRRRestrictionTotalEvaluation
  rw [LinearMap.comp_apply, LinearMap.pi_apply]
  rfl

@[simp] theorem actualRRRestrictionTotalEvaluation_apply
    (x : HR (baseHom (complexFibreMap C σ)) (restrictQuot iσ Wσ) 0) (j : J) :
    actualRRRestrictionTotalEvaluation C E σ N x j =
      actualRRRestrictionPointEvaluation C E σ N j x := by
  rw [actualRRRestrictionPointEvaluation_sections, actualRRRestrictionTotalEvaluation_sections]

/-- The inverse is the ORIGINAL disjoint-component sheaf gluing. -/
def actualRRRestrictionPointEvaluationEquiv :
    HR (baseHom (complexFibreMap C σ)) (restrictQuot iσ Wσ) 0 ≃ₗ[ℂ]
      (∀ j : J, GeometricComplexPointFibre Wσ (pσ j).val) := by
  apply LinearEquiv.ofBijective (actualRRRestrictionTotalEvaluation C E σ N)
  constructor
  · intro x y hxy
    apply ((restrictionSections%) C σ E N).injective
    let v := actualRRRestrictionTotalEvaluation C E σ N x
    obtain ⟨s, hs, huniq⟩ := actualRRRestrictionSupportSections_glue C E σ N v
    have hx : ((restrictionSections%) C σ E N) x = s := by
      apply huniq
      intro j
      change _ = actualRRRestrictionSupportLocalSection C E σ N j
        (actualRRRestrictionTotalEvaluation C E σ N x j)
      rw [actualRRRestrictionTotalEvaluation_sections]
      exact (actualRRRestrictionSupportLocalSection_evaluation C E σ N j _).symm
    have hy : ((restrictionSections%) C σ E N) y = s := by
      apply huniq
      intro j
      rw [← actualRRRestrictionSupportLocalSection_evaluation C E σ N j]
      have hj := congrFun hxy.symm j
      rw [actualRRRestrictionTotalEvaluation_sections,
        actualRRRestrictionTotalEvaluation_sections] at hj
      change _ = actualRRRestrictionSupportLocalSection C E σ N j
        (actualRRRestrictionTotalEvaluation C E σ N x j)
      rw [actualRRRestrictionTotalEvaluation_sections]
      exact congrArg (actualRRRestrictionSupportLocalSection C E σ N j) hj
    exact hx.trans hy.symm
  · intro v
    obtain ⟨s, hs, _⟩ := actualRRRestrictionSupportSections_glue C E σ N v
    refine ⟨((restrictionSections%) C σ E N).symm s, ?_⟩
    funext j
    apply actualRRRestrictionSupportLocalSection_injective C E σ N j
    rw [actualRRRestrictionTotalEvaluation_sections, LinearEquiv.apply_symm_apply,
      actualRRRestrictionSupportLocalSection_evaluation]
    exact hs j

@[simp] theorem actualRRRestrictionPointEvaluationEquiv_apply
    (x : HR (baseHom (complexFibreMap C σ)) (restrictQuot iσ Wσ) 0) (j : J) :
    actualRRRestrictionPointEvaluationEquiv C E σ N x j =
      actualRRRestrictionPointEvaluation C E σ N j x := by
  unfold actualRRRestrictionPointEvaluationEquiv
  rw [LinearEquiv.ofBijective_apply, actualRRRestrictionTotalEvaluation_apply]
end ArithCoh.Faltings.RiemannRochConstruction
