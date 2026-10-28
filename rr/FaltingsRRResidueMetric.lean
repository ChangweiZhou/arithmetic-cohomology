import FaltingsRRResidueCanonicalNorm04
import FaltingsRRActualGreenAdjunctionRefinement

/-!
# The residue metric on the complex point fibres of `omegaAdj` (chosen chart)

* `ActualRRResidueChart C σ hSmooth p`: refined adjunction chart data at `p`, i.e.
  exactly the binders of the former `actualRRCanonicalDivisorPresentationAt` with the
  common open `W = basicOpen t` principal in the chosen analytic chart at `p`.
  Every complex point admits one (`actualRRResidueChart_nonempty`, from the built
  `actualRRGreenGerm_originalAdjunctionRefinement` with `V = ⊤`).
* `actualRRResidueChosenChart`: `Classical.choice` of such data.
* On ANY chart, the chart functional on the point fibre is `ℂ`-linear
  (`actualRRResidueCanonicalChartFunctional_smul`), sends the fibre value of
  `Φ⁻¹(dz)` to `1`, and is injective (the fibre is spanned by one vector).
* `actualRRResidueCanonicalPointNorm`: the residue norm at the chosen chart;
  characterization at the chosen chart (`…_chart`), homogeneity (`…_smul`),
  positivity on nonzero vectors (`…_pos`), and the bijective coordinate
  `actualRRResidueCanonicalCoordinate`.

Chart independence is NOT asserted here.
-/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.RelativeCanonical
open scoped TensorProduct ChangeOfRings

local macro "rrSections%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Archimedean.CommonRefinedAdjunctionSections
    (`ArithCoh.Archimedean.CommonRefinedAdjunctionSections ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.ResidueCanonicalNorm

section GenericLinear

variable {X : Scheme.{0}} (L : X.Modules) (W : X.Opens) (hW : IsAffineOpen W)
  (Q : ModuleCat.{0} Γ(X, W)) (e : (L.restrict W.ι).restrict hW.isoSpec.inv ≅ tilde Q)
  (ψ : Γ(X, W) ⟶ CommRingCat.of ℂ) (x : Spec (CommRingCat.of ℂ) ⟶ X)
  (hx : Spec.map ψ ≫ hW.fromSpec = x)

local notation "ΓC" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)

/-- The point fibre readback as a composite of `ℂ`-linear maps. -/
def pointFibreReadbackLinear :
    GeometricComplexPointFibre L x →ₗ[ℂ] (ModuleCat.extendScalars ψ.hom).obj Q :=
  (tilde.isoTop ((ModuleCat.extendScalars ψ.hom).obj Q)).inv.hom ∘ₗ
    ((ΓC).map ((affineTildePullbackIso ψ).hom.app Q)).hom ∘ₗ
    ((ΓC).map ((Scheme.Modules.pullback (Spec.map ψ)).map e.hom)).hom ∘ₗ
    ((ΓC).map ((Scheme.Modules.pullback (Spec.map ψ)).map
      ((Scheme.Modules.restrictFunctorComp hW.isoSpec.inv W.ι).hom.app L))).hom ∘ₗ
    ((ΓC).map ((Scheme.Modules.pullback (Spec.map ψ)).map
      ((Scheme.Modules.restrictFunctorIsoPullback hW.fromSpec).inv.app L))).hom ∘ₗ
    ((ΓC).map ((Scheme.Modules.pullbackComp (Spec.map ψ) hW.fromSpec).inv.app L)).hom ∘ₗ
    ((ΓC).map ((Scheme.Modules.pullbackCongr hx.symm).hom.app L)).hom

theorem specC_map_apply {M N : (Spec (CommRingCat.of ℂ)).Modules} (f : M ⟶ N)
    (v : (ΓC).obj M) : ((ΓC).map f).hom v = f.app ⊤ v := rfl

theorem pointFibreReadback_eq_linear (v : GeometricComplexPointFibre L x) :
    pointFibreReadback L W hW Q e ψ x hx v = pointFibreReadbackLinear L W hW Q e ψ x hx v := by
  simp only [pointFibreReadbackLinear, LinearMap.comp_apply, specC_map_apply]
  rfl

/-- The point fibre readback is `ℂ`-linear. -/
theorem pointFibreReadback_smul (c : ℂ) (v : GeometricComplexPointFibre L x) :
    pointFibreReadback L W hW Q e ψ x hx (c • v) =
      c • pointFibreReadback L W hW Q e ψ x hx v := by
  rw [pointFibreReadback_eq_linear, pointFibreReadback_eq_linear, map_smul]

theorem pointFibreReadback_zero :
    pointFibreReadback L W hW Q e ψ x hx 0 = 0 := by
  have h := pointFibreReadback_smul L W hW Q e ψ x hx 0 0
  rw [zero_smul, zero_smul] at h
  exact h

theorem extendScalars_one_tmul_smul (g : Γ(X, W)) (y : Q) :
    ((1 : ℂ) ⊗ₜ[Γ(X, W), ψ.hom] (g • y) : (ModuleCat.extendScalars ψ.hom).obj Q) =
      ψ.hom g • ((1 : ℂ) ⊗ₜ[Γ(X, W), ψ.hom] y : (ModuleCat.extendScalars ψ.hom).obj Q) := by
  rw [ModuleCat.ExtendScalars.smul_tmul, ← TensorProduct.smul_tmul]
  congr 1

end GenericLinear

section GenericSpan

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : ModuleCat.{0} R)
  (b : Module.Basis (Fin 1) R M)

/-- A scalar extension of a rank-one free module is spanned by `1 ⊗ b 0`. -/
theorem extendScalars_span_basis (z : (ModuleCat.extendScalars f).obj M) :
    ∃ s : S, z = s • ((1 : S) ⊗ₜ[R, f] (b 0) : (ModuleCat.extendScalars f).obj M) := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, (zero_smul S _).symm⟩
  | add z z' hz hz' =>
    obtain ⟨s, rfl⟩ := hz
    obtain ⟨s', rfl⟩ := hz'
    exact ⟨s + s', (add_smul s s' _).symm⟩
  | tmul c m =>
    refine ⟨@HMul.hMul S S S instHMul c (f (b.repr m 0)), ?_⟩
    have hm : m = b.repr m 0 • b 0 := by
      conv_lhs => rw [← b.sum_repr m]
      simp only [Fin.sum_univ_one]
    rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
    conv_lhs => rw [hm]
    rw [← TensorProduct.smul_tmul]
    congr 1
    exact mul_comm (f (b.repr m 0)) c

end GenericSpan

section Chart

open ArithCoh.Curves ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

/-- Refined adjunction chart data at the complex point `p`: the binders of the local
canonical presentation, with the common open `W = basicOpen t` principal in the
chosen analytic chart at `p`. -/
structure ActualRRResidueChart where
  i : Fin (C.dimension + 1)
  a : chartRing C.toProjectiveFlatRelativeCurve σ i
  r : principalRing C σ i a
  k : C.regularImmersion.ι
  b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme
  h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι
  q : Module.Basis (Fin 1) (localizedRing C σ i a r)
    (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r))
  t : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p
  hRange : (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen t ≤
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange
  x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve σ
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen t)
  hzero : (0 : ℂ) ∈ (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen t)
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le t) t rfl x0).target
  hp : Set.range p.val ⊆
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen t :
      Set (complexFibre C.toProjectiveFlatRelativeCurve σ))

/-- **Existence of chart data at every complex point.** -/
theorem actualRRResidueChart_nonempty : Nonempty (ActualRRResidueChart C σ hSmooth p) := by
  obtain ⟨i, a, r, k, b, h, q, t, hRange, _hV, x0, _hx0, hzero, hp⟩ :=
    ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenGerm_originalAdjunctionRefinement
      C σ hSmooth p ⊤ trivial
  exact ⟨⟨i, a, r, k, b, h, q, t, hRange, x0, hzero, hp⟩⟩

/-- The chosen refined adjunction chart at `p`. -/
def actualRRResidueChosenChart : ActualRRResidueChart C σ hSmooth p :=
  Classical.choice (actualRRResidueChart_nonempty C σ hSmooth p)

end Chart

section ChartLinear

open ArithCoh.Curves ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (w : InfinitePlace K)
local instance : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (i : Fin (C.dimension + 1))
local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve w.embedding i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve w.embedding i)
variable (a : chartRing C.toProjectiveFlatRelativeCurve w.embedding i)
local instance : Algebra ℂ (principalRing C w.embedding i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding) _
variable (r : principalRing C w.embedding i a)
local instance : Algebra ℂ (localizedRing C w.embedding i a r) :=
  ((algebraMap (principalRing C w.embedding i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C w.embedding i a))).toAlgebra
variable
  (k : C.regularImmersion.ι)
  (b : Spec (localizedRing C w.embedding i a r) ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
      (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve w.embedding = b ≫ (conormalCover C k).ι)
  (q : Module.Basis (Fin 1) (localizedRing C w.embedding i a r)
    (nestedKaehlerModule C w.embedding i (principalRestriction C w.embedding i a)
      (localizationMap C w.embedding i a r)))
  (W : (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).Opens) (hW : IsAffineOpen W)
  (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
local instance : Algebra ℂ (ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve w.embedding W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding) W
variable
  (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)
  (j : W ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).affineOpen)
  (t : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve w.embedding hSmooth p)
  (hPrincipal : W = (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).basicOpen t)
  (x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve w.embedding W)
  (hzero : (0 : ℂ) ∈
    (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p W j t hPrincipal x0).target)

/-- The chart functional is `ℂ`-linear on the point fibre. -/
theorem actualRRResidueCanonicalChartFunctional_smul (c : ℂ)
    (v : GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1) :
    actualRRResidueCanonicalChartFunctional C hSmooth w i a r k b h q W hW hRange p j t hPrincipal
        x0 hzero (c • v) =
      c * actualRRResidueCanonicalChartFunctional C hSmooth w i a r k b h q W hW hRange p j t
        hPrincipal x0 hzero v := by
  unfold actualRRResidueCanonicalChartFunctional
  rw [pointFibreReadback_smul]
  exact (ModuleCat.Hom.hom _).map_smul c _

/-- Readback of the fibre value of an actual section through the chart. -/
theorem chart_readback_section
    (hp : Set.range p.1 ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding)))
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W)) :
    pointFibreReadback (complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C))
      W hW _
      ((rrSections% sectionRestrictionIso)
        (complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C))
        (refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
          (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r))
        (principalDifferentialModule C w.embedding i a r)
        (originalPrincipalAdjunctionIso C w.embedding i a r k b h hSmooth q) W hW
        (commonRefinementRingMap _ W hW hRange) (commonRefinementRingMap_spec_comp _ W hW hRange))
      (chartPointHom C hSmooth w W hW p j t hPrincipal x0) p.1
      (chartPointHom_spec C hSmooth w W hW p j t hPrincipal x0 hzero)
      (geometricComplexPointSection _ p.1 W hp s) =
    ((1 : ℂ) ⊗ₜ[Γ(complexFibre C.toProjectiveFlatRelativeCurve w.embedding, W),
        (chartPointHom C hSmooth w W hW p j t hPrincipal x0).hom]
      ((chartExtensionIso C hSmooth w i a r k b h q W hW hRange).hom s) :
      (ModuleCat.extendScalars (chartPointHom C hSmooth w W hW p j t hPrincipal x0).hom).obj
        ((ModuleCat.extendScalars (commonRefinementRingMap _ W hW hRange).hom).obj
          (principalDifferentialModule C w.embedding i a r))) := by
  change pointFibreReadback _ W hW _ _ _ p.1 _
    (ArithCoh.Archimedean.H1BaseChange.unitTop p.1 _ W _ s) = _
  rw [pointFibreReadback_unitTop, ← sectionExtensionIso_hom_eq]

/-- The canonical spanning section of the chart: the frame transported from the
rank-one basis of the principal differentials. -/
def chartSpanSection : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W) :=
  (chartExtensionIso C hSmooth w i a r k b h q W hW hRange).inv
    ((1 : Γ(complexFibre C.toProjectiveFlatRelativeCurve w.embedding, W)) ⊗ₜ[
        localizedRing C w.embedding i a r, (commonRefinementRingMap _ W hW hRange).hom]
      ((q.map (principalKaehlerReceiverEquiv C w.embedding i a r)) 0))

/-- Every section over the chart open is a multiple of the spanning section. -/
theorem chart_section_span
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W)) :
    ∃ g : Γ(complexFibre C.toProjectiveFlatRelativeCurve w.embedding, W),
      s = g • chartSpanSection C hSmooth w i a r k b h q W hW hRange := by
  obtain ⟨g, hg⟩ := extendScalars_span_basis (commonRefinementRingMap _ W hW hRange).hom
    (principalDifferentialModule C w.embedding i a r)
    (q.map (principalKaehlerReceiverEquiv C w.embedding i a r))
    ((chartExtensionIso C hSmooth w i a r k b h q W hW hRange).hom s)
  refine ⟨g, ?_⟩
  have h1 := congrArg (chartExtensionIso C hSmooth w i a r k b h q W hW hRange).inv.hom hg
  rw [map_smul] at h1
  have h2 : (chartExtensionIso C hSmooth w i a r k b h q W hW hRange).inv.hom
      ((chartExtensionIso C hSmooth w i a r k b h q W hW hRange).hom.hom s) = s :=
    congrArg (fun φ => φ.hom s) (chartExtensionIso C hSmooth w i a r k b h q W hW hRange).hom_inv_id
  rw [h2] at h1
  exact h1

include i a r k b h q hRange hzero in
/-- Fibre values are semilinear over evaluation at `p`. -/
theorem chart_fibre_smul
    (hp : Set.range p.1 ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding)))
    (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve w.embedding, W))
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W)) :
    geometricComplexPointSection _ p.1 W hp (g • s) =
      (chartPointHom C hSmooth w W hW p j t hPrincipal x0).hom g •
        geometricComplexPointSection _ p.1 W hp s := by
  apply pointFibreReadback_injective _ W hW _ _ _ p.1
    (chartPointHom_spec C hSmooth w W hW p j t hPrincipal x0 hzero)
  rw [pointFibreReadback_smul,
    chart_readback_section C hSmooth w i a r k b h q W hW hRange p j t hPrincipal x0 hzero hp,
    chart_readback_section C hSmooth w i a r k b h q W hW hRange p j t hPrincipal x0 hzero hp,
    map_smul, extendScalars_one_tmul_smul]

/-- The chart functional takes the value `1` on the fibre value of `Φ⁻¹(dz)`. -/
theorem chartFunctional_coordinate
    (hp : Set.range p.1 ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding))) :
    actualRRResidueCanonicalChartFunctional C hSmooth w i a r k b h q W hW hRange p j t hPrincipal
        x0 hzero (geometricComplexPointSection _ p.1 W hp
          ((actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth q W hW hRange).symm
            (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve
              w.embedding W) (affineSectionRestriction j
                (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).coordinate)))) =
      1 := by
  rw [actualRRResidueCanonicalChartFunctional_section, LinearEquiv.apply_symm_apply]
  exact complexFibrePrincipalChartKaehlerEvaluation_coordinate C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth p W j t hPrincipal x0 0 hzero

/-- The chart functional is injective on the point fibre. -/
theorem actualRRResidueCanonicalChartFunctional_injective
    (hp : Set.range p.1 ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding))) :
    Function.Injective (actualRRResidueCanonicalChartFunctional C hSmooth w i a r k b h q W hW
      hRange p j t hPrincipal x0 hzero) := by
  let F := actualRRResidueCanonicalChartFunctional C hSmooth w i a r k b h q W hW
      hRange p j t hPrincipal x0 hzero
  let ev := (chartPointHom C hSmooth w W hW p j t hPrincipal x0).hom
  let u := geometricComplexPointSection _ p.1 W hp (chartSpanSection C hSmooth w i a r k b h q W hW hRange)
  have hspan : ∀ v, ∃ c : ℂ, v = c • u := by
    intro v
    obtain ⟨s, rfl⟩ := geometricComplexPointSection_surjective C hSmooth w i a r k b h q hW hRange
      p j t hPrincipal x0 hzero hp v
    obtain ⟨g, rfl⟩ := chart_section_span C hSmooth w i a r k b h q W hW hRange s
    exact ⟨ev g, chart_fibre_smul C hSmooth w i a r k b h q W hW hRange p j t hPrincipal x0 hzero hp g _⟩
  have hu : F u ≠ 0 := by
    obtain ⟨c, hc⟩ := hspan (geometricComplexPointSection _ p.1 W hp
          ((actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth q W hW hRange).symm
            (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve
              w.embedding W) (affineSectionRestriction j
                (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).coordinate))))
    have h1 := chartFunctional_coordinate C hSmooth w i a r k b h q W hW hRange p j t hPrincipal x0
      hzero hp
    rw [hc, actualRRResidueCanonicalChartFunctional_smul] at h1
    intro h0
    change c * F u = 1 at h1
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  intro v v' hvv
  obtain ⟨c, rfl⟩ := hspan v
  obtain ⟨c', rfl⟩ := hspan v'
  rw [actualRRResidueCanonicalChartFunctional_smul, actualRRResidueCanonicalChartFunctional_smul]
    at hvv
  rw [mul_right_cancel₀ hu hvv]

/-- The chart functional is surjective onto `ℂ`. -/
theorem actualRRResidueCanonicalChartFunctional_surjective
    (hp : Set.range p.1 ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding))) :
    Function.Surjective (actualRRResidueCanonicalChartFunctional C hSmooth w i a r k b h q W hW
      hRange p j t hPrincipal x0 hzero) := by
  intro z
  refine ⟨z • geometricComplexPointSection _ p.1 W hp
          ((actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth q W hW hRange).symm
            (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve
              w.embedding W) (affineSectionRestriction j
                (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).coordinate))), ?_⟩
  rw [actualRRResidueCanonicalChartFunctional_smul,
    chartFunctional_coordinate C hSmooth w i a r k b h q W hW hRange p j t hPrincipal x0 hzero hp,
    mul_one]

/-- The chart functional as a `ℂ`-linear coordinate of the point fibre. -/
def actualRRResidueCanonicalChartCoordinate
    (hp : Set.range p.1 ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding))) :
    GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1 ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective
    { toFun := actualRRResidueCanonicalChartFunctional C hSmooth w i a r k b h q W hW
        hRange p j t hPrincipal x0 hzero
      map_add' := actualRRResidueCanonicalChartFunctional_add C hSmooth w i a r k b h q W hW
        hRange p j t hPrincipal x0 hzero
      map_smul' := actualRRResidueCanonicalChartFunctional_smul C hSmooth w i a r k b h q W hW
        hRange p j t hPrincipal x0 hzero }
    ⟨actualRRResidueCanonicalChartFunctional_injective C hSmooth w i a r k b h q W hW hRange p j t
        hPrincipal x0 hzero hp,
      actualRRResidueCanonicalChartFunctional_surjective C hSmooth w i a r k b h q W hW hRange p j t
        hPrincipal x0 hzero hp⟩

end ChartLinear

section PointNorm

open ArithCoh.Curves ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (w : InfinitePlace K)
local instance : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)

local notation "cp" => actualRRResidueChosenChart C w.embedding hSmooth p
local notation "Wc" => (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).basicOpen (cp).t
local notation "hWc" =>
  (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).isAffineOpen.basicOpen
    (cp).t
local notation "jc" => (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).basicOpen_le (cp).t

/-- The `ℂ`-linear residue coordinate of the point fibre of `omegaAdj` at `p`,
computed in the chosen chart (a linear equivalence onto `ℂ`). -/
def actualRRResidueCanonicalCoordinate :
    GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1 ≃ₗ[ℂ] ℂ :=
  actualRRResidueCanonicalChartCoordinate C hSmooth w (cp).i (cp).a (cp).r (cp).k (cp).b (cp).h
    (cp).q (Wc) (hWc) (cp).hRange p (jc) (cp).t rfl (cp).x0 (cp).hzero (cp).hp

/-- The residue weight `exp (originalGreenCanonicalResidueLog p)`; the norm is the
coordinate divided by this weight. -/
def actualRRResidueCanonicalWeight : ℝ :=
  Real.exp (ArithCoh.Faltings.Calculus.originalGreenCanonicalResidueLog
    C.toProjectiveFlatRelativeCurve w.embedding hSmooth P A hConnected p)

theorem actualRRResidueCanonicalWeight_pos :
    0 < actualRRResidueCanonicalWeight C hSmooth w P A hConnected p :=
  Real.exp_pos _

/-- **The residue norm on the point fibre of `omegaAdj` at `p`** (chosen chart). -/
def actualRRResidueCanonicalPointNorm
    (v : GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1) : ℝ :=
  actualRRResidueCanonicalChartFibreValue C hSmooth w P A hConnected (cp).i (cp).a (cp).r (cp).k
    (cp).b (cp).h (cp).q (Wc) (hWc) (cp).hRange p (jc) (cp).t rfl (cp).x0 (cp).hzero v

theorem actualRRResidueCanonicalPointNorm_eq_coordinate
    (v : GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1) :
    actualRRResidueCanonicalPointNorm C hSmooth w P A hConnected p v =
      ‖actualRRResidueCanonicalCoordinate C hSmooth w p v‖ /
        actualRRResidueCanonicalWeight C hSmooth w P A hConnected p := by
  unfold actualRRResidueCanonicalPointNorm actualRRResidueCanonicalChartFibreValue
    actualRRResidueCanonicalWeight
  rw [Real.exp_neg, div_eq_mul_inv]
  rfl

/-- **Characterization at the chosen chart.** -/
theorem actualRRResidueCanonicalPointNorm_chart
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), Wc)) :
    actualRRResidueCanonicalPointNorm C hSmooth w P A hConnected p
        (geometricComplexPointSection _ p.val (Wc) (cp).hp s) =
      ArithCoh.Faltings.ResidueCanonicalNorm.actualRRResidueCanonicalChartValue C hSmooth w P A
        hConnected (cp).i (cp).a (cp).r (cp).k (cp).b (cp).h (cp).q (Wc) (hWc) (cp).hRange p (jc)
        (cp).t rfl (cp).x0 (cp).hzero s :=
  actualRRResidueCanonicalChartFibreValue_section C hSmooth w P A hConnected (cp).i (cp).a (cp).r
    (cp).k (cp).b (cp).h (cp).q (Wc) (hWc) (cp).hRange p (jc) (cp).t rfl (cp).x0 (cp).hzero (cp).hp s

/-- **Homogeneity.** -/
theorem actualRRResidueCanonicalPointNorm_smul (c : ℂ)
    (v : GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1) :
    actualRRResidueCanonicalPointNorm C hSmooth w P A hConnected p (c • v) =
      ‖c‖ * actualRRResidueCanonicalPointNorm C hSmooth w P A hConnected p v := by
  rw [actualRRResidueCanonicalPointNorm_eq_coordinate, actualRRResidueCanonicalPointNorm_eq_coordinate,
    map_smul, smul_eq_mul, norm_mul, mul_div_assoc]

/-- **Positivity on nonzero vectors.** -/
theorem actualRRResidueCanonicalPointNorm_pos
    (v : GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1) (hv : v ≠ 0) :
    0 < actualRRResidueCanonicalPointNorm C hSmooth w P A hConnected p v := by
  rw [actualRRResidueCanonicalPointNorm_eq_coordinate]
  refine div_pos (norm_pos_iff.mpr ?_) (actualRRResidueCanonicalWeight_pos C hSmooth w P A hConnected p)
  intro h0
  exact hv ((actualRRResidueCanonicalCoordinate C hSmooth w p).map_eq_zero_iff.mp h0)

theorem actualRRResidueCanonicalPointNorm_nonneg
    (v : GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1) :
    0 ≤ actualRRResidueCanonicalPointNorm C hSmooth w P A hConnected p v := by
  rw [actualRRResidueCanonicalPointNorm_eq_coordinate]
  exact div_nonneg (norm_nonneg _) (actualRRResidueCanonicalWeight_pos C hSmooth w P A hConnected p).le

end PointNorm

end ArithCoh.Faltings.ResidueCanonicalNorm
