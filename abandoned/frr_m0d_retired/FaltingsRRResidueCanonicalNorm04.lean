import FaltingsRRResidueCanonicalNorm03

/-!
# Residue norm on `omegaAdj`: chart-independence, part IV (fibre-level change of `W`)

* `pointFibreReadback_injective`, `unitTop_surjective`: the point fibre readback is
  injective, and every fibre vector is the fibre value of a section over `W`.
* `geometricComplexPointSection_surjective`: the same for the actual adjunction charts.
* `actualRRResidueCanonicalChartFibreValue_restrict`: the fibre chart value is
  unchanged when the common open `W` is shrunk to `W' ∋ p`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.RelativeCanonical
open scoped TensorProduct ChangeOfRings
local macro "rrSections%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Archimedean.CommonRefinedAdjunctionSections
    (`ArithCoh.Archimedean.CommonRefinedAdjunctionSections ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.ResidueCanonicalNorm

section GenericInjective

theorem modules_iso_hom_app_injective {Y : Scheme.{0}} {M N : Y.Modules} (e : M ≅ N)
    (U : Y.Opens) : Function.Injective (e.hom.app U) := by
  intro a a' haa
  have h1 := congrArg (e.inv.app U) haa
  have hl : ∀ z, e.inv.app U (e.hom.app U z) = z := fun z =>
    congrArg (fun q => q.app U z) e.hom_inv_id
  rwa [hl, hl] at h1

theorem modules_iso_inv_app_injective {Y : Scheme.{0}} {M N : Y.Modules} (e : M ≅ N)
    (U : Y.Opens) : Function.Injective (e.inv.app U) :=
  modules_iso_hom_app_injective e.symm U

variable {X : Scheme.{0}} (L : X.Modules) (W : X.Opens) (hW : IsAffineOpen W)
  (Q : ModuleCat.{0} Γ(X, W)) (e : (L.restrict W.ι).restrict hW.isoSpec.inv ≅ tilde Q)
  {R : CommRingCat.{0}} (ψ : Γ(X, W) ⟶ R) (x : Spec R ⟶ X)
  (hx : Spec.map ψ ≫ hW.fromSpec = x)

theorem pointFibreReadback_injective :
    Function.Injective (pointFibreReadback L W hW Q e ψ x hx) := by
  intro v v' hvv
  unfold pointFibreReadback at hvv
  have i0 : Function.Injective (tilde.isoTop ((ModuleCat.extendScalars ψ.hom).obj Q)).inv := by
    intro a a' haa
    have := congrArg (tilde.isoTop ((ModuleCat.extendScalars ψ.hom).obj Q)).hom haa
    rwa [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply] at this
  have h := i0 hvv
  have h := modules_iso_hom_app_injective ((affineTildePullbackIso ψ).app Q) ⊤ h
  have h := modules_iso_hom_app_injective ((Scheme.Modules.pullback (Spec.map ψ)).mapIso e) ⊤ h
  have h := modules_iso_hom_app_injective ((Scheme.Modules.pullback (Spec.map ψ)).mapIso
    ((Scheme.Modules.restrictFunctorComp hW.isoSpec.inv W.ι).app L)) ⊤ h
  have h := modules_iso_hom_app_injective ((Scheme.Modules.pullback (Spec.map ψ)).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback hW.fromSpec).app L).symm) ⊤ h
  have h := modules_iso_inv_app_injective ((Scheme.Modules.pullbackComp (Spec.map ψ)
    hW.fromSpec).app L) ⊤ h
  exact modules_iso_hom_app_injective ((Scheme.Modules.pullbackCongr hx.symm).app L) ⊤ h

theorem extendScalars_exists_one_tmul (hψ : Function.Surjective ψ.hom)
    (z : (ModuleCat.extendScalars ψ.hom).obj Q) :
    ∃ y : Q, ((1 : R) ⊗ₜ[Γ(X, W), ψ.hom] y : (ModuleCat.extendScalars ψ.hom).obj Q) = z := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
  | add z z' hz hz' =>
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨y', rfl⟩ := hz'
    exact ⟨y + y', TensorProduct.tmul_add _ _ _⟩
  | tmul c y =>
    obtain ⟨g, hg⟩ := hψ (show R from c)
    refine ⟨g • y, ?_⟩
    rw [← TensorProduct.smul_tmul]
    congr 1
    change ψ.hom g * 1 = _
    rw [mul_one, hg]

include hW e hx in
/-- Every vector of the point fibre is the fibre value of a section over `W`. -/
theorem unitTop_surjective (hψ : Function.Surjective ψ.hom) (h : ⊤ ≤ x ⁻¹ᵁ W)
    (v : Γ((Scheme.Modules.pullback x).obj L, ⊤)) :
    ∃ s : Γ(L, W), ArithCoh.Archimedean.H1BaseChange.unitTop x L W h s = v := by
  obtain ⟨y, hy⟩ := extendScalars_exists_one_tmul W Q ψ hψ (pointFibreReadback L W hW Q e ψ x hx v)
  let s := (ArithCoh.Archimedean.originalAffineSectionsLinearIso L W hW).hom
    (e.inv.app ⊤ ((tilde.isoTop Q).hom y))
  have hs : (tilde.isoTop Q).inv (e.hom.app ⊤
      ((ArithCoh.Archimedean.originalAffineSectionsLinearIso L W hW).inv s)) = y := by
    simp only [s, Iso.hom_inv_id_apply]
    rw [ArithCoh.Archimedean.H1BaseChange.iso_inv_hom_app e ⊤, Iso.hom_inv_id_apply]
  refine ⟨s, pointFibreReadback_injective L W hW Q e ψ x hx ?_⟩
  rw [pointFibreReadback_unitTop, hs, hy]

end GenericInjective

section FibreRestrict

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
  {W W' : (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).Opens}
  (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
  (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
  (hRange' : W' ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
  (hWW : W' ≤ W)
local instance : Algebra ℂ (ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve w.embedding W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding) W
local instance : Algebra ℂ (ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve w.embedding W') :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding) W'
variable
  (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)
  (j : W ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).affineOpen)
  (t : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve w.embedding hSmooth p)
  (hPrincipal : W = (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).basicOpen t)
  (x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve w.embedding W)
  (hzero : (0 : ℂ) ∈
    (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p W j t hPrincipal x0).target)
  (j' : W' ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).affineOpen)
  (t' : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve w.embedding hSmooth p)
  (hPrincipal' : W' = (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).basicOpen t')
  (x0' : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve w.embedding W')
  (hzero' : (0 : ℂ) ∈
    (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p W' j' t' hPrincipal' x0').target)


include hzero in
theorem chartPointHom_surjective :
    Function.Surjective (chartPointHom C hSmooth w W hW p j t hPrincipal x0).hom := fun c =>
  ⟨algebraMap ℂ _ c, by
    rw [chartPointHom_apply]
    exact (complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve w.embedding
      hSmooth p W j t hPrincipal x0 0).commutes c⟩

include hSmooth hW hRange k b h q j t hPrincipal x0 hzero in
/-- Every vector of the geometric point fibre at `p` is the fibre value of a section
over `W`. -/
theorem geometricComplexPointSection_surjective
    (hp : Set.range p.1 ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding)))
    (v : GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1) :
    ∃ s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W),
      geometricComplexPointSection _ p.1 W hp s = v :=
  unitTop_surjective (complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C))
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
    (chartPointHom_surjective C hSmooth w hW p j t hPrincipal x0 hzero) _ v

include hWW in
/-- **Changing the common open, fibre form.** The fibre chart value does not
depend on the (principal, affine, in-range) common open containing `p`. -/
theorem actualRRResidueCanonicalChartFibreValue_restrict
    (hp' : Set.range p.1 ⊆ (W' : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding)))
    (v : GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1) :
    actualRRResidueCanonicalChartFibreValue C hSmooth w P A hConnected i a r k b h q W' hW'
        hRange' p j' t' hPrincipal' x0' hzero' v =
      actualRRResidueCanonicalChartFibreValue C hSmooth w P A hConnected i a r k b h q W hW hRange
        p j t hPrincipal x0 hzero v := by
  obtain ⟨s, rfl⟩ := geometricComplexPointSection_surjective C hSmooth w i a r k b h q hW hRange
    p j t hPrincipal x0 hzero (fun x hx => hWW (hp' hx)) v
  rw [actualRRResidueCanonicalChartFibreValue_section,
    ← geometricComplexPointSection_restrict _ p.1 W W' hWW hp' s,
    actualRRResidueCanonicalChartFibreValue_section, actualRRResidueCanonicalChartValue_restrict]

end FibreRestrict

end ArithCoh.Faltings.ResidueCanonicalNorm
