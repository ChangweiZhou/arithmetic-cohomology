import FaltingsRRActualCanonicalPresentationCore
import RequestProject.Archimedean.ComplexFibreGlobalTransitions

/-!
# Residue norm on the complex point fibres of `omegaAdj`: chart-independence, part I

The local canonical presentation `actualRRCanonicalDivisorPresentationAt` evaluates
`actualSectionDifferentialEquiv … s` with the Kähler evaluator of the principal
restriction of the chosen chart at `p`, at the coordinate value `0`, and multiplies
by `exp (-originalGreenCanonicalResidueLog … p)`.

Observations recorded here (all proved, no hypotheses added):
* The Kähler coordinate is the *per-point chosen chart* `complexFibreChosenChart p`.
  Hence no Jacobian occurs when the refined adjunction chart changes, and the
  residue-log factor depends on `p` only. Chart independence therefore reduces to
  an *exact* identity of the complex values `E₀ (Φ_D s)`.
* The principal subchart data `(j, t, hPrincipal, x0, hzero)` enter only through
  proofs (or a `Nonempty` instance), so the evaluator is independent of them.
* The conormal lift `b` is determined by `h`, because `(conormalCover C k).ι` is a
  monomorphism; the quotient basis `q` has no effect.
* `E₀ ∘ Φ_D` is semilinear over evaluation at the centre, so it only sees `s`
  modulo the maximal ideal of the centre.

The refinement data `(a, r, W, hW, hRange)`, the regular-immersion chart `k` and the
projective chart `i` are NOT treated here (see the report).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections

namespace ArithCoh.Faltings.ResidueCanonicalNorm

section PrincipalSubchart

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)

local instance : Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The principal restriction of the chosen chart does not depend on the
principal generator, its witness, or the base point used for `Nonempty`. -/
theorem complexFibrePrincipalChart_subchart_indep
    (j j' : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t t' : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP : W = (complexFibre C σ).basicOpen t) (hP' : W = (complexFibre C σ).basicOpen t')
    (x0 x0' : ComplexFibreAffinePoint C σ W) :
    complexFibrePrincipalChart C σ hSmooth p W j t hP x0 =
      complexFibrePrincipalChart C σ hSmooth p W j' t' hP' x0' := rfl

theorem complexFibrePrincipalChartEvaluationAlgHom_subchart_indep
    (j j' : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t t' : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP : W = (complexFibre C σ).basicOpen t) (hP' : W = (complexFibre C σ).basicOpen t')
    (x0 x0' : ComplexFibreAffinePoint C σ W) (z : ℂ) :
    complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W j t hP x0 z =
      complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W j' t' hP' x0' z := rfl

/-- The Kähler evaluator of the principal subchart is independent of every
principal-subchart datum; only `p`, `W` and the coordinate value matter. -/
theorem complexFibrePrincipalChartKaehlerEvaluation_subchart_indep
    (j j' : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t t' : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP : W = (complexFibre C σ).basicOpen t) (hP' : W = (complexFibre C σ).basicOpen t')
    (x0 x0' : ComplexFibreAffinePoint C σ W) (z : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W j t hP x0).target)
    (hz' : z ∈ (complexFibrePrincipalChart C σ hSmooth p W j' t' hP' x0').target)
    (ω : KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ W)) :
    complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W j t hP x0 z hz ω =
      complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W j' t' hP' x0' z hz' ω := rfl

/-- The Kähler evaluator is semilinear over the actual evaluation map. -/
theorem complexFibrePrincipalChartKaehlerEvaluation_smul
    (j : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP : W = (complexFibre C σ).basicOpen t)
    (x0 : ComplexFibreAffinePoint C σ W) (z : ℂ)
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W j t hP x0).target)
    (g : ComplexFibreOpenSectionRing C σ W)
    (ω : KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ W)) :
    complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W j t hP x0 z hz (g • ω) =
      complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W j t hP x0 z g *
        complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W j t hP x0 z hz ω := by
  letI := complexFibrePrincipalChartPointModule C σ hSmooth p W j t hP x0 z
  exact (complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W j t hP x0 z hz).map_smul g ω

/-- The coordinate value `0` of the principal subchart is the actual point `p`:
the chosen chart is centred at `p`. Hence the evaluator at `0` is evaluation at `p`. -/
theorem complexFibrePrincipalChart_symm_zero_anchor
    (j : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP : W = (complexFibre C σ).basicOpen t)
    (x0 : ComplexFibreAffinePoint C σ W)
    (hz : (0 : ℂ) ∈ (complexFibrePrincipalChart C σ hSmooth p W j t hP x0).target) :
    ComplexFibreAffinePoint.toComplexRationalPoint C σ W
      ((complexFibrePrincipalChart C σ hSmooth p W j t hP x0).symm 0) = p := by
  rw [← ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE C σ j]
  have hmap := AffineSchemePoint.mapOfLE_restrictChart_symm (complexFibreMap C σ) j
    (AffineSchemePoint.isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      (complexFibreChosenChart C σ hSmooth p).isAffineOpen t j hP)
    x0 (complexFibreChosenChart C σ hSmooth p).chart hz
  change AffineSchemePoint.mapOfLE (complexFibreMap C σ) j
    ((complexFibrePrincipalChart C σ hSmooth p W j t hP x0).symm 0) = _ at hmap
  rw [hmap]
  have hc : (complexFibreChosenChart C σ hSmooth p).chart.symm 0 =
      (complexFibreChosenChart C σ hSmooth p).center := by
    rw [← (complexFibreChosenChart C σ hSmooth p).map_center]
    exact (complexFibreChosenChart C σ hSmooth p).chart.left_inv
      (complexFibreChosenChart C σ hSmooth p).mem_source
  rw [hc]
  exact (complexFibreChosenChart C σ hSmooth p).anchor

private theorem mapOfLE_mapOfLE {U V V' : (complexFibre C σ).Opens} (e₁ : V' ≤ V) (e₂ : V ≤ U)
    (y : ComplexFibreAffinePoint C σ V') :
    AffineSchemePoint.mapOfLE (complexFibreMap C σ) e₂
        (AffineSchemePoint.mapOfLE (complexFibreMap C σ) e₁ y) =
      AffineSchemePoint.mapOfLE (complexFibreMap C σ) (e₁.trans e₂) y := by
  apply Subtype.ext
  simp only [AffineSchemePoint.mapOfLE, Category.assoc, Scheme.homOfLE_homOfLE]

private theorem principalChart_mem_target_iff
    (j : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP : W = (complexFibre C σ).basicOpen t)
    (x0 : ComplexFibreAffinePoint C σ W) (z : ℂ) :
    z ∈ (complexFibrePrincipalChart C σ hSmooth p W j t hP x0).target ↔
      z ∈ (complexFibreChosenChart C σ hSmooth p).chart.target ∧
        (complexFibreChosenChart C σ hSmooth p).chart.symm z ∈
          Set.range (AffineSchemePoint.mapOfLE (complexFibreMap C σ) j) := by
  simp only [complexFibrePrincipalChart, AffineSchemePoint.restrictChart,
    OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, Set.mem_preimage,
    Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]

private theorem principalChart_mapOfLE_symm
    (j : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP : W = (complexFibre C σ).basicOpen t)
    (x0 : ComplexFibreAffinePoint C σ W) {z : ℂ}
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W j t hP x0).target) :
    AffineSchemePoint.mapOfLE (complexFibreMap C σ) j
        ((complexFibrePrincipalChart C σ hSmooth p W j t hP x0).symm z) =
      (complexFibreChosenChart C σ hSmooth p).chart.symm z :=
  AffineSchemePoint.mapOfLE_restrictChart_symm (complexFibreMap C σ) j
    (AffineSchemePoint.isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      (complexFibreChosenChart C σ hSmooth p).isAffineOpen t j hP)
    x0 (complexFibreChosenChart C σ hSmooth p).chart hz

variable {W} in
/-- On a smaller principal subchart the coordinate target shrinks, and the two
inverse charts are related by the actual inclusion of affine points. -/
theorem principalChart_restrict_symm {W' : (complexFibre C σ).Opens} (hWW : W' ≤ W)
    (j : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP : W = (complexFibre C σ).basicOpen t)
    (x0 : ComplexFibreAffinePoint C σ W)
    (j' : W' ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t' : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP' : W' = (complexFibre C σ).basicOpen t')
    (x0' : ComplexFibreAffinePoint C σ W') {z : ℂ}
    (hz' : z ∈ (complexFibrePrincipalChart C σ hSmooth p W' j' t' hP' x0').target) :
    z ∈ (complexFibrePrincipalChart C σ hSmooth p W j t hP x0).target ∧
      AffineSchemePoint.mapOfLE (complexFibreMap C σ) hWW
          ((complexFibrePrincipalChart C σ hSmooth p W' j' t' hP' x0').symm z) =
        (complexFibrePrincipalChart C σ hSmooth p W j t hP x0).symm z := by
  have hzU := (principalChart_mem_target_iff C σ hSmooth p W' j' t' hP' x0' z).mp hz'
  have hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W j t hP x0).target := by
    refine (principalChart_mem_target_iff C σ hSmooth p W j t hP x0 z).mpr ⟨hzU.1, ?_⟩
    obtain ⟨y, hy⟩ := hzU.2
    exact ⟨AffineSchemePoint.mapOfLE (complexFibreMap C σ) hWW y,
      (mapOfLE_mapOfLE C σ hWW j y).trans hy⟩
  refine ⟨hz, ?_⟩
  apply AffineSchemePoint.mapOfLE_injective (complexFibreMap C σ) j
  rw [mapOfLE_mapOfLE C σ hWW j, principalChart_mapOfLE_symm C σ hSmooth p W j t hP x0 hz]
  exact principalChart_mapOfLE_symm C σ hSmooth p W' j' t' hP' x0' hz'

variable {W} in
/-- Evaluation on a smaller principal subchart is evaluation of the restriction. -/
theorem principalChartEvaluation_restrict {W' : (complexFibre C σ).Opens} (hWW : W' ≤ W)
    (j : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP : W = (complexFibre C σ).basicOpen t)
    (x0 : ComplexFibreAffinePoint C σ W)
    (j' : W' ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t' : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP' : W' = (complexFibre C σ).basicOpen t')
    (x0' : ComplexFibreAffinePoint C σ W') {z : ℂ}
    (hz' : z ∈ (complexFibrePrincipalChart C σ hSmooth p W' j' t' hP' x0').target)
    (g : ComplexFibreOpenSectionRing C σ W) :
    complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W' j' t' hP' x0' z
        (affineSectionRestriction hWW g) =
      complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W j t hP x0 z g := by
  rw [complexFibrePrincipalChartEvaluationAlgHom_apply,
    complexFibrePrincipalChartEvaluationAlgHom_apply,
    ← AffineSchemePoint.sectionEvaluation_mapOfLE,
    (principalChart_restrict_symm C σ hSmooth p hWW j t hP x0 j' t' hP' x0' hz').2]

variable {W} in
/-- The Kähler evaluator is compatible with restriction to a smaller principal
subchart, on every exact differential. -/
theorem principalChartKaehlerEvaluation_restrict_D {W' : (complexFibre C σ).Opens} (hWW : W' ≤ W)
    (j : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP : W = (complexFibre C σ).basicOpen t)
    (x0 : ComplexFibreAffinePoint C σ W)
    (j' : W' ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (t' : ComplexFibreChartSectionRing C σ hSmooth p)
    (hP' : W' = (complexFibre C σ).basicOpen t')
    (x0' : ComplexFibreAffinePoint C σ W') {z : ℂ}
    (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W j t hP x0).target)
    (hz' : z ∈ (complexFibrePrincipalChart C σ hSmooth p W' j' t' hP' x0').target)
    (b : ComplexFibreOpenSectionRing C σ W) :
    complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W' j' t' hP' x0' z hz'
        (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W')
          (affineSectionRestriction hWW b)) =
      complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W j t hP x0 z hz
        (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W) b) := by
  rw [complexFibrePrincipalChartKaehlerEvaluation_D, complexFibrePrincipalChartKaehlerEvaluation_D]
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [(complexFibrePrincipalChart C σ hSmooth p W' j' t' hP' x0').open_target.mem_nhds hz']
    with w hw
  exact principalChartEvaluation_restrict C σ hSmooth p hWW j t hP x0 j' t' hP' x0' hw b

end PrincipalSubchart

section RefinedChart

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
variable (k : C.regularImmersion.ι)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
  (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))
variable (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) (hW : IsAffineOpen W)
variable (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
local instance : Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W

/-- The conormal-cover lift `b` is determined by its factorization `h`, since the
open-immersion inclusion of the conormal cover is a monomorphism. -/
theorem actualSectionDifferentialEquiv_lift_indep
    (b b' : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
    (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
    (h' : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ = b' ≫ (conormalCover C k).ι) :
    actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange =
      actualSectionDifferentialEquiv C σ i a r k b' h' hSmooth q W hW hRange := by
  have hb : b = b' := (cancel_mono (conormalCover C k).ι).mp (h.symm.trans h')
  subst hb
  rfl

/-- The auxiliary rank-one quotient basis has no effect. -/
theorem actualSectionDifferentialEquiv_basis_indep
    (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
    (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
    (q' : Module.Basis (Fin 1) (localizedRing C σ i a r)
      (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r))) :
    actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange =
      actualSectionDifferentialEquiv C σ i a r k b h hSmooth q' W hW hRange := rfl

end RefinedChart

section ChartValue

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

/-- The right-hand side of the local canonical presentation with `omega_rel`
removed: the residue-metric value of an actual local section of `omegaAdj C`
computed in ONE refined adjunction chart. -/
def actualRRResidueCanonicalChartValue
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W)) : ℝ :=
  ‖complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve w.embedding hSmooth
      p W j t hPrincipal x0 0 hzero
      (actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth q W hW hRange s)‖ *
    Real.exp (-ArithCoh.Faltings.Calculus.originalGreenCanonicalResidueLog
      C.toProjectiveFlatRelativeCurve w.embedding hSmooth P A hConnected p)

/-- Independence of the principal subchart. -/
theorem actualRRResidueCanonicalChartValue_subchart_indep
    (j' : W ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).affineOpen)
    (t' : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve w.embedding hSmooth p)
    (hPrincipal' : W = (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).basicOpen t')
    (x0' : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve w.embedding W)
    (hzero' : (0 : ℂ) ∈ (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve w.embedding
      hSmooth p W j' t' hPrincipal' x0').target)
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W)) :
    actualRRResidueCanonicalChartValue C hSmooth w P A hConnected i a r k b h q W hW hRange
        p j t hPrincipal x0 hzero s =
      actualRRResidueCanonicalChartValue C hSmooth w P A hConnected i a r k b h q W hW hRange
        p j' t' hPrincipal' x0' hzero' s := rfl

/-- Independence of the conormal lift and of the quotient basis. -/
theorem actualRRResidueCanonicalChartValue_lift_basis_indep
    (b' : Spec (localizedRing C w.embedding i a r) ⟶ (conormalCover C k).toScheme)
    (h' : refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
      (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve w.embedding = b' ≫ (conormalCover C k).ι)
    (q' : Module.Basis (Fin 1) (localizedRing C w.embedding i a r)
      (nestedKaehlerModule C w.embedding i (principalRestriction C w.embedding i a)
        (localizationMap C w.embedding i a r)))
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W)) :
    actualRRResidueCanonicalChartValue C hSmooth w P A hConnected i a r k b h q W hW hRange
        p j t hPrincipal x0 hzero s =
      actualRRResidueCanonicalChartValue C hSmooth w P A hConnected i a r k b' h' q' W hW hRange
        p j t hPrincipal x0 hzero s := by
  unfold actualRRResidueCanonicalChartValue
  rw [actualSectionDifferentialEquiv_lift_indep C w.embedding i a r k hSmooth q W hW hRange b b' h h',
    actualSectionDifferentialEquiv_basis_indep C w.embedding i a r k hSmooth q W hW hRange b' h' q']

/-- Semilinearity: the chart value only sees a section through its value at the
centre, i.e. modulo sections vanishing at the evaluation point. -/
theorem actualRRResidueCanonicalChartValue_smul
    (g : ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve w.embedding W)
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W)) :
    actualRRResidueCanonicalChartValue C hSmooth w P A hConnected i a r k b h q W hW hRange
        p j t hPrincipal x0 hzero (g • s) =
      ‖complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve w.embedding
          hSmooth p W j t hPrincipal x0 0 g‖ *
        actualRRResidueCanonicalChartValue C hSmooth w P A hConnected i a r k b h q W hW hRange
          p j t hPrincipal x0 hzero s := by
  unfold actualRRResidueCanonicalChartValue
  rw [LinearEquiv.map_smul, complexFibrePrincipalChartKaehlerEvaluation_smul, norm_mul, mul_assoc]

end ChartValue

end ArithCoh.Faltings.ResidueCanonicalNorm
