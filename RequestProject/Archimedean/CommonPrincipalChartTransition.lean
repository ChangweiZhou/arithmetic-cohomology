module

public import RequestProject.Archimedean.PrincipalChartAnalytic

/-!
# Actual local chart compatibility on a common principal refinement

Two arbitrary affine opens and two independent chart witnesses are allowed.
The hypotheses record the regular coordinates and inverse evaluations already
proved for presentation-built charts. Localization discharges compatibility on
a common principal open; it is never assumed as a field of a chart structure.

The existence endpoint starts with a genuine common scheme-valued point in
both chart sources. Its principal refinement retains that same point and gives
a nonempty actual complex overlap. This is a local compatibility statement, not
a claim about a global point topology, a full global overlap, or atlas gluing.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean.AffineSchemePoint

variable {X : Scheme} {U V W : X.Opens}
variable (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- Literal localization and regular coordinates prove both transition directions on a common
principal refinement. The original charts' analytic evaluation hypotheses remain explicit. -/
theorem analyticOnNhd_commonPrincipalTransition
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (a : Γ(X, U)) (b : Γ(X, V)) (iU : W ≤ U) (iV : W ≤ V)
    (hWU : W = X.basicOpen a) (hWV : W = X.basicOpen b)
    (q : AffineSchemePoint f W)
    (eU : OpenPartialHomeomorph (AffineSchemePoint f U) ℂ)
    (eV : OpenPartialHomeomorph (AffineSchemePoint f V) ℂ)
    (sU : Γ(X, U)) (sV : Γ(X, V)) (cU cV : ℂ)
    (hcU : ∀ p, eU p = sectionEvaluation f p sU - cU)
    (hcV : ∀ p, eV p = sectionEvaluation f p sV - cV)
    (heU : ∀ s : Γ(X, U),
      AnalyticOnNhd ℂ (fun z => sectionEvaluation f (eU.symm z) s) eU.target)
    (heV : ∀ s : Γ(X, V),
      AnalyticOnNhd ℂ (fun z => sectionEvaluation f (eV.symm z) s) eV.target) :
    let hiU := isOpenEmbedding_mapOfLE_of_eq_basicOpen f hU a iU hWU
    let hiV := isOpenEmbedding_mapOfLE_of_eq_basicOpen f hV b iV hWV
    let dU := restrictChart f iU hiU q eU
    let dV := restrictChart f iV hiV q eV
    AnalyticOnNhd ℂ (dU.symm.trans dV) (dU.symm.trans dV).source ∧
      AnalyticOnNhd ℂ (dU.symm.trans dV).symm (dU.symm.trans dV).target := by
  dsimp only
  exact analyticOnNhd_chartTransition_both f _ _
    (affineSectionRestriction iU sU) (affineSectionRestriction iV sV) cU cV
    (restrictChart_regularCoordinate f iU _ q eU sU cU hcU)
    (restrictChart_regularCoordinate f iV _ q eV sV cV hcV)
    (fun s => analyticOnNhd_restrictChart_symm_eval_of_eq_basicOpen
      f hU a iU hWU _ q eU heU s)
    (fun s => analyticOnNhd_restrictChart_symm_eval_of_eq_basicOpen
      f hV b iV hWV _ q eV heV s)

/-- A genuine common point of arbitrary two affine charts has an actual common principal
refinement whose complex transition and inverse are analytic on their genuine open domains. -/
theorem exists_commonPrincipal_chartTransition
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (eU : OpenPartialHomeomorph (AffineSchemePoint f U) ℂ)
    (eV : OpenPartialHomeomorph (AffineSchemePoint f V) ℂ)
    (sU : Γ(X, U)) (sV : Γ(X, V)) (cU cV : ℂ)
    (hcU : ∀ p, eU p = sectionEvaluation f p sU - cU)
    (hcV : ∀ p, eV p = sectionEvaluation f p sV - cV)
    (heU : ∀ s : Γ(X, U),
      AnalyticOnNhd ℂ (fun z => sectionEvaluation f (eU.symm z) s) eU.target)
    (heV : ∀ s : Γ(X, V),
      AnalyticOnNhd ℂ (fun z => sectionEvaluation f (eV.symm z) s) eV.target)
    (pU : AffineSchemePoint f U) (pV : AffineSchemePoint f V)
    (hp : pU.1 ≫ U.ι = pV.1 ≫ V.ι)
    (hpU : pU ∈ eU.source) (hpV : pV ∈ eV.source) :
    ∃ (W : X.Opens) (iU : W ≤ U) (iV : W ≤ V)
      (a : Γ(X, U)) (b : Γ(X, V))
      (hWU : W = X.basicOpen a) (hWV : W = X.basicOpen b)
      (q : AffineSchemePoint f W),
      mapOfLE f iU q = pU ∧ mapOfLE f iV q = pV ∧
      (let hiU := isOpenEmbedding_mapOfLE_of_eq_basicOpen f hU a iU hWU
       let hiV := isOpenEmbedding_mapOfLE_of_eq_basicOpen f hV b iV hWV
       let dU := restrictChart f iU hiU q eU
       let dV := restrictChart f iV hiV q eV
       q ∈ dU.source ∧ q ∈ dV.source ∧
       dU q ∈ (dU.symm.trans dV).source ∧
       (dU.symm.trans dV) (dU q) = dV q ∧
       AnalyticOnNhd ℂ (dU.symm.trans dV) (dU.symm.trans dV).source ∧
       AnalyticOnNhd ℂ (dU.symm.trans dV).symm (dU.symm.trans dV).target) := by
  let x : X := (pU.1 ≫ U.ι) default
  have hxU : x ∈ U := (pU.1 default).property
  have hxV : x ∈ V := by
    change (pU.1 ≫ U.ι) default ∈ V
    rw [hp]
    exact (pV.1 default).property
  obtain ⟨a, b, hab, hx⟩ := exists_basicOpen_le_affine_inter hU hV x ⟨hxU, hxV⟩
  let W : X.Opens := X.basicOpen a
  have iU : W ≤ U := X.basicOpen_le a
  have iV : W ≤ V := by
    change X.basicOpen a ≤ V
    rw [hab]
    exact X.basicOpen_le b
  obtain ⟨q, hq⟩ := exists_affineSchemePoint_of_mem f W (pU.1 ≫ U.ι)
    (by simpa only [Category.assoc] using pU.2) hx
  have hqU : mapOfLE f iU q = pU := by
    apply Subtype.ext
    apply (cancel_mono U.ι).1
    change (mapOfLE f iU q).1 ≫ U.ι = pU.1 ≫ U.ι
    rw [mapOfLE_comp_ι]
    exact hq
  have hqV : mapOfLE f iV q = pV := by
    apply Subtype.ext
    apply (cancel_mono V.ι).1
    change (mapOfLE f iV q).1 ≫ V.ι = pV.1 ≫ V.ι
    rw [mapOfLE_comp_ι]
    exact hq.trans hp
  refine ⟨W, iU, iV, a, b, rfl, hab, q, hqU, hqV, ?_⟩
  let hiU := isOpenEmbedding_mapOfLE_of_eq_basicOpen f hU a iU rfl
  let hiV := isOpenEmbedding_mapOfLE_of_eq_basicOpen f hV b iV hab
  let dU := restrictChart f iU hiU q eU
  let dV := restrictChart f iV hiV q eV
  have hsU : q ∈ dU.source := by
    change q ∈ Set.univ ∧ mapOfLE f iU q ∈ eU.source
    refine ⟨Set.mem_univ _, ?_⟩
    rw [hqU]
    exact hpU
  have hsV : q ∈ dV.source := by
    change q ∈ Set.univ ∧ mapOfLE f iV q ∈ eV.source
    refine ⟨Set.mem_univ _, ?_⟩
    rw [hqV]
    exact hpV
  have hA := analyticOnNhd_commonPrincipalTransition f hU hV a b iU iV rfl hab q
    eU eV sU sV cU cV hcU hcV heU heV
  refine ⟨hsU, hsV, ?_, ?_, hA.1, hA.2⟩
  · change dU q ∈ dU.target ∧ dU.symm (dU q) ∈ dV.source
    refine ⟨dU.map_source hsU, ?_⟩
    rw [dU.left_inv hsU]
    exact hsV
  · change dV (dU.symm (dU q)) = dV q
    rw [dU.left_inv hsU]

end ArithCoh.Archimedean.AffineSchemePoint
