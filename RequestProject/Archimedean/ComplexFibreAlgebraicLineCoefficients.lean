module

public import RequestProject.Archimedean.ComplexFibreLineFrameCoefficients
public import RequestProject.Projective.QcohAffineVanishing

/-!
# Evaluation of actual global line sections in the frame chart cover

A global algebraic section determines coefficients by restriction to the
actual frame open followed by evaluation at the genuine inverse chart point.
The restriction and overlap identities are identities of those actual sheaf
sections. Analyticity is proved by principal localization inside the frame
open and the already constructed analytic inverse evaluations.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Topology
open ArithCoh.Curves ArithCoh.Projective ArithCoh.Geom

namespace ArithCoh.Archimedean

open AffineSchemePoint

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {L : C.X.Modules} {U : (complexFibre C σ).Opens}

/-- The actual frame coefficient of a global algebraic section at a point. -/
def complexLineSectionAt (A : ModuleTrivialOn (complexLine C σ L) U)
    (s : Γ(complexLine C σ L, ⊤)) (p : ComplexRationalPoint C σ)
    (hp : p.val default ∈ U) : ℂ :=
  sectionEvaluation (complexFibreMap C σ) (complexRationalPointLift C σ U p hp)
    (A.e U le_rfl (resL (complexLine C σ L) le_top s))

/-- Restriction to any smaller neighborhood leaves the actual coefficient unchanged. -/
theorem complexLineSectionAt_eq_evaluated
    (A : ModuleTrivialOn (complexLine C σ L) U)
    (s : Γ(complexLine C σ L, ⊤)) (p : ComplexRationalPoint C σ)
    (hp : p.val default ∈ U) (W : (complexFibre C σ).Opens) (hU : W ≤ U)
    (q : ComplexFibreAffinePoint C σ W)
    (hq : ComplexFibreAffinePoint.toComplexRationalPoint C σ W q = p) :
    complexLineSectionAt C σ A s p hp =
      sectionEvaluation (complexFibreMap C σ) q
        (A.e W hU (resL (complexLine C σ L) le_top s)) := by
  unfold complexLineSectionAt
  have hlift := complexRationalPointLift_eq C σ U p hp
    (mapOfLE (complexFibreMap C σ) hU q)
    ((ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE C σ hU q).trans hq)
  rw [hlift, sectionEvaluation_mapOfLE]
  change sectionEvaluation (complexFibreMap C σ) q
    (resO hU (A.e U le_rfl (resL (complexLine C σ L) le_top s))) = _
  rw [← A.res]
  change sectionEvaluation (complexFibreMap C σ) q
    (A.e W hU (resL (complexLine C σ L) hU
      (resL (complexLine C σ L) le_top s))) = _
  rw [resL_resL]

/-- The same actual section transforms by the actual algebraic frame coefficient. -/
theorem complexLineSectionAt_overlap {V : (complexFibre C σ).Opens}
    (A : ModuleTrivialOn (complexLine C σ L) U)
    (B : ModuleTrivialOn (complexLine C σ L) V)
    (s : Γ(complexLine C σ L, ⊤)) (p : ComplexRationalPoint C σ)
    (hA : p.val default ∈ U) (hB : p.val default ∈ V) :
    complexLineSectionAt C σ A s p hA =
      complexLineTransitionAt C σ A B p hA hB * complexLineSectionAt C σ B s p hB := by
  let q := complexRationalPointLift C σ (U ⊓ V) p ⟨hA, hB⟩
  have hq := complexRationalPointLift_inclusion C σ (U ⊓ V) p ⟨hA, hB⟩
  rw [complexLineSectionAt_eq_evaluated C σ A s p hA _ inf_le_left q hq,
    complexLineSectionAt_eq_evaluated C σ B s p hB _ inf_le_right q hq,
    complexLineTransitionAt_eq_evaluated C σ A B p hA hB _ inf_le_left inf_le_right q hq]
  exact evaluatedLineTransition_apply (complexFibreMap C σ) A B _ _ _ q _

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L)

/-- The coefficient function, extended by zero only to provide an ambient
representative. The section values themselves will be restricted to the target. -/
def complexFibreAlgebraicLineCoefficient
    (s : Γ(complexLine C σ L, ⊤)) (i : ComplexFibreLineFrameChartIndex C σ L) : ℂ → ℂ := by
  classical
  letI := complexRationalPointTopology C σ
  let φ := complexFibreLineFrameChart C σ hSmooth L i
  exact fun z => if hz : z ∈ φ.target then
    complexLineSectionAt C σ i.frame s (φ.symm z) hz.2 else 0

/-- The representative has exactly the genuine evaluated coefficient on its target. -/
theorem complexFibreAlgebraicLineCoefficient_apply
    (s : Γ(complexLine C σ L, ⊤)) (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    ∀ hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target,
      complexFibreAlgebraicLineCoefficient C σ L hSmooth s i z =
        complexLineSectionAt C σ i.frame s
          ((complexFibreLineFrameChart C σ hSmooth L i).symm z) hz.2 := by
  letI := complexRationalPointTopology C σ
  intro hz
  simp only [complexFibreAlgebraicLineCoefficient, dif_pos hz]

/-- Actual algebraic global sections satisfy the complete chart-frame descent law. -/
theorem complexFibreAlgebraicLineCoefficient_overlap
    (s : Γ(complexLine C σ L, ⊤)) (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    let φ := complexFibreLineFrameChart C σ hSmooth L
    let T := (φ i).symm.trans (φ j)
    z ∈ T.source →
      complexFibreAlgebraicLineCoefficient C σ L hSmooth s i z =
        complexFibreLineFrameCoefficient C σ hSmooth L i j z *
          complexFibreAlgebraicLineCoefficient C σ L hSmooth s j (T z) := by
  letI := complexRationalPointTopology C σ
  dsimp only
  let φ := complexFibreLineFrameChart C σ hSmooth L
  intro hz
  change z ∈ (φ i).target ∧ (φ i).symm z ∈ (φ j).source at hz
  change complexFibreAlgebraicLineCoefficient C σ L hSmooth s i z =
    complexFibreLineFrameCoefficient C σ hSmooth L i j z *
      complexFibreAlgebraicLineCoefficient C σ L hSmooth s j ((φ j) ((φ i).symm z))
  rw [complexFibreAlgebraicLineCoefficient_apply C σ L hSmooth s i z hz.1,
    complexFibreLineFrameCoefficient_eq_at C σ hSmooth L i j z hz,
    complexFibreAlgebraicLineCoefficient_apply C σ L hSmooth s j _ ((φ j).map_source hz.2)]
  change complexLineSectionAt C σ i.frame s ((φ i).symm z) _ =
    complexLineTransitionAt C σ i.frame j.frame ((φ i).symm z) _ _ *
      complexLineSectionAt C σ j.frame s ((φ j).symm ((φ j) ((φ i).symm z))) _
  simp only [(φ j).left_inv hz.2]
  exact complexLineSectionAt_overlap C σ i.frame j.frame s _ hz.1.2 hz.2.2

/-- Every evaluated algebraic coefficient is analytic on the whole genuine
frame target, by actual principal localization around each target point. -/
theorem complexFibreAlgebraicLineCoefficient_analyticOnNhd
    (s : Γ(complexLine C σ L, ⊤)) (i : ComplexFibreLineFrameChartIndex C σ L) :
    letI := complexRationalPointTopology C σ
    AnalyticOnNhd ℂ (complexFibreAlgebraicLineCoefficient C σ L hSmooth s i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  letI := complexRationalPointTopology C σ
  let D := complexFibreChosenChart C σ hSmooth i.center
  let φ := complexFibreLineFrameChart C σ hSmooth L i
  intro z hz
  have hz₀ : z ∈ D.chart.target := hz.1
  let q := D.chart.symm z
  have hq : q ∈ D.chart.source := D.chart.map_target hz₀
  obtain ⟨W, i₀, i₁, hU, hV, a, b, hW₀, hW₁, r, hr₀, hr₁, hlocal⟩ :=
    complexLineTransition_exists_commonPrincipal C σ hSmooth L i.center i.center
      i.frame i.frame q q rfl hq hq hz.2 hz.2
  let hi₀ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
    D.isAffineOpen a i₀ hW₀
  let d := restrictChart (complexFibreMap C σ) i₀ hi₀ r D.chart
  have hs : r ∈ d.source := hlocal.1
  have hanchor : d r = z := by
    change D.chart (mapOfLE (complexFibreMap C σ) i₀ r) = z
    rw [hr₀]
    exact D.chart.right_inv hz₀
  have hzD : z ∈ d.target := hanchor ▸ d.map_source hs
  have hAn : AnalyticOnNhd ℂ
      (fun w => sectionEvaluation (complexFibreMap C σ) (d.symm w)
        (i.frame.e W hU (resL (complexLine C σ L) le_top s))) d.target :=
    analyticOnNhd_restrictChart_symm_eval_of_eq_basicOpen (complexFibreMap C σ)
      D.isAffineOpen a i₀ hW₀ hi₀ r D.chart D.analytic_inverse_evaluation _
  have heq : Set.EqOn
      (fun w => sectionEvaluation (complexFibreMap C σ) (d.symm w)
        (i.frame.e W hU (resL (complexLine C σ L) le_top s)))
      (complexFibreAlgebraicLineCoefficient C σ L hSmooth s i) d.target := by
    intro w hw
    have hpoint : φ.symm w =
        ComplexFibreAffinePoint.toComplexRationalPoint C σ W (d.symm w) :=
      complexFibreGlobalChartAt_restrictChart_symm C σ hSmooth i.center i₀ hi₀ r hw
    have hwφ : w ∈ φ.target := by
      refine ⟨hw.1, ?_⟩
      change (φ.symm w).val default ∈ i.frameOpen
      rw [hpoint]
      exact hU (((d.symm w).val default).property)
    rw [complexFibreAlgebraicLineCoefficient_apply C σ L hSmooth s i w hwφ]
    exact (complexLineSectionAt_eq_evaluated C σ i.frame s (φ.symm w) hwφ.2 W hU
      (d.symm w) hpoint.symm).symm
  exact (AnalyticOnNhd.congr d.open_target hAn heq) z hzD

end ArithCoh.Archimedean
