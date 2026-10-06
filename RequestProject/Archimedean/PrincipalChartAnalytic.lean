module

public import RequestProject.Archimedean.AffineSchemeChartRestriction
public import RequestProject.Archimedean.PrincipalAffinePoints

/-!
# Analytic inverse evaluations after actual principal-open restriction

The inverse evaluations are derived by the literal localization fraction
formula, on the whole genuine target of the restricted chart. The denominator
is nonzero because the inverse is an actual point of the basic open. An actual
point supplies inverse totality; none is invented when the point space is empty.

The original chart's inverse-evaluation analyticity is an explicit hypothesis.
It is proved separately for the constructed presentation charts.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Topology

namespace ArithCoh.Archimedean.AffineSchemePoint

variable {X : Scheme} {U V : X.Opens}
variable (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- An identified principal open has the actual analytic open point embedding. -/
theorem isOpenEmbedding_mapOfLE_of_eq_basicOpen (hU : IsAffineOpen U)
    (s : Γ(X, U)) (i : V ≤ U) (hV : V = X.basicOpen s) :
    IsOpenEmbedding (mapOfLE f i) := by
  subst V
  exact isOpenEmbedding_mapOfLE_basicOpen f hU s

/-- Localization proves analyticity of every inverse section evaluation on the restricted target. -/
theorem analyticOnNhd_restrictChart_symm_eval_basicOpen (hU : IsAffineOpen U)
    (s : Γ(X, U)) (hi : IsOpenEmbedding (mapOfLE f (X.basicOpen_le s)))
    (q0 : AffineSchemePoint f (X.basicOpen s))
    (e : OpenPartialHomeomorph (AffineSchemePoint f U) ℂ)
    (heval : ∀ a : Γ(X, U),
      AnalyticOnNhd ℂ (fun z => sectionEvaluation f (e.symm z) a) e.target)
    (b : Γ(X, X.basicOpen s)) :
    AnalyticOnNhd ℂ
      (fun z => sectionEvaluation f ((restrictChart f (X.basicOpen_le s) hi q0 e).symm z) b)
      (restrictChart f (X.basicOpen_le s) hi q0 e).target := by
  obtain ⟨n, a, hfrac⟩ := exists_section_fraction hU s b
  let d := restrictChart f (X.basicOpen_le s) hi q0 e
  have ha : AnalyticOnNhd ℂ (fun z => sectionEvaluation f (e.symm z) a) d.target :=
    (heval a).mono (fun _ hz => hz.1)
  have hs : AnalyticOnNhd ℂ (fun z => sectionEvaluation f (e.symm z) s) d.target :=
    (heval s).mono (fun _ hz => hz.1)
  have hn : ∀ z ∈ d.target, sectionEvaluation f (e.symm z) s ≠ 0 := by
    intro z hz
    rw [← mapOfLE_restrictChart_symm f (X.basicOpen_le s) hi q0 e hz]
    exact sectionEvaluation_mapOfLE_basicOpen_ne_zero f s _
  have hr : AnalyticOnNhd ℂ
      (fun z => sectionEvaluation f (e.symm z) a / sectionEvaluation f (e.symm z) s ^ n)
      d.target := ha.div (hs.pow n) (fun z hz => pow_ne_zero n (hn z hz))
  apply hr.congr d.open_target
  intro z hz
  have heq := sectionEvaluation_eq_div_of_fraction f s (d.symm z) b n a hfrac
  rw [mapOfLE_restrictChart_symm f (X.basicOpen_le s) hi q0 e hz] at heq
  exact heq.symm

/-- The same analytic fraction argument applies to an open identified with a principal open. -/
theorem analyticOnNhd_restrictChart_symm_eval_of_eq_basicOpen (hU : IsAffineOpen U)
    (s : Γ(X, U)) (i : V ≤ U) (hV : V = X.basicOpen s)
    (hi : IsOpenEmbedding (mapOfLE f i)) (q0 : AffineSchemePoint f V)
    (e : OpenPartialHomeomorph (AffineSchemePoint f U) ℂ)
    (heval : ∀ a : Γ(X, U),
      AnalyticOnNhd ℂ (fun z => sectionEvaluation f (e.symm z) a) e.target)
    (b : Γ(X, V)) :
    AnalyticOnNhd ℂ (fun z => sectionEvaluation f ((restrictChart f i hi q0 e).symm z) b)
      (restrictChart f i hi q0 e).target := by
  subst V
  exact analyticOnNhd_restrictChart_symm_eval_basicOpen f hU s hi q0 e heval b

/-- The actual principal restriction uses the proved point open embedding. -/
def principalRestrictChart (hU : IsAffineOpen U) (s : Γ(X, U))
    (q0 : AffineSchemePoint f (X.basicOpen s))
    (e : OpenPartialHomeomorph (AffineSchemePoint f U) ℂ) :
    OpenPartialHomeomorph (AffineSchemePoint f (X.basicOpen s)) ℂ :=
  restrictChart f (X.basicOpen_le s) (isOpenEmbedding_mapOfLE_basicOpen f hU s) q0 e

/-- No topological embedding hypothesis remains for the actual principal restriction. -/
theorem analyticOnNhd_principalRestrictChart_symm_eval (hU : IsAffineOpen U)
    (s : Γ(X, U)) (q0 : AffineSchemePoint f (X.basicOpen s))
    (e : OpenPartialHomeomorph (AffineSchemePoint f U) ℂ)
    (heval : ∀ a : Γ(X, U),
      AnalyticOnNhd ℂ (fun z => sectionEvaluation f (e.symm z) a) e.target)
    (b : Γ(X, X.basicOpen s)) :
    AnalyticOnNhd ℂ (fun z => sectionEvaluation f ((principalRestrictChart f hU s q0 e).symm z) b)
      (principalRestrictChart f hU s q0 e).target :=
  analyticOnNhd_restrictChart_symm_eval_basicOpen f hU s
    (isOpenEmbedding_mapOfLE_basicOpen f hU s) q0 e heval b

end ArithCoh.Archimedean.AffineSchemePoint
