module

public import RequestProject.RelativeCanonical.LineTransitionIdentities
public import RequestProject.Archimedean.PrincipalChartAnalytic

/-!
# Evaluating genuine line-sheaf transitions in complex point charts

The functions here evaluate the actual regular section `lineTransition` using
the sheaf map of a genuine complex point. Inverse and cocycle identities come
from the sheaf frames. Analyticity on a restricted chart comes from the already
proved localization theorem for section evaluation.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean.AffineSchemePoint

open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom

variable {X : Scheme.{0}} {F : X.Modules} {U V T W : X.Opens}
variable (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- The actual line-frame coefficient at a genuine complex point. -/
def evaluatedLineTransition (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (q : AffineSchemePoint f W) : ℂ :=
  sectionEvaluation f q (lineTransition A B W hU hV)

/-- The evaluated transition actually changes coefficients of the same sheaf
section, with convention `A-coordinate = g_AB * B-coordinate`. -/
theorem evaluatedLineTransition_apply
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (q : AffineSchemePoint f W)
    (s : Γ(F, W)) :
    sectionEvaluation f q (A.e W hU s) =
      evaluatedLineTransition f A B W hU hV q * sectionEvaluation f q (B.e W hV s) := by
  have h := congrArg (sectionEvaluation f q) (lineTransition_apply A B W hU hV s)
  simpa only [evaluatedLineTransition, sectionEvaluation, map_mul] using h

/-- Evaluation preserves the actual three-frame cocycle. -/
theorem evaluatedLineTransition_comp
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V) (D : ModuleTrivialOn F T)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (hT : W ≤ T)
    (q : AffineSchemePoint f W) :
    evaluatedLineTransition f A B W hU hV q *
        evaluatedLineTransition f B D W hV hT q =
      evaluatedLineTransition f A D W hU hT q := by
  have h := congrArg (sectionEvaluation f q) (lineTransition_comp A B D W hU hV hT)
  simpa only [evaluatedLineTransition, sectionEvaluation, map_mul] using h

/-- The evaluated reverse transition is the explicit inverse at every actual point. -/
theorem evaluatedLineTransition_mul_reverse
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (q : AffineSchemePoint f W) :
    evaluatedLineTransition f A B W hU hV q *
      evaluatedLineTransition f B A W hV hU q = 1 := by
  have h := congrArg (sectionEvaluation f q) (lineTransition_mul_reverse A B W hU hV)
  simpa only [evaluatedLineTransition, sectionEvaluation, map_mul, map_one] using h

/-- Nonvanishing is a consequence of the genuine reverse frame change. -/
theorem evaluatedLineTransition_ne_zero
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (q : AffineSchemePoint f W) :
    evaluatedLineTransition f A B W hU hV q ≠ 0 := by
  intro h
  have hinv := evaluatedLineTransition_mul_reverse f A B W hU hV q
  rw [h, zero_mul] at hinv
  exact zero_ne_one hinv

/-- Restricting the regular transition does not change its value at the same point. -/
theorem evaluatedLineTransition_mapOfLE
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V)
    (W W' : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (i : W' ≤ W)
    (q : AffineSchemePoint f W') :
    evaluatedLineTransition f A B W hU hV (mapOfLE f i q) =
      evaluatedLineTransition f A B W' (i.trans hU) (i.trans hV) q := by
  unfold evaluatedLineTransition
  rw [sectionEvaluation_mapOfLE]
  change sectionEvaluation f q (resO i (lineTransition A B W hU hV)) = _
  rw [lineTransition_res]

/-- The transition coefficient in a literal complex point chart. -/
def lineTransitionInChart (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V)
    (e : OpenPartialHomeomorph (AffineSchemePoint f W) ℂ) : ℂ → ℂ :=
  fun z => evaluatedLineTransition f A B W hU hV (e.symm z)

/-- Actual coefficient transformation for a sheaf section in the same chart. -/
theorem lineTransitionInChart_apply
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V)
    (e : OpenPartialHomeomorph (AffineSchemePoint f W) ℂ) (z : ℂ) (s : Γ(F, W)) :
    sectionEvaluation f (e.symm z) (A.e W hU s) =
      lineTransitionInChart f A B W hU hV e z *
        sectionEvaluation f (e.symm z) (B.e W hV s) :=
  evaluatedLineTransition_apply f A B W hU hV (e.symm z) s

/-- Actual chart coefficients inherit nonvanishing from the algebraic frames. -/
theorem lineTransitionInChart_ne_zero
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V)
    (e : OpenPartialHomeomorph (AffineSchemePoint f W) ℂ) (z : ℂ) :
    lineTransitionInChart f A B W hU hV e z ≠ 0 :=
  evaluatedLineTransition_ne_zero f A B W hU hV (e.symm z)

/-- The same actual scalar agrees under the literal transition between point charts. -/
theorem lineTransitionInChart_transport
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V)
    (e₀ e₁ : OpenPartialHomeomorph (AffineSchemePoint f W) ℂ)
    {z : ℂ} (hz : z ∈ (e₀.symm.trans e₁).source) :
    lineTransitionInChart f A B W hU hV e₁ ((e₀.symm.trans e₁) z) =
      lineTransitionInChart f A B W hU hV e₀ z := by
  change z ∈ e₀.target ∧ e₀.symm z ∈ e₁.source at hz
  change evaluatedLineTransition f A B W hU hV (e₁.symm (e₁ (e₀.symm z))) = _
  rw [e₁.left_inv hz.2]
  rfl

/-- Opposite frame coefficients in opposite point charts multiply to one on the
genuine overlap, with the second coefficient evaluated at the transitioned coordinate. -/
theorem lineTransitionInChart_mul_reverse_transport
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V)
    (e₀ e₁ : OpenPartialHomeomorph (AffineSchemePoint f W) ℂ)
    {z : ℂ} (hz : z ∈ (e₀.symm.trans e₁).source) :
    lineTransitionInChart f A B W hU hV e₀ z *
      lineTransitionInChart f B A W hV hU e₁ ((e₀.symm.trans e₁) z) = 1 := by
  rw [lineTransitionInChart_transport f B A W hV hU e₀ e₁ hz]
  exact evaluatedLineTransition_mul_reverse f A B W hU hV (e₀.symm z)

/-- Three actual frame coefficients satisfy the cocycle identity in every chart. -/
theorem lineTransitionInChart_comp
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V) (D : ModuleTrivialOn F T)
    (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) (hT : W ≤ T)
    (e : OpenPartialHomeomorph (AffineSchemePoint f W) ℂ) (z : ℂ) :
    lineTransitionInChart f A B W hU hV e z *
        lineTransitionInChart f B D W hV hT e z =
      lineTransitionInChart f A D W hU hT e z :=
  evaluatedLineTransition_comp f A B D W hU hV hT (e.symm z)

/-- Localization proves the actual frame coefficient analytic on the whole
restricted target. Only the original chart's regular-evaluation theorem is used. -/
theorem analyticOnNhd_lineTransitionInChart_restrict
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn F V)
    (hU : W ≤ U) (hV : W ≤ V) {P : X.Opens} (hP : IsAffineOpen P)
    (a : Γ(X, P)) (i : W ≤ P) (hW : W = X.basicOpen a)
    (q : AffineSchemePoint f W)
    (e : OpenPartialHomeomorph (AffineSchemePoint f P) ℂ)
    (heval : ∀ s : Γ(X, P),
      AnalyticOnNhd ℂ (fun z => sectionEvaluation f (e.symm z) s) e.target) :
    let hi := isOpenEmbedding_mapOfLE_of_eq_basicOpen f hP a i hW
    let d := restrictChart f i hi q e
    AnalyticOnNhd ℂ (lineTransitionInChart f A B W hU hV d) d.target := by
  exact analyticOnNhd_restrictChart_symm_eval_of_eq_basicOpen f hP a i hW _ q e heval
    (lineTransition A B W hU hV)

end ArithCoh.Archimedean.AffineSchemePoint
