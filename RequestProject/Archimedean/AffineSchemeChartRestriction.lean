module

public import RequestProject.Archimedean.AffinePointRestriction
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Actual chart restriction and a conditional regular-coordinate transition lemma

Restrictions use genuine scheme-point inclusions and their proved analytic
open-embedding property. An actual point of the smaller open supplies the
nonempty witness required by the total inverse of an open partial homeomorphism.

The transition lemma explicitly assumes a forward regular coordinate and
analytic inverse evaluations. These are the properties derived for the actual
constructed charts, not an assumption that the transition is holomorphic.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Topology

namespace ArithCoh.Archimedean.AffineSchemePoint

variable {X : Scheme} {U V : X.Opens}
variable (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- Restrict a chart along the actual open embedding of scheme-valued points. -/
def restrictChart (i : V ≤ U) (hi : IsOpenEmbedding (mapOfLE f i))
    (q0 : AffineSchemePoint f V) (e : OpenPartialHomeomorph (AffineSchemePoint f U) ℂ) :
    OpenPartialHomeomorph (AffineSchemePoint f V) ℂ := by
  letI : Nonempty (AffineSchemePoint f V) := ⟨q0⟩
  exact (hi.toOpenPartialHomeomorph (mapOfLE f i)).trans e

theorem restrictChart_apply (i : V ≤ U) (hi : IsOpenEmbedding (mapOfLE f i))
    (q0 : AffineSchemePoint f V) (e : OpenPartialHomeomorph (AffineSchemePoint f U) ℂ)
    (q : AffineSchemePoint f V) :
    restrictChart f i hi q0 e q = e (mapOfLE f i q) := rfl

/-- On the actual restricted target, inverse points recover the original inverse after inclusion. -/
theorem mapOfLE_restrictChart_symm (i : V ≤ U) (hi : IsOpenEmbedding (mapOfLE f i))
    (q0 : AffineSchemePoint f V) (e : OpenPartialHomeomorph (AffineSchemePoint f U) ℂ)
    {z : ℂ} (hz : z ∈ (restrictChart f i hi q0 e).target) :
    mapOfLE f i ((restrictChart f i hi q0 e).symm z) = e.symm z := by
  letI : Nonempty (AffineSchemePoint f V) := ⟨q0⟩
  let J := hi.toOpenPartialHomeomorph (mapOfLE f i)
  change mapOfLE f i (J.symm (e.symm z)) = e.symm z
  exact J.right_inv hz.2

/-- The forward coordinate restricts by the actual structure-sheaf map. -/
theorem restrictChart_regularCoordinate (i : V ≤ U) (hi : IsOpenEmbedding (mapOfLE f i))
    (q0 : AffineSchemePoint f V) (e : OpenPartialHomeomorph (AffineSchemePoint f U) ℂ)
    (s : Γ(X, U)) (c : ℂ)
    (he : ∀ q, e q = sectionEvaluation f q s - c) (q : AffineSchemePoint f V) :
    restrictChart f i hi q0 e q =
      sectionEvaluation f q (affineSectionRestriction i s) - c := by
  rw [restrictChart_apply, he, sectionEvaluation_mapOfLE]

/-- A proved regular coordinate and inverse evaluations imply analyticity of a chart transition. -/
theorem analyticOnNhd_chartTransition
    (e e' : OpenPartialHomeomorph (AffineSchemePoint f U) ℂ)
    (s : Γ(X, U)) (c : ℂ)
    (hcoord : ∀ q, e' q = sectionEvaluation f q s - c)
    (heval : ∀ a : Γ(X, U),
      AnalyticOnNhd ℂ (fun z => sectionEvaluation f (e.symm z) a) e.target) :
    AnalyticOnNhd ℂ (e.symm.trans e') (e.symm.trans e').source := by
  have h := (heval s).sub (analyticOnNhd_const (v := c))
  have hc : AnalyticOnNhd ℂ (fun z : ℂ => e' (e.symm z)) e.target := by
    simpa only [hcoord, Pi.sub_apply] using h
  exact hc.mono (fun _ hz => hz.1)

/-- Both actual regular-coordinate descriptions give both analytic transition directions. -/
theorem analyticOnNhd_chartTransition_both
    (e e' : OpenPartialHomeomorph (AffineSchemePoint f U) ℂ)
    (s s' : Γ(X, U)) (c c' : ℂ)
    (hcoord : ∀ q, e q = sectionEvaluation f q s - c)
    (hcoord' : ∀ q, e' q = sectionEvaluation f q s' - c')
    (heval : ∀ a : Γ(X, U),
      AnalyticOnNhd ℂ (fun z => sectionEvaluation f (e.symm z) a) e.target)
    (heval' : ∀ a : Γ(X, U),
      AnalyticOnNhd ℂ (fun z => sectionEvaluation f (e'.symm z) a) e'.target) :
    AnalyticOnNhd ℂ (e.symm.trans e') (e.symm.trans e').source ∧
      AnalyticOnNhd ℂ (e.symm.trans e').symm (e.symm.trans e').target := by
  exact ⟨analyticOnNhd_chartTransition f e e' s' c' hcoord' heval,
    analyticOnNhd_chartTransition f e' e s c hcoord heval'⟩

end ArithCoh.Archimedean.AffineSchemePoint
