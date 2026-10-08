module

public import RequestProject.Archimedean.ComplexFibreAlgebraicLineSections
public import RequestProject.Archimedean.ComplexFibreOpenLineDescent
public import Mathlib.Topology.Sheaves.Functors

/-!
# Actual algebraic line coefficients on every algebraic open

Evaluation uses the section only on the intersection of its own open domain
with the frame domain. Restriction, frame descent and analytic regularity are
proved from actual sheaf restriction and principal localization. No extension
of an open section to a global section is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Topology TopologicalSpace
open ArithCoh.Curves ArithCoh.Projective ArithCoh.Geom

namespace ArithCoh.Archimedean

open AffineSchemePoint

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance openAlgebraicLinePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The actual continuous map from complex points to the algebraic fibre. -/
def complexFibreAnalytificationMap :
    TopCat.of (ComplexRationalPoint C σ) ⟶ (complexFibre C σ).toTopCat :=
  TopCat.ofHom ⟨fun p => p.val default,
    complexRationalPoint_continuous_underlyingPoint C σ⟩

/-- The analytic inverse image of an actual algebraic open. -/
abbrev complexFibreAlgebraicOpenPreimage (U : (complexFibre C σ).Opens) :
    ComplexFibreAnalyticOpen C σ :=
  (Opens.map (complexFibreAnalytificationMap C σ)).obj U

section PointEvaluation

variable {L : C.X.Modules} {U V : (complexFibre C σ).Opens}

/-- Evaluation of an open section in an actual frame, on the intersection of
its section domain and frame domain. -/
def complexOpenLineSectionAt (A : ModuleTrivialOn (complexLine C σ L) V)
    (s : Γ(complexLine C σ L, U)) (p : ComplexRationalPoint C σ)
    (hpU : p.val default ∈ U) (hpV : p.val default ∈ V) : ℂ :=
  sectionEvaluation (complexFibreMap C σ)
    (complexRationalPointLift C σ (U ⊓ V) p ⟨hpU, hpV⟩)
    (A.e (U ⊓ V) inf_le_right (resL (complexLine C σ L) inf_le_left s))

/-- The coefficient may be computed on any smaller actual neighborhood of
its point, without extending the original section. -/
theorem complexOpenLineSectionAt_eq_evaluated
    (A : ModuleTrivialOn (complexLine C σ L) V)
    (s : Γ(complexLine C σ L, U)) (p : ComplexRationalPoint C σ)
    (hpU : p.val default ∈ U) (hpV : p.val default ∈ V)
    (W : (complexFibre C σ).Opens) (hU : W ≤ U) (hV : W ≤ V)
    (q : ComplexFibreAffinePoint C σ W)
    (hq : ComplexFibreAffinePoint.toComplexRationalPoint C σ W q = p) :
    complexOpenLineSectionAt C σ A s p hpU hpV =
      sectionEvaluation (complexFibreMap C σ) q
        (A.e W hV (resL (complexLine C σ L) hU s)) := by
  unfold complexOpenLineSectionAt
  have hlift := complexRationalPointLift_eq C σ (U ⊓ V) p ⟨hpU, hpV⟩
    (mapOfLE (complexFibreMap C σ) (le_inf hU hV) q)
    ((ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE C σ (le_inf hU hV) q).trans hq)
  rw [hlift, sectionEvaluation_mapOfLE]
  change sectionEvaluation (complexFibreMap C σ) q
    (resO (le_inf hU hV) (A.e (U ⊓ V) inf_le_right
      (resL (complexLine C σ L) inf_le_left s))) = _
  rw [← A.res]
  change sectionEvaluation (complexFibreMap C σ) q
    (A.e W hV (resL (complexLine C σ L) (le_inf hU hV)
      (resL (complexLine C σ L) inf_le_left s))) = _
  rw [resL_resL]

/-- Actual open evaluation commutes with restriction of the algebraic section. -/
theorem complexOpenLineSectionAt_restrict
    (A : ModuleTrivialOn (complexLine C σ L) V)
    {U' : (complexFibre C σ).Opens} (h : U' ≤ U)
    (s : Γ(complexLine C σ L, U)) (p : ComplexRationalPoint C σ)
    (hpU' : p.val default ∈ U') (hpV : p.val default ∈ V) :
    complexOpenLineSectionAt C σ A (resL (complexLine C σ L) h s) p hpU' hpV =
      complexOpenLineSectionAt C σ A s p (h hpU') hpV := by
  let q := complexRationalPointLift C σ (U' ⊓ V) p ⟨hpU', hpV⟩
  have hq := complexRationalPointLift_inclusion C σ (U' ⊓ V) p ⟨hpU', hpV⟩
  rw [complexOpenLineSectionAt_eq_evaluated C σ A _ p hpU' hpV _ inf_le_left inf_le_right q hq,
    complexOpenLineSectionAt_eq_evaluated C σ A s p (h hpU') hpV _
      (inf_le_left.trans h) inf_le_right q hq, resL_resL]

/-- The open evaluations of the same section obey the genuine algebraic
frame-change law. -/
theorem complexOpenLineSectionAt_overlap {V' : (complexFibre C σ).Opens}
    (A : ModuleTrivialOn (complexLine C σ L) V)
    (B : ModuleTrivialOn (complexLine C σ L) V')
    (s : Γ(complexLine C σ L, U)) (p : ComplexRationalPoint C σ)
    (hpU : p.val default ∈ U) (hpV : p.val default ∈ V) (hpV' : p.val default ∈ V') :
    complexOpenLineSectionAt C σ A s p hpU hpV =
      complexLineTransitionAt C σ A B p hpV hpV' *
        complexOpenLineSectionAt C σ B s p hpU hpV' := by
  let q := complexRationalPointLift C σ (U ⊓ V ⊓ V') p ⟨⟨hpU, hpV⟩, hpV'⟩
  have hq := complexRationalPointLift_inclusion C σ (U ⊓ V ⊓ V') p ⟨⟨hpU, hpV⟩, hpV'⟩
  rw [complexOpenLineSectionAt_eq_evaluated C σ A s p hpU hpV _
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) q hq,
    complexOpenLineSectionAt_eq_evaluated C σ B s p hpU hpV' _
      (inf_le_left.trans inf_le_left) inf_le_right q hq,
    complexLineTransitionAt_eq_evaluated C σ A B p hpV hpV' _
      (inf_le_left.trans inf_le_right) inf_le_right q hq]
  exact evaluatedLineTransition_apply (complexFibreMap C σ) A B _ _ _ q _

/-- Addition is preserved pointwise on the actual section domain. -/
theorem complexOpenLineSectionAt_add
    (A : ModuleTrivialOn (complexLine C σ L) V)
    (s t : Γ(complexLine C σ L, U)) (p : ComplexRationalPoint C σ)
    (hpU : p.val default ∈ U) (hpV : p.val default ∈ V) :
    complexOpenLineSectionAt C σ A (s + t) p hpU hpV =
      complexOpenLineSectionAt C σ A s p hpU hpV +
        complexOpenLineSectionAt C σ A t p hpU hpV := by
  simp only [complexOpenLineSectionAt, sectionEvaluation, map_add]

/-- At the top algebraic open this is the already constructed evaluation. -/
theorem complexOpenLineSectionAt_top
    (A : ModuleTrivialOn (complexLine C σ L) V)
    (s : Γ(complexLine C σ L, ⊤)) (p : ComplexRationalPoint C σ)
    (hpV : p.val default ∈ V) :
    complexOpenLineSectionAt C σ A s p (Set.mem_univ _) hpV =
      complexLineSectionAt C σ A s p hpV := by
  let q := complexRationalPointLift C σ V p hpV
  have hq := complexRationalPointLift_inclusion C σ V p hpV
  rw [complexOpenLineSectionAt_eq_evaluated C σ A s p _ hpV V le_top le_rfl q hq]
  rfl

end PointEvaluation

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L : C.X.Modules) (U : (complexFibre C σ).Opens)

/-- An ambient representative of the genuine coefficients of an algebraic
open section. Only the actual restricted target values carry meaning. -/
def complexFibreOpenAlgebraicLineCoefficient
    (s : Γ(complexLine C σ L, U)) (i : ComplexFibreLineFrameChartIndex C σ L) : ℂ → ℂ := by
  classical
  let φ := complexFibreOpenLineFrameChart C σ hSmooth L
    (complexFibreAlgebraicOpenPreimage C σ U) i
  exact fun z => if hz : z ∈ φ.target then
    complexOpenLineSectionAt C σ i.frame s (φ.symm z) hz.2 hz.1.2 else 0

/-- The coefficient is literal frame evaluation at the actual inverse point. -/
theorem complexFibreOpenAlgebraicLineCoefficient_apply
    (s : Γ(complexLine C σ L, U)) (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L
      (complexFibreAlgebraicOpenPreimage C σ U) i).target) :
    complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s i z =
      complexOpenLineSectionAt C σ i.frame s
        ((complexFibreLineFrameChart C σ hSmooth L i).symm z) hz.2 hz.1.2 := by
  simp only [complexFibreOpenAlgebraicLineCoefficient, dif_pos hz]
  rfl

/-- Open sections satisfy actual chart and frame descent. -/
theorem complexFibreOpenAlgebraicLineCoefficient_overlap
    (s : Γ(complexLine C σ L, U)) (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ ((complexFibreOpenLineFrameChart C σ hSmooth L
      (complexFibreAlgebraicOpenPreimage C σ U) i).symm.trans
      (complexFibreOpenLineFrameChart C σ hSmooth L
      (complexFibreAlgebraicOpenPreimage C σ U) j)).source) :
    complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s i z =
      complexFibreLineFrameCoefficient C σ hSmooth L i j z *
        complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s j
          ((complexFibreLineFrameChart C σ hSmooth L j)
            ((complexFibreLineFrameChart C σ hSmooth L i).symm z)) := by
  let φ := complexFibreOpenLineFrameChart C σ hSmooth L
    (complexFibreAlgebraicOpenPreimage C σ U)
  change z ∈ (φ i).target ∧ (φ i).symm z ∈ (φ j).source at hz
  change complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s i z =
    complexFibreLineFrameCoefficient C σ hSmooth L i j z *
      complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s j
        ((φ j) ((φ i).symm z))
  rw [complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L U s i z hz.1,
    complexFibreLineFrameCoefficient_eq_at C σ hSmooth L i j z ⟨hz.1.1, hz.2.1⟩,
    complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L U s j _
      ((φ j).map_source hz.2)]
  change complexOpenLineSectionAt C σ i.frame s ((φ i).symm z) _ _ =
    complexLineTransitionAt C σ i.frame j.frame ((φ i).symm z) _ _ *
      complexOpenLineSectionAt C σ j.frame s ((φ j).symm ((φ j) ((φ i).symm z))) _ _
  simp only [(φ j).left_inv hz.2]
  exact complexOpenLineSectionAt_overlap C σ i.frame j.frame s ((φ i).symm z)
    hz.1.2 hz.1.1.2 hz.2.1.2

/-- Principal localization inside both the section and frame domains proves
analyticity of every actual open algebraic coefficient. -/
theorem complexFibreOpenAlgebraicLineCoefficient_analyticOnNhd
    (s : Γ(complexLine C σ L, U)) (i : ComplexFibreLineFrameChartIndex C σ L) :
    AnalyticOnNhd ℂ (complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s i)
      (complexFibreOpenLineFrameChart C σ hSmooth L
        (complexFibreAlgebraicOpenPreimage C σ U) i).target := by
  let D := complexFibreChosenChart C σ hSmooth i.center
  let φ := complexFibreOpenLineFrameChart C σ hSmooth L
    (complexFibreAlgebraicOpenPreimage C σ U) i
  intro z hz
  have hz₀ : z ∈ D.chart.target := hz.1.1
  let q := D.chart.symm z
  have hq : q ∈ D.chart.source := D.chart.map_target hz₀
  let A := i.frame.mono (inf_le_right : U ⊓ i.frameOpen ≤ i.frameOpen)
  obtain ⟨W, i₀, i₁, hU, hV, a, b, hW₀, hW₁, r, hr₀, hr₁, hlocal⟩ :=
    complexLineTransition_exists_commonPrincipal C σ hSmooth L i.center i.center
      A A q q rfl hq hq ⟨hz.2, hz.1.2⟩ ⟨hz.2, hz.1.2⟩
  let hi₀ := isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
    D.isAffineOpen a i₀ hW₀
  let d := restrictChart (complexFibreMap C σ) i₀ hi₀ r D.chart
  have hs : r ∈ d.source := hlocal.1
  have hanchor : d r = z := by
    change D.chart (mapOfLE (complexFibreMap C σ) i₀ r) = z
    rw [hr₀]
    exact D.chart.right_inv hz₀
  have hzD : z ∈ d.target := hanchor ▸ d.map_source hs
  let t := i.frame.e W (hU.trans inf_le_right)
    (resL (complexLine C σ L) (hU.trans inf_le_left) s)
  have hAn : AnalyticOnNhd ℂ
      (fun w => sectionEvaluation (complexFibreMap C σ) (d.symm w) t) d.target :=
    analyticOnNhd_restrictChart_symm_eval_of_eq_basicOpen (complexFibreMap C σ)
      D.isAffineOpen a i₀ hW₀ hi₀ r D.chart D.analytic_inverse_evaluation t
  have heq : Set.EqOn
      (fun w => sectionEvaluation (complexFibreMap C σ) (d.symm w) t)
      (complexFibreOpenAlgebraicLineCoefficient C σ hSmooth L U s i) d.target := by
    intro w hw
    have hpoint : φ.symm w =
        ComplexFibreAffinePoint.toComplexRationalPoint C σ W (d.symm w) :=
      complexFibreGlobalChartAt_restrictChart_symm C σ hSmooth i.center i₀ hi₀ r hw
    have hwU : (φ.symm w).val default ∈ U := by
      rw [hpoint]
      exact (hU.trans inf_le_left) (((d.symm w).val default).property)
    have hwV : (φ.symm w).val default ∈ i.frameOpen := by
      rw [hpoint]
      exact (hU.trans inf_le_right) (((d.symm w).val default).property)
    have hwφ : w ∈ φ.target := ⟨⟨hw.1, hwV⟩, hwU⟩
    rw [complexFibreOpenAlgebraicLineCoefficient_apply C σ hSmooth L U s i w hwφ]
    exact (complexOpenLineSectionAt_eq_evaluated C σ i.frame s (φ.symm w) hwU hwV W
      (hU.trans inf_le_left) (hU.trans inf_le_right) (d.symm w) hpoint.symm).symm
  exact (AnalyticOnNhd.congr d.open_target hAn heq) z hzD

end ArithCoh.Archimedean
