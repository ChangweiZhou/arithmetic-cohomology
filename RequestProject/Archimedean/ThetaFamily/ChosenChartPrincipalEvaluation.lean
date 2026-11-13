module

public import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalEquation
public import RequestProject.Archimedean.PrincipalAffinePointEquiv

/-!
# Actual principal-open evaluation on the chosen product chart

The product-coordinate evaluations below come from their literal Spec maps.
Principal-open lifts retain these maps. Localization fractions will therefore
transfer joint analyticity to the actual Cartier neighborhood sections.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set
open ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local instance principalSectionAlgebra : Algebra ℂ (SectionRing C σ hSmooth p) :=
  affineSectionAlgebra (complexFibreMap C σ) (d).affineOpen
local notation "R" => SectionRing C σ hSmooth p ⊗[ℂ] SectionRing C σ hSmooth p
local notation "X" => Spec (CommRingCat.of R)
local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

/-- The actual product point, before lifting to an open subscheme. -/
def productPoint (w : ℂ × ℂ) : Spec (CommRingCat.of ℂ) ⟶ X :=
  Spec.map (CommRingCat.ofHom (evaluationTensor C σ hSmooth p w).toRingHom)

theorem productPoint_over (w : ℂ × ℂ) :
    productPoint C σ hSmooth p w ≫ f = 𝟙 _ := by
  rw [productPoint, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext c
  exact (evaluationTensor C σ hSmooth p w).commutes c

/-- Evaluation of a genuine global section through the canonical Spec-section isomorphism. -/
def evaluationGlobal (w : ℂ × ℂ) (s : Γ(X, ⊤)) : ℂ :=
  evaluationTensor C σ hSmooth p w ((Scheme.ΓSpecIso (CommRingCat.of R)).hom s)

private theorem restriction_topIso_inv {Y : Scheme} (U : Y.Opens) :
    affineSectionRestriction (show U ≤ ⊤ from le_top) ≫ U.topIso.inv = U.ι.appTop := by
  simp only [affineSectionRestriction, Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop,
    ← Functor.map_comp]
  rfl

/-- An actual lifted point evaluates restricted sections by the original product map. -/
theorem evaluation_restriction {U : (X).Opens} (q : AffineSchemePoint f U)
    (w : ℂ × ℂ) (hq : q.val ≫ U.ι = productPoint C σ hSmooth p w)
    (s : Γ(X, ⊤)) :
    AffineSchemePoint.sectionEvaluation f q
      (affineSectionRestriction (show U ≤ ⊤ from le_top) s) =
        evaluationGlobal C σ hSmooth p w s := by
  change (affineSectionRestriction (show U ≤ ⊤ from le_top) ≫ U.topIso.inv ≫
      q.val.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom s = _
  rw [← Category.assoc, restriction_topIso_inv, ← Category.assoc, ← Scheme.Hom.comp_appTop,
    hq, productPoint, Scheme.ΓSpecIso_naturality]
  rfl

/-- Global section evaluations are jointly analytic on the original product chart. -/
theorem evaluationGlobal_analyticOnNhd (s : Γ(X, ⊤)) :
    AnalyticOnNhd ℂ (fun w : ℂ × ℂ => evaluationGlobal C σ hSmooth p w s)
      ((d).chart.target ×ˢ (d).chart.target) :=
  evaluationTensor_analyticOnNhd C σ hSmooth p _

/-- The actual product point viewed as a point of the full affine open. -/
def topPoint (w : ℂ × ℂ) : AffineSchemePoint f (⊤ : (X).Opens) :=
  Classical.choose (exists_affineSchemePoint_of_mem f ⊤
    (productPoint C σ hSmooth p w) (productPoint_over C σ hSmooth p w) (by trivial))

theorem topPoint_comp (w : ℂ × ℂ) :
    (topPoint C σ hSmooth p w).val ≫ (⊤ : (X).Opens).ι =
      productPoint C σ hSmooth p w :=
  Classical.choose_spec (exists_affineSchemePoint_of_mem f ⊤
    (productPoint C σ hSmooth p w) (productPoint_over C σ hSmooth p w) (by trivial))

theorem topPoint_evaluation (w : ℂ × ℂ) (s : Γ(X, ⊤)) :
    AffineSchemePoint.sectionEvaluation f (topPoint C σ hSmooth p w) s =
      evaluationGlobal C σ hSmooth p w s := by
  simpa [affineSectionRestriction] using evaluation_restriction C σ hSmooth p
    (topPoint C σ hSmooth p w) w (topPoint_comp C σ hSmooth p w) s

/-- The actual principal-open lift exists exactly where its defining section is nonzero. -/
def principalPoint (a : Γ(X, ⊤)) (w : ℂ × ℂ)
    (hw : evaluationGlobal C σ hSmooth p w a ≠ 0) :
    AffineSchemePoint f ((X).basicOpen a) :=
  (AffineSchemePoint.basicOpenPointEquiv f a).symm
    ⟨topPoint C σ hSmooth p w, by
      rw [topPoint_evaluation C σ hSmooth p w a]
      exact hw⟩

theorem principalPoint_mapOfLE (a : Γ(X, ⊤)) (w : ℂ × ℂ)
    (hw : evaluationGlobal C σ hSmooth p w a ≠ 0) :
    AffineSchemePoint.mapOfLE f ((X).basicOpen_le a)
      (principalPoint C σ hSmooth p a w hw) = topPoint C σ hSmooth p w :=
  AffineSchemePoint.mapOfLE_basicOpenPointEquiv_symm f a _

theorem principalPoint_comp (a : Γ(X, ⊤)) (w : ℂ × ℂ)
    (hw : evaluationGlobal C σ hSmooth p w a ≠ 0) :
    (principalPoint C σ hSmooth p a w hw).val ≫ ((X).basicOpen a).ι =
      productPoint C σ hSmooth p w := by
  rw [← AffineSchemePoint.mapOfLE_comp_ι f ((X).basicOpen_le a),
    principalPoint_mapOfLE C σ hSmooth p a w hw,
    topPoint_comp C σ hSmooth p w]

/-- Principal-open section evaluation, extended by zero away from its actual domain. -/
def principalEvaluation (a : Γ(X, ⊤)) (w : ℂ × ℂ)
    (s : Γ(X, (X).basicOpen a)) : ℂ :=
  if hw : evaluationGlobal C σ hSmooth p w a ≠ 0 then
    AffineSchemePoint.sectionEvaluation f (principalPoint C σ hSmooth p a w hw) s
  else 0

theorem principalEvaluation_of_ne (a : Γ(X, ⊤)) (w : ℂ × ℂ)
    (hw : evaluationGlobal C σ hSmooth p w a ≠ 0)
    (s : Γ(X, (X).basicOpen a)) :
    principalEvaluation C σ hSmooth p a w s =
      AffineSchemePoint.sectionEvaluation f (principalPoint C σ hSmooth p a w hw) s := by
  simp only [principalEvaluation, dif_pos hw]

theorem principalEvaluation_mul (a : Γ(X, ⊤)) (w : ℂ × ℂ)
    (hw : evaluationGlobal C σ hSmooth p w a ≠ 0)
    (s t : Γ(X, (X).basicOpen a)) :
    principalEvaluation C σ hSmooth p a w (s * t) =
      principalEvaluation C σ hSmooth p a w s *
        principalEvaluation C σ hSmooth p a w t := by
  simp only [principalEvaluation_of_ne C σ hSmooth p a w hw,
    AffineSchemePoint.sectionEvaluation, map_mul]

theorem principalEvaluation_restriction (a : Γ(X, ⊤)) (w : ℂ × ℂ)
    (hw : evaluationGlobal C σ hSmooth p w a ≠ 0) (s : Γ(X, ⊤)) :
    principalEvaluation C σ hSmooth p a w
      (affineSectionRestriction ((X).basicOpen_le a) s) =
        evaluationGlobal C σ hSmooth p w s := by
  rw [principalEvaluation_of_ne C σ hSmooth p a w hw]
  exact evaluation_restriction C σ hSmooth p
    (principalPoint C σ hSmooth p a w hw) w
    (principalPoint_comp C σ hSmooth p a w hw) s

/-- One actual localization fraction gives a uniform formula at every principal-open point. -/
theorem principalEvaluation_eq_fraction (a : Γ(X, ⊤))
    (s : Γ(X, (X).basicOpen a)) :
    ∃ (n : ℕ) (b : Γ(X, ⊤)), ∀ w : ℂ × ℂ,
      evaluationGlobal C σ hSmooth p w a ≠ 0 →
        principalEvaluation C σ hSmooth p a w s =
          evaluationGlobal C σ hSmooth p w b /
            (evaluationGlobal C σ hSmooth p w a) ^ n := by
  obtain ⟨n, b, hb⟩ := AffineSchemePoint.exists_section_fraction
    (isAffineOpen_top X) a s
  refine ⟨n, b, ?_⟩
  intro w hw
  rw [principalEvaluation_of_ne C σ hSmooth p a w hw s,
    AffineSchemePoint.sectionEvaluation_eq_div_of_fraction f a
      (principalPoint C σ hSmooth p a w hw) s n b hb,
    principalPoint_mapOfLE C σ hSmooth p a w hw,
    topPoint_evaluation C σ hSmooth p w b,
    topPoint_evaluation C σ hSmooth p w a]

/-- The genuine product-coordinate domain of a principal refinement. -/
def principalDomain (a : Γ(X, ⊤)) : Set (ℂ × ℂ) :=
  ((d).chart.target ×ˢ (d).chart.target) ∩
    {w | evaluationGlobal C σ hSmooth p w a ≠ 0}

theorem principalDomain_isOpen (a : Γ(X, ⊤)) :
    IsOpen (principalDomain C σ hSmooth p a) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have ho := (d).chart.open_target.prod (d).chart.open_target
  have hc := (evaluationGlobal_analyticOnNhd C σ hSmooth p a w hw.1).continuousAt
  filter_upwards [ho.mem_nhds hw.1, hc.eventually_ne hw.2] with x hx hne
  exact ⟨hx, hne⟩

/-- Every actual principal-open section evaluates jointly holomorphically. -/
theorem principalEvaluation_analyticOnNhd (a : Γ(X, ⊤))
    (s : Γ(X, (X).basicOpen a)) :
    AnalyticOnNhd ℂ (fun w : ℂ × ℂ => principalEvaluation C σ hSmooth p a w s)
      (principalDomain C σ hSmooth p a) := by
  obtain ⟨n, b, hb⟩ := principalEvaluation_eq_fraction C σ hSmooth p a s
  have hratio : AnalyticOnNhd ℂ (fun w : ℂ × ℂ =>
      evaluationGlobal C σ hSmooth p w b / (evaluationGlobal C σ hSmooth p w a) ^ n)
      (principalDomain C σ hSmooth p a) := by
    intro w hw
    exact (evaluationGlobal_analyticOnNhd C σ hSmooth p b w hw.1).div
      ((evaluationGlobal_analyticOnNhd C σ hSmooth p a w hw.1).pow n)
      (pow_ne_zero n hw.2)
  exact AnalyticOnNhd.congr (principalDomain_isOpen C σ hSmooth p a) hratio
    (fun w hw => (hb w hw.2).symm)

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
