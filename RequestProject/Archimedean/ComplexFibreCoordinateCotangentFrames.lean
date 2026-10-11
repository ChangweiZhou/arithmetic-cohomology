import RequestProject.Archimedean.AffineKaehlerCoordinateFrame
import RequestProject.Archimedean.ComplexFibreCotangentFibre
import RequestProject.Archimedean.ComplexFibreChartKaehlerOverlap

/-! Literal algebraic cotangent frames on genuine complex-chart overlaps.
Smoothness gives a local rank-one basis; actual derivative evaluation proves
both retained-coordinate coefficients nonzero at the same point. Their
product defines a principal localization where both differentials are bases.
The actual evaluated basis transition is the full analytic chart derivative.
This does not identify the conormal determinant or the adjunction map. -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
open ArithCoh.Archimedean.AffineSchemePoint

namespace ArithCoh.Archimedean

private theorem coordinateFrame_map_nested {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) {U V W : X.Opens}
    (i : V ≤ U) (j : W ≤ V) (r : AffineSchemePoint f W)
    (q : AffineSchemePoint f V) (h : mapOfLE f j r = q) :
    mapOfLE f (j.trans i) r = mapOfLE f i q := by
  apply Subtype.ext
  apply (cancel_mono U.ι).1
  change (mapOfLE f (j.trans i) r).1 ≫ U.ι = (mapOfLE f i q).1 ≫ U.ι
  rw [mapOfLE_comp_ι, mapOfLE_comp_ι]
  have h' := congrArg (fun t : AffineSchemePoint f V => t.1 ≫ V.ι) h
  simpa only [mapOfLE_comp_ι] using h'

private theorem coordinateFrame_restriction_nested {X : Scheme} {U V W : X.Opens}
    (i : V ≤ U) (j : W ≤ V) (s : X.presheaf.obj (Opposite.op U)) :
    affineSectionRestriction j (affineSectionRestriction i s) =
      affineSectionRestriction (j.trans i) s := by
  have h := congrArg
    (fun g : X.presheaf.obj (Opposite.op U) ⟶ X.presheaf.obj (Opposite.op W) => g.hom s)
    (X.presheaf.map_comp (homOfLE i).op (homOfLE j).op)
  exact h.symm

private theorem coordinateFrame_flatten_principal {X : Scheme} {U W : X.Opens}
    (hU : IsAffineOpen U) (a : X.presheaf.obj (Opposite.op U))
    (hW : W = X.basicOpen a) (c : X.presheaf.obj (Opposite.op W)) :
    ∃ a' : X.presheaf.obj (Opposite.op U), X.basicOpen a' = X.basicOpen c := by
  subst W
  exact hU.basicOpen_basicOpen_is_basicOpen a c

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance coordinateFramePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local instance coordinateFrameSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The actual derivative functional forces the retained-coordinate basis
coefficient to be nonzero at the actual chart point. -/
theorem complexFibrePrincipalCoordinate_coefficient_ne_zero
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
    (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (a : ComplexFibreChartSectionRing C σ hSmooth p)
    (hW : W = (complexFibre C σ).basicOpen a)
    (r : ComplexFibreAffinePoint C σ W)
    (hr : r ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).source)
    (b : Module.Basis (Fin 1) (ComplexFibreOpenSectionRing C σ W)
      (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ W))) :
    sectionEvaluation (complexFibreMap C σ) r
      (b.repr (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W)
        (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate)) 0) ≠ 0 := by
  let e := complexFibrePrincipalChart C σ hSmooth p W i a hW r
  have hz : e r ∈ e.target := e.map_source hr
  letI := complexFibrePrincipalCotangentPointAlgebra C σ hSmooth p W i a hW r (e r)
  have hn := rankOne_coordinate_eval_ne_zero b
    (complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i a hW r (e r) hz)
    (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W)
      (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate))
    (complexFibrePrincipalChartKaehlerEvaluation_coordinate C σ hSmooth p W i a hW r (e r) hz)
  change complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r (e r)
    (b.repr (KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ W)
      (affineSectionRestriction i (complexFibreChosenChart C σ hSmooth p).coordinate)) 0) ≠ 0 at hn
  rw [complexFibrePrincipalChartEvaluationAlgHom_apply, e.left_inv hr] at hn
  exact hn

/-- Evaluating the literal change-of-basis coefficient gives the genuine
full chart-transition derivative, using the proved normalized evaluator. -/
theorem complexFibreCoordinateFrame_transitionCoefficient
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
    (i₀ : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (i₁ : W ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
    (a₀ : ComplexFibreChartSectionRing C σ hSmooth p)
    (a₁ : ComplexFibreChartSectionRing C σ hSmooth q)
    (hW₀ : W = (complexFibre C σ).basicOpen a₀)
    (hW₁ : W = (complexFibre C σ).basicOpen a₁)
    (r : ComplexFibreAffinePoint C σ W)
    (b₀ b₁ : Module.Basis (Fin 1) (ComplexFibreOpenSectionRing C σ W)
      (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ W)))
    (hb₀ : b₀ 0 = KaehlerDifferential.D ℂ _
      (affineSectionRestriction i₀ (complexFibreChosenChart C σ hSmooth p).coordinate))
    (hb₁ : b₁ 0 = KaehlerDifferential.D ℂ _
      (affineSectionRestriction i₁ (complexFibreChosenChart C σ hSmooth q).coordinate))
    (z : ℂ) (hz : z ∈ ((complexFibrePrincipalChart C σ hSmooth p W i₀ a₀ hW₀ r).symm.trans
      (complexFibrePrincipalChart C σ hSmooth q W i₁ a₁ hW₁ r)).source) :
    complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i₀ a₀ hW₀ r z
      (b₀.repr (b₁ 0) 0) =
        deriv ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
          (complexFibreGlobalChartAt C σ hSmooth q)) z := by
  letI := complexFibrePrincipalChartPointModule C σ hSmooth p W i₀ a₀ hW₀ r z
  let l := complexFibrePrincipalChartKaehlerEvaluation C σ hSmooth p W i₀ a₀ hW₀ r z hz.1
  have h := congrArg l (rankOne_coordinate_smul b₀ (b₁ 0))
  rw [map_smul] at h
  change complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i₀ a₀ hW₀ r z
    (b₀.repr (b₁ 0) 0) * l (b₀ 0) = l (b₁ 0) at h
  have hl₀ : l (b₀ 0) = 1 := by
    rw [hb₀]
    exact complexFibrePrincipalChartKaehlerEvaluation_coordinate
      C σ hSmooth p W i₀ a₀ hW₀ r z hz.1
  have hl₁ : l (b₁ 0) =
      deriv ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
        (complexFibreGlobalChartAt C σ hSmooth q)) z := by
    rw [hb₁]
    exact complexFibrePrincipalChartKaehlerEvaluation_fullTransition
      C σ hSmooth p q W i₀ i₁ a₀ a₁ hW₀ hW₁ r z hz
  simpa only [hl₀, mul_one, hl₁] using h

/-- Original-premises construction of both literal algebraic coordinate
frames, through the same point of the actual analytic chart overlap. -/
theorem complexFibreGlobalTransition_exists_coordinateCotangentFrames
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (z : ℂ)
    (hz : z ∈ ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
      (complexFibreGlobalChartAt C σ hSmooth q)).source) :
    ∃ (Z : (complexFibre C σ).Opens)
      (i₀ : Z ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
      (i₁ : Z ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen)
      (a₀ : ComplexFibreChartSectionRing C σ hSmooth p)
      (a₁ : ComplexFibreChartSectionRing C σ hSmooth q)
      (hZ₀ : Z = (complexFibre C σ).basicOpen a₀)
      (hZ₁ : Z = (complexFibre C σ).basicOpen a₁)
      (r : ComplexFibreAffinePoint C σ Z)
      (b₀ b₁ : Module.Basis (Fin 1) (ComplexFibreOpenSectionRing C σ Z)
        (KaehlerDifferential ℂ (ComplexFibreOpenSectionRing C σ Z))),
      b₀ 0 = KaehlerDifferential.D ℂ _
        (affineSectionRestriction i₀ (complexFibreChosenChart C σ hSmooth p).coordinate) ∧
      b₁ 0 = KaehlerDifferential.D ℂ _
        (affineSectionRestriction i₁ (complexFibreChosenChart C σ hSmooth q).coordinate) ∧
      (complexFibrePrincipalChart C σ hSmooth p Z i₀ a₀ hZ₀ r) r = z ∧
      r ∈ (complexFibrePrincipalChart C σ hSmooth p Z i₀ a₀ hZ₀ r).source ∧
      r ∈ (complexFibrePrincipalChart C σ hSmooth q Z i₁ a₁ hZ₁ r).source ∧
      sectionEvaluation (complexFibreMap C σ) r (b₀.repr (b₁ 0) 0) =
        deriv ((complexFibreGlobalChartAt C σ hSmooth p).symm.trans
          (complexFibreGlobalChartAt C σ hSmooth q)) z := by
  obtain ⟨W, i₀, i₁, a₀, a₁, hW₀, hW₁, r, hanchor, hs₀, hs₁, _⟩ :=
    complexFibreGlobalChartAt_transition_exists_commonPrincipal C σ hSmooth p q z hz
  have hW : IsAffineOpen W := by
    rw [hW₀]
    exact (complexFibreChosenChart C σ hSmooth p).isAffineOpen.basicOpen a₀
  obtain ⟨c, rB, hrB, ⟨bB⟩⟩ := exists_affinePoint_principalKaehlerBasis
    (complexFibreMap C σ) (complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth) W hW r
  let B : (complexFibre C σ).Opens := (complexFibre C σ).basicOpen c
  have j : B ≤ W := (complexFibre C σ).basicOpen_le c
  have j₀ : B ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen := j.trans i₀
  have j₁ : B ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen := j.trans i₁
  obtain ⟨aB₀, haB₀⟩ := coordinateFrame_flatten_principal
    (complexFibreChosenChart C σ hSmooth p).isAffineOpen a₀ hW₀ c
  obtain ⟨aB₁, haB₁⟩ := coordinateFrame_flatten_principal
    (complexFibreChosenChart C σ hSmooth q).isAffineOpen a₁ hW₁ c
  have hB₀ : B = (complexFibre C σ).basicOpen aB₀ := haB₀.symm
  have hB₁ : B = (complexFibre C σ).basicOpen aB₁ := haB₁.symm
  let eB₀ := complexFibrePrincipalChart C σ hSmooth p B j₀ aB₀ hB₀ rB
  let eB₁ := complexFibrePrincipalChart C σ hSmooth q B j₁ aB₁ hB₁ rB
  have hmapB₀ := coordinateFrame_map_nested (complexFibreMap C σ) i₀ j rB r hrB
  have hmapB₁ := coordinateFrame_map_nested (complexFibreMap C σ) i₁ j rB r hrB
  have hsB₀ : rB ∈ eB₀.source := by
    change rB ∈ Set.univ ∧ mapOfLE (complexFibreMap C σ) j₀ rB ∈
      (complexFibreChosenChart C σ hSmooth p).chart.source
    refine ⟨Set.mem_univ _, ?_⟩
    rw [hmapB₀]
    exact hs₀.2
  have hsB₁ : rB ∈ eB₁.source := by
    change rB ∈ Set.univ ∧ mapOfLE (complexFibreMap C σ) j₁ rB ∈
      (complexFibreChosenChart C σ hSmooth q).chart.source
    refine ⟨Set.mem_univ _, ?_⟩
    rw [hmapB₁]
    exact hs₁.2
  have hanchorB : eB₀ rB = z := by
    change (complexFibreChosenChart C σ hSmooth p).chart
      (mapOfLE (complexFibreMap C σ) j₀ rB) = z
    rw [hmapB₀]
    exact hanchor
  let s₀ := affineSectionRestriction j₀ (complexFibreChosenChart C σ hSmooth p).coordinate
  let s₁ := affineSectionRestriction j₁ (complexFibreChosenChart C σ hSmooth q).coordinate
  have hc₀ := complexFibrePrincipalCoordinate_coefficient_ne_zero
    C σ hSmooth p B j₀ aB₀ hB₀ rB hsB₀ bB
  have hc₁ := complexFibrePrincipalCoordinate_coefficient_ne_zero
    C σ hSmooth q B j₁ aB₁ hB₁ rB hsB₁ bB
  obtain ⟨d, rZ, hrZ, bZ₀, bZ₁, hbZ₀, hbZ₁⟩ := exists_affinePoint_coordinateFrames
    (complexFibreMap C σ) B (hW.basicOpen c) rB bB s₀ s₁ hc₀ hc₁
  let Z : (complexFibre C σ).Opens := (complexFibre C σ).basicOpen d
  have k : Z ≤ B := (complexFibre C σ).basicOpen_le d
  have k₀ : Z ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen := k.trans j₀
  have k₁ : Z ≤ (complexFibreChosenChart C σ hSmooth q).affineOpen := k.trans j₁
  obtain ⟨aZ₀, haZ₀⟩ := coordinateFrame_flatten_principal
    (complexFibreChosenChart C σ hSmooth p).isAffineOpen aB₀ hB₀ d
  obtain ⟨aZ₁, haZ₁⟩ := coordinateFrame_flatten_principal
    (complexFibreChosenChart C σ hSmooth q).isAffineOpen aB₁ hB₁ d
  have hZ₀ : Z = (complexFibre C σ).basicOpen aZ₀ := haZ₀.symm
  have hZ₁ : Z = (complexFibre C σ).basicOpen aZ₁ := haZ₁.symm
  let eZ₀ := complexFibrePrincipalChart C σ hSmooth p Z k₀ aZ₀ hZ₀ rZ
  let eZ₁ := complexFibrePrincipalChart C σ hSmooth q Z k₁ aZ₁ hZ₁ rZ
  have hmapZ₀ := coordinateFrame_map_nested (complexFibreMap C σ) j₀ k rZ rB hrZ
  have hmapZ₁ := coordinateFrame_map_nested (complexFibreMap C σ) j₁ k rZ rB hrZ
  have hsZ₀ : rZ ∈ eZ₀.source := by
    change rZ ∈ Set.univ ∧ mapOfLE (complexFibreMap C σ) k₀ rZ ∈
      (complexFibreChosenChart C σ hSmooth p).chart.source
    refine ⟨Set.mem_univ _, ?_⟩
    rw [hmapZ₀]
    exact hsB₀.2
  have hsZ₁ : rZ ∈ eZ₁.source := by
    change rZ ∈ Set.univ ∧ mapOfLE (complexFibreMap C σ) k₁ rZ ∈
      (complexFibreChosenChart C σ hSmooth q).chart.source
    refine ⟨Set.mem_univ _, ?_⟩
    rw [hmapZ₁]
    exact hsB₁.2
  have hanchorZ : eZ₀ rZ = z := by
    change (complexFibreChosenChart C σ hSmooth p).chart
      (mapOfLE (complexFibreMap C σ) k₀ rZ) = z
    rw [hmapZ₀]
    exact hanchorB
  have hb₀ : bZ₀ 0 = KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ Z)
      (affineSectionRestriction k₀ (complexFibreChosenChart C σ hSmooth p).coordinate) := by
    change bZ₀ 0 = KaehlerDifferential.D ℂ _
      (affineSectionRestriction k (affineSectionRestriction j₀
        (complexFibreChosenChart C σ hSmooth p).coordinate)) at hbZ₀
    rw [coordinateFrame_restriction_nested] at hbZ₀
    exact hbZ₀
  have hb₁ : bZ₁ 0 = KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C σ Z)
      (affineSectionRestriction k₁ (complexFibreChosenChart C σ hSmooth q).coordinate) := by
    change bZ₁ 0 = KaehlerDifferential.D ℂ _
      (affineSectionRestriction k (affineSectionRestriction j₁
        (complexFibreChosenChart C σ hSmooth q).coordinate)) at hbZ₁
    rw [coordinateFrame_restriction_nested] at hbZ₁
    exact hbZ₁
  have hzG : z ∈ (eZ₀.symm.trans eZ₁).source := by
    change z ∈ eZ₀.target ∧ eZ₀.symm z ∈ eZ₁.source
    rw [← hanchorZ, eZ₀.left_inv hsZ₀]
    exact ⟨eZ₀.map_source hsZ₀, hsZ₁⟩
  have ht := complexFibreCoordinateFrame_transitionCoefficient C σ hSmooth p q
    Z k₀ k₁ aZ₀ aZ₁ hZ₀ hZ₁ rZ bZ₀ bZ₁ hb₀ hb₁ z hzG
  rw [complexFibrePrincipalChartEvaluationAlgHom_apply] at ht
  have hinv : eZ₀.symm z = rZ := by
    rw [← hanchorZ, eZ₀.left_inv hsZ₀]
  rw [hinv] at ht
  exact ⟨Z, k₀, k₁, aZ₀, aZ₁, hZ₀, hZ₁, rZ, bZ₀, bZ₁,
    hb₀, hb₁, hanchorZ, hsZ₀, hsZ₁, ht⟩

end ArithCoh.Archimedean
