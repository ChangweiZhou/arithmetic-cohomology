import RequestProject.Archimedean.ThetaFamily.OrderedGraphAffineIdealComparison
import RequestProject.Archimedean.ThetaFamily.OrderedGraphOffPoint
import RequestProject.RelativeCanonical.LocalIsomorphismCore

/-!
# Inclusion-normalized original graph ideal on the whole parameter fibre

One actual affine curve neighborhood of the selected original point and
its original point complement cover the whole complex curve. On every
subopen of the first, the literal global map is bijective by the actual
affine restriction isomorphism. On every subopen of the second, it is
bijective by the original support-complement comparison. The accepted
sheaf cover criterion therefore proves that same global map invertible.

The public global theorem constructs its chart internally. The final
isomorphism is exactly asIso of the existing OriginalClosedIdealPullbackMap,
so its forward map retains the original inclusion normalization. No tensor
of coefficient lines or insertion-sequence comparison is asserted here.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion.OffSupportSections

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _) (i : Fin n)

local notation "X" => complexFibre C σ
local notation "f" => complexFibreMap C σ
local notation "j" => orderedFibreMap C σ n b hb
local notation "q" => (Subtype.val (orderedFibrePoint C σ n b hb i) :
  Spec (CommRingCat.of ℂ) ⟶ complexFibre C σ)
local notation "s" => graphOver (complexFibreMap C σ)
  (orderedParameterPoint C σ n i) (orderedParameterPoint_over C σ n i)

private instance fibreGraphClosed : IsClosedImmersion s := by
  letI : IsProper f := complexFibreMap_isProper C σ
  exact familySection_closed (orderedProjection C σ n)
    ⟨s, graphOver_snd f (orderedParameterPoint C σ n i)
      (orderedParameterPoint_over C σ n i)⟩

private instance fibrePointClosed : IsClosedImmersion q := by
  letI : IsProper f := complexFibreMap_isProper C σ
  exact familySection_closed f (orderedFibrePoint C σ n b hb i)

/-- The affine comparison gives bijectivity on every original subopen of
the selected chart, not merely on the affine chart's top sections. -/
theorem orderedIdealPullback_bijective_on_affine
    (d : OrderedGraphAffineChart.Data C σ n i b)
    (W : (X).Opens) (hW : W ≤ d.curveOpen) :
    Function.Bijective
      ((originalClosedIdealPullbackMap q b j s
        (orderedFibrePoint_graph C σ n b hb i)).app W) := by
  letI := OrderedGraphAffineChart.orderedIdealPullback_restrict_isIso d hb
  have himage : d.curveAffine.fromSpec ''ᵁ
      (d.curveAffine.fromSpec ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, d.curveAffine.opensRange_fromSpec,
      inf_eq_right.mpr hW]
  rw [← himage]
  change Function.Bijective
    (((Scheme.Modules.restrictFunctor d.curveAffine.fromSpec).map
      (originalClosedIdealPullbackMap q b j s
        (orderedFibrePoint_graph C σ n b hb i))).app
          (d.curveAffine.fromSpec ⁻¹ᵁ W))
  exact ConcreteCategory.bijective_of_isIso _

/-- The single original ideal map is an isomorphism on the whole genuine
parameter fibre. The actual chart is constructed inside this theorem. -/
theorem orderedGraphIdealFibreMap_isIso :
    IsIso (originalClosedIdealPullbackMap q b j s
      (orderedFibrePoint_graph C σ n b hb i)) := by
  classical
  let d := OrderedGraphAffineChart.chooseData C σ n i b
  let U : Bool → (X).Opens := fun k =>
    if k then d.curveOpen else complementOpen q
  have hU : (⨆ k, U k) = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ Set.range q
    · obtain ⟨z, rfl⟩ := hx
      apply TopologicalSpace.Opens.mem_iSup.mpr
      refine ⟨true, ?_⟩
      change q z ∈ d.curveOpen
      simpa only [Subsingleton.elim z (default : Spec (CommRingCat.of ℂ))] using
        (OrderedGraphAffineChart.curve_mem d)
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, hx⟩
  apply sheafMap_isIso_of_cover U hU
  intro k W hW
  cases k with
  | false => exact orderedIdealPullback_bijective_offPoint C σ n b hb i W hW
  | true => exact orderedIdealPullback_bijective_on_affine C σ n b hb i d W hW

/-- The normalized whole-fibre comparison has exactly the existing global
kernel-lift map as its forward map. -/
def orderedGraphIdealFibreIso :
    (Scheme.Modules.pullback j).obj (s).ker.toModules ≅ (q).ker.toModules := by
  letI := orderedGraphIdealFibreMap_isIso C σ n b hb i
  exact asIso (originalClosedIdealPullbackMap q b j s
    (orderedFibrePoint_graph C σ n b hb i))

theorem orderedGraphIdealFibreIso_hom :
    (orderedGraphIdealFibreIso C σ n b hb i).hom =
      originalClosedIdealPullbackMap q b j s
        (orderedFibrePoint_graph C σ n b hb i) := rfl

/-- The comparison retains the original ideal inclusions and the actual
pullback-unit map, with no independently supplied normalization. -/
theorem orderedGraphIdealFibreIso_inclusion :
    (orderedGraphIdealFibreIso C σ n b hb i).hom ≫ (q).ker.toModulesι =
      (Scheme.Modules.pullback j).map (s).ker.toModulesι ≫ (pullbackUnitIso j).hom := by
  rw [orderedGraphIdealFibreIso_hom]
  exact originalClosedIdealPullbackMap_inclusion q b j s
    (orderedFibrePoint_graph C σ n b hb i)

end ArithCoh.Archimedean.ThetaFamily
