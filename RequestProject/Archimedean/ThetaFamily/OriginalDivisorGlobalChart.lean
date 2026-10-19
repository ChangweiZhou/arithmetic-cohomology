import RequestProject.Archimedean.ThetaFamily.OneGraphQuotient
import RequestProject.Archimedean.ThetaFamily.ChosenChartDivisorLine
import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalSliceMaps

/-!
# The original global divisor family and its actual affine diagonal chart


The family lives on the genuine self-product of `complexFibre C σ` over
`Spec ℂ`. Its moving factor is the dual of the original diagonal ideal,
and its fixed factor is the pullback of the original point ideal along the
first projection. The orientation is O(q-p).

The affine tensor chart maps to that genuine self-product through the
literal `pullbackSpecIso` and the two original chosen-chart open immersions.
The diagonal square is proved cartesian from its universal property. The
final theorem is an equality of actual affine ideal sections. It is the
geometric input for, and does NOT assert, the subsequent module-sheaf
restriction isomorphism, inner-family comparison, or fibre comparison.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The original global family O(Δ-pr₁⁻¹(p)), with its parameter on the
second factor. Neither factor is replaced by a locally chosen scalar line. -/
def originalDivisorGlobalFamily (p : ComplexRationalPoint C σ) :
    (oneGraphTotal (complexFibreMap C σ)).Modules :=
  sheafTensor
    (Scheme.Modules.dual (oneGraphSection (complexFibreMap C σ)).ker.toModules)
    ((Scheme.Modules.pullback (oneGraphFirst (complexFibreMap C σ))).obj
      p.val.ker.toModules)

/-- A mono chart induces a cartesian diagonal square. This is proved from
the literal pullback universal property, not from an ideal comparison. -/
private theorem diagonalChart_isPullback {U X S : Scheme.{0}}
    (j : U ⟶ X) [Mono j] (g : U ⟶ S) (f : X ⟶ S)
    (h : g = j ≫ f) :
    IsPullback (pullback.diagonal g) j
      (pullback.map g g f f j j (𝟙 S) (by simpa using h) (by simpa using h))
      (pullback.diagonal f) := by
  let J := pullback.map g g f f j j (𝟙 S)
    (by simpa using h) (by simpa using h)
  have hw : pullback.diagonal g ≫ J = j ≫ pullback.diagonal f := by
    apply pullback.hom_ext <;> simp [J]
  apply IsPullback.of_isLimit (c := PullbackCone.mk (pullback.diagonal g) j hw)
  refine PullbackCone.IsLimit.mk _
    (fun s => s.fst ≫ pullback.fst g g) ?_ ?_ ?_
  · intro s
    have hfst : s.fst ≫ pullback.fst g g ≫ j = s.snd := by
      have hs := congrArg (fun k => k ≫ pullback.fst f f) s.condition
      simpa [J, Category.assoc] using hs
    have hsnd : s.fst ≫ pullback.snd g g ≫ j = s.snd := by
      have hs := congrArg (fun k => k ≫ pullback.snd f f) s.condition
      simpa [J, Category.assoc] using hs
    apply pullback.hom_ext
    · simp
    · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      apply (cancel_mono j).1
      simpa only [Category.assoc] using hfst.trans hsnd.symm
  · intro s
    have hs := congrArg (fun k => k ≫ pullback.fst f f) s.condition
    simpa [J, Category.assoc] using hs
  · intro s m hm₁ hm₂
    have hm := congrArg (fun k => k ≫ pullback.fst g g) hm₁
    simpa only [Category.assoc, pullback.diagonal_fst, Category.comp_id] using hm

namespace ChosenChartProduct

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "A" => SectionRing C σ hSmooth p
local notation "f" => complexFibreMap C σ

local instance globalChartSectionAlgebra : Algebra ℂ A :=
  affineSectionAlgebra f (d).affineOpen

/-- The affine scalar map has the original complex-fibre origin. -/
theorem affineStructure_eq_fromSpec :
    affineStructure C σ hSmooth p = ((complexFibreChosenChart C σ hSmooth p).isAffineOpen.fromSpec) ≫ f := by
  change Spec.map (affineSectionScalarMap f (d).affineOpen) = ((complexFibreChosenChart C σ hSmooth p).isAffineOpen.fromSpec) ≫ f
  exact spec_affineSectionScalarMap f (d).affineOpen (d).isAffineOpen

/-- The literal tensor spectrum embeds into the genuine global self-product. -/
def tensorToOneGraph : tensorScheme C σ hSmooth p ⟶ oneGraphTotal f :=
  (pullbackSpecIso ℂ A A).inv ≫
    pullback.map (affineStructure C σ hSmooth p) (affineStructure C σ hSmooth p)
      f f ((complexFibreChosenChart C σ hSmooth p).isAffineOpen.fromSpec) ((complexFibreChosenChart C σ hSmooth p).isAffineOpen.fromSpec) (𝟙 _)
      (by simpa only [Category.comp_id] using affineStructure_eq_fromSpec C σ hSmooth p)
      (by simpa only [Category.comp_id] using affineStructure_eq_fromSpec C σ hSmooth p)

instance tensorToOneGraph_isOpenImmersion :
    IsOpenImmersion (tensorToOneGraph C σ hSmooth p) := by
  dsimp only [tensorToOneGraph]
  infer_instance

/-- Both global projections retain their actual affine first/second factors. -/
theorem tensorToOneGraph_first :
    tensorToOneGraph C σ hSmooth p ≫ oneGraphFirst f =
      (pullbackSpecIso ℂ A A).inv ≫
        pullback.fst (affineStructure C σ hSmooth p) (affineStructure C σ hSmooth p) ≫ ((complexFibreChosenChart C σ hSmooth p).isAffineOpen.fromSpec) := by
  simp only [tensorToOneGraph, oneGraphFirst, Category.assoc, pullback.map, pullback.lift_fst]

theorem tensorToOneGraph_projection :
    tensorToOneGraph C σ hSmooth p ≫ oneGraphProjection f =
      tensorProjection C σ hSmooth p ≫ ((complexFibreChosenChart C σ hSmooth p).isAffineOpen.fromSpec) := by
  rw [tensorProjection_eq]
  simp only [tensorToOneGraph, oneGraphProjection, Category.assoc, pullback.map, pullback.lift_snd]

/-- The literal affine diagonal maps to the original global diagonal. -/
theorem tensorDiagonal_toOneGraph :
    tensorDiagonal C σ hSmooth p ≫ tensorToOneGraph C σ hSmooth p =
      ((complexFibreChosenChart C σ hSmooth p).isAffineOpen.fromSpec) ≫ oneGraphSection f := by
  rw [tensorDiagonal_eq]
  apply pullback.hom_ext <;>
    simp [tensorToOneGraph, oneGraphSection, Category.assoc]

/-- The local diagonal is the actual open base change of the global one. -/
theorem tensorDiagonal_oneGraph_isPullback :
    IsPullback (tensorDiagonal C σ hSmooth p) ((complexFibreChosenChart C σ hSmooth p).isAffineOpen.fromSpec)
      (tensorToOneGraph C σ hSmooth p) (oneGraphSection f) := by
  have h := diagonalChart_isPullback ((complexFibreChosenChart C σ hSmooth p).isAffineOpen.fromSpec) (affineStructure C σ hSmooth p) f
    (affineStructure_eq_fromSpec C σ hSmooth p)
  refine h.of_iso (Iso.refl _) (pullbackSpecIso ℂ A A)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simpa only [Iso.refl_hom, Category.id_comp] using
      (tensorDiagonal_eq C σ hSmooth p).symm
  · simp
  · simp only [Iso.refl_hom, Category.comp_id, tensorToOneGraph,
      Iso.hom_inv_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl

/-- Actual affine sections of the global diagonal ideal restrict to the
literal tensor-diagonal ideal. No ideal equality is a consumer hypothesis. -/
theorem tensorDiagonal_oneGraph_ideal
    (W : (tensorScheme C σ hSmooth p).affineOpens) :
    (tensorDiagonal C σ hSmooth p).ker.ideal W =
      ((oneGraphSection f).ker.ideal
        ⟨tensorToOneGraph C σ hSmooth p ''ᵁ W,
          W.2.image_of_isOpenImmersion (tensorToOneGraph C σ hSmooth p)⟩).comap
        ((tensorToOneGraph C σ hSmooth p).appIso W).inv.hom := by
  letI : IsProper f := complexFibreMap_isProper C σ
  exact Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    (oneGraphSection f) (tensorDiagonal C σ hSmooth p) ((complexFibreChosenChart C σ hSmooth p).isAffineOpen.fromSpec)
    (tensorToOneGraph C σ hSmooth p)
    (tensorDiagonal_oneGraph_isPullback C σ hSmooth p) W

end ChosenChartProduct
end ArithCoh.Archimedean.ThetaFamily
