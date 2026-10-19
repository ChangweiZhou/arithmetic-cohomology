import RequestProject.Archimedean.OrderedFamily.ComplexOrderedQuotient

/-!
# The actual ordered parameter fibre and its graph square

The fibre map is the literal product lift of the original complex curve and
an actual complex parameter. Each graph pulls back to the corresponding
original complex point as a cartesian square. This is geometric input for
the inclusion-normalized graph-ideal comparison, not yet that comparison.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ r).left)
    (hb : b ≫ (orderedParameters C σ r).hom = 𝟙 _)

/-- The point selected by an actual ordered parameter coordinate. -/
def orderedFibrePoint (i : Fin r) : ComplexRationalPoint C σ :=
  ⟨b ≫ orderedParameterPoint C σ r i, by
    rw [Category.assoc, orderedParameterPoint_over, hb]⟩

/-- The actual whole-curve fibre map into the ordered total space. -/
def orderedFibreMap : complexFibre C σ ⟶ orderedTotal C σ r :=
  pullback.lift (𝟙 _) (complexFibreMap C σ ≫ b) (by
    rw [Category.id_comp, Category.assoc, hb, Category.comp_id])

@[reassoc] theorem orderedFibreMap_first :
    orderedFibreMap C σ r b hb ≫
      pullback.fst (complexFibreMap C σ) (orderedParameters C σ r).hom = 𝟙 _ :=
  pullback.lift_fst _ _ _

@[reassoc] theorem orderedFibreMap_projection :
    orderedFibreMap C σ r b hb ≫ orderedProjection C σ r =
      complexFibreMap C σ ≫ b :=
  pullback.lift_snd _ _ _

/-- The literal original point and the literal graph use the same fibre map. -/
theorem orderedFibrePoint_graph (i : Fin r) :
    (orderedFibrePoint C σ r b hb i).val ≫ orderedFibreMap C σ r b hb =
      b ≫ graphOver (complexFibreMap C σ) (orderedParameterPoint C σ r i)
        (orderedParameterPoint_over C σ r i) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, orderedFibreMap_first, graphOver_fst,
      Category.comp_id, orderedFibrePoint]
  · simp only [Category.assoc, orderedFibreMap_projection, graphOver_snd,
      Category.comp_id]
    rw [← Category.assoc, (orderedFibrePoint C σ r b hb i).property,
      Category.id_comp]

/-- The actual graph section restricts to the original complex point on the
whole parameter fibre. No module base-change or kernel preservation is assumed. -/
theorem orderedFibrePoint_graph_isPullback (i : Fin r) :
    IsPullback (orderedFibrePoint C σ r b hb i).val b
      (orderedFibreMap C σ r b hb)
      (graphOver (complexFibreMap C σ) (orderedParameterPoint C σ r i)
        (orderedParameterPoint_over C σ r i)) := by
  let f := complexFibreMap C σ
  let j := orderedFibreMap C σ r b hb
  let s := graphOver f (orderedParameterPoint C σ r i)
    (orderedParameterPoint_over C σ r i)
  let q := orderedFibrePoint C σ r b hb i
  have hsq : q.val ≫ j = b ≫ s := orderedFibrePoint_graph C σ r b hb i
  have hsnd (c : PullbackCone j s) : (c.fst ≫ f) ≫ b = c.snd := by
    have h := congrArg (fun z => z ≫ orderedProjection C σ r) c.condition
    simpa only [j, s, f, orderedProjection, Category.assoc, orderedFibreMap_projection,
      graphOver_snd, Category.comp_id] using h
  have hfst (c : PullbackCone j s) : c.fst = c.snd ≫ orderedParameterPoint C σ r i := by
    have h := congrArg
      (fun z => z ≫ pullback.fst f (orderedParameters C σ r).hom) c.condition
    simpa only [j, s, f, Category.assoc, orderedFibreMap_first,
      graphOver_fst, Category.comp_id] using h
  apply IsPullback.of_isLimit (c := PullbackCone.mk q.val b hsq)
  refine PullbackCone.IsLimit.mk hsq (fun c => c.fst ≫ f) ?_ hsnd ?_
  · intro c
    change (c.fst ≫ f) ≫ (b ≫ orderedParameterPoint C σ r i) = c.fst
    rw [← Category.assoc, hsnd c, ← hfst c]
  · intro c m hm _
    have h := congrArg (fun z => z ≫ f) hm
    simpa only [Category.assoc, q, f,
      (orderedFibrePoint C σ r b hb i).property, Category.comp_id] using h

end ArithCoh.Archimedean.ThetaFamily
