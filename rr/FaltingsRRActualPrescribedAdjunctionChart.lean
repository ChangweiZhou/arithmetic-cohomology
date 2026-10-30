import FaltingsRRActualGlobalAtlasExistence

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Curves ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Archimedean.AffineSchemePoint
open ArithCoh.Jorgenson.OmegaAdjKaehler
namespace RootPrescribedAdjunction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}

/-- The actual adjunction chart can be chosen on the supplied original
Cartier ambient affine neighbourhood, preserving its marked equation/frame data. -/
theorem exists_actual_prescribed_adjunctionChart
    (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    (V : (space (𝓞 K) C.dimension).Opens) (hV : IsAffineOpen V)
    (hj : V ≤ C.regularImmersion.U j)
    (ha : V ≤ standardOpen (𝓞 K) C.dimension a)
    (hcV : c.val default ∈ fibreOpen C σ V) :
    ∃ D : AdjunctionChart C σ hSmooth c, D.j = j ∧ D.a = a ∧ D.V = V := by
  obtain ⟨g,hg,hcg⟩ := (fibreOpen_isAffine C σ V hV).exists_basicOpen_le
    ⟨_,cotangentFrameDom_mem C.toProjectiveFlatRelativeCurve σ hSmooth c⟩ hcV
  let Z := (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen g
  have hZ : IsAffineOpen Z := (fibreOpen_isAffine C σ V hV).basicOpen g
  have hφ := hg.trans (cotangentFrameDom_le C.toProjectiveFlatRelativeCurve σ hSmooth c)
  obtain ⟨δ,hδ⟩ := exists_isAdjunctionDerivation C σ j a hV hj ha g
  let q := complexRationalPointLift C.toProjectiveFlatRelativeCurve σ Z c hcg
  have hn := actual_adjunction_coordinate_ne_zero C σ V hV g q j a hj ha
    (coordinateDifferentialBasis C.toProjectiveFlatRelativeCurve σ hSmooth c Z hZ hg)
    _ (coordinateDifferentialBasis_apply C.toProjectiveFlatRelativeCurve σ hSmooth c Z hZ hg) δ hδ
  change toAffineComplexPoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ) hZ q _ ≠ 0 at hn
  rw [toAffineComplexPoint_apply] at hn
  have hm := (sectionEvaluation_ne_zero_iff_mem_basicOpen
    (complexFibreMap C.toProjectiveFlatRelativeCurve σ) q _).mp hn
  have hq : q.val ≫ Z.ι = c.val := congrArg Subtype.val
    (complexRationalPointLift_inclusion C.toProjectiveFlatRelativeCurve σ Z c hcg)
  rw [hq] at hm
  exact ⟨⟨j,a,V,hV,hj,ha,g,hφ,δ,hδ,hm⟩,rfl,rfl,rfl⟩

end RootPrescribedAdjunction
