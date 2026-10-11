import RequestProject.Archimedean.ComplexFibreIntrinsicLocalAdjunction
import RequestProject.Archimedean.ComplexFibreLocalAdjunctionChart

/-! Every point of the original complex fibre lies in an actual affine open
immersion whose coordinate ring carries the intrinsic determinant adjunction.
The chart and its point are constructed from the original projective cover
and the two principal refinements. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance intrinsicAdjunctionCoverSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

 theorem complexFibreCurveChartOpen_exists (x : complexFibre C σ) :
    ∃ i, x ∈ complexFibreCurveChartOpen C σ i := by
  have hx : C.embedding (complexFibreι C σ x) ∈
      ⨆ i, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i := by
    rw [ArithCoh.Projective.standardOpen_covers]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨i, hi⟩

 theorem complexFibre_exists_intrinsicAdjunctionChart
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (x : complexFibre C σ) :
    ∃ i : Fin (C.dimension + 1),
      ∃ a : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i),
      let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
      let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
      letI : Algebra A S :=
        (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)).hom.toAlgebra
      letI : Algebra ℂ S := affineSectionAlgebra (complexFibreMap C σ) _
      ∃ r : S, x ∈ Set.range (complexFibreLocalAdjunctionChartMap C σ i a r) ∧
        ∃ n : ℕ, n + 1 = C.dimension ∧
          let T := Localization (Submonoid.powers r)
          letI : Algebra ℂ T := ((algebraMap S T).comp (algebraMap ℂ S)).toAlgebra
          Nonempty (complexFibreIntrinsicAdjunctionType C σ i S T n) := by
  obtain ⟨i, hi⟩ := complexFibreCurveChartOpen_exists C σ x
  obtain ⟨a, hxa, hlocal⟩ :=
    complexFibre_exists_intrinsicLocalAdjunction C σ hSmooth i x hi
  let A := Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
  let S := Γ(complexFibre C σ, (complexFibre C σ).basicOpen a)
  letI : Algebra A S :=
    (affineSectionRestriction ((complexFibre C σ).basicOpen_le a)).hom.toAlgebra
  letI : Algebra ℂ S := affineSectionAlgebra (complexFibreMap C σ) _
  obtain ⟨p, hp, r, hr, n, hd, hJ⟩ := hlocal
  refine ⟨i, a, r, ?_, n, hd, hJ⟩
  rw [← hp]
  exact complexFibreLocalAdjunctionChart_mem_range C σ i a r p hr

end ArithCoh.Archimedean
