import RequestProject.Archimedean.ComplexFibrePrincipalCartierPositivity

/-! Literal pole identification on the original principal chart, before any
Green or spectral input. The retained chosen chart is centered at zero. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance principalCartierPoleSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W
variable (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (h0 : (0 : ℂ) ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

include h0 in
/-- The principal inverse at zero is the original scheme-valued pole. -/
theorem complexFibrePrincipalCartierPoint_zero :
    complexFibrePrincipalCartierPoint C σ hSmooth p W i a hW r 0 = p.val := by
  let e := complexFibreChosenChart C σ hSmooth p
  let ψ := complexFibrePrincipalChart C σ hSmooth p W i a hW r
  have hi := AffineSchemePoint.mapOfLE_restrictChart_symm (complexFibreMap C σ) i
    (AffineSchemePoint.isOpenEmbedding_mapOfLE_of_eq_basicOpen (complexFibreMap C σ)
      e.isAffineOpen a i hW) r e.chart h0
  change AffineSchemePoint.mapOfLE (complexFibreMap C σ) i (ψ.symm 0) = e.chart.symm 0 at hi
  have hc : e.chart.symm 0 = e.center := by
    rw [← e.map_center]
    exact e.chart.left_inv e.mem_source
  change (ψ.symm 0).val ≫ W.ι = p.val
  calc
    _ = (AffineSchemePoint.mapOfLE (complexFibreMap C σ) i (ψ.symm 0)).val ≫
        e.affineOpen.ι := (AffineSchemePoint.mapOfLE_comp_ι (complexFibreMap C σ) i (ψ.symm 0)).symm
    _ = e.center.val ≫ e.affineOpen.ι := by rw [hi, hc]
    _ = p.val := congrArg (fun q : ComplexRationalPoint C σ => q.val) e.anchor

include h0 in
/-- The analytic evaluation kernel at the pole is the actual original
point ideal, on the original principal open. -/
theorem complexFibrePrincipalCartier_kernel_zero :
    RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth p W i a hW r 0).toRingHom =
      p.val.ker.ideal (complexFibrePrincipalCartierOpen C σ hSmooth p W a hW) := by
  rw [complexFibrePrincipalCartierPoint_kernel,
    complexFibrePrincipalCartierPoint_zero C σ hSmooth p W i a hW r h0]

end ArithCoh.Archimedean
