module

public import RequestProject.Archimedean.ThetaFamily.AbelPeriodQuotient
public import RequestProject.Archimedean.ThetaFamily.AbelAnchoredLocalLift

/-! The path-independent map into the actual period quotient. Every value is
computed by the original path integral, and its local lift is the already
constructed base-path-normalized primitive. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Module Submodule
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelPeriodMapPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Two paths with the same endpoints differ by a genuine based-loop period. -/
theorem abelPathIntegral_quotient_eq {p q : ComplexRationalPoint C σ}
    (γ δ : Path p q) :
    abelPeriodProjection C σ hSmooth p
        (abelDualToNormedEquiv C σ hSmooth (abelPathIntegral C σ hSmooth γ)) =
      abelPeriodProjection C σ hSmooth p
        (abelDualToNormedEquiv C σ hSmooth (abelPathIntegral C σ hSmooth δ)) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply (mem_abelNormedIntegralPeriods_iff C σ hSmooth p _).mpr
  refine ⟨γ.trans δ.symm, ?_⟩
  rw [abelPathIntegral_trans, abelPathIntegral_symm, map_add, map_neg, sub_eq_add_neg]

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- The actual Abel map based at p, defined by a genuine path integral modulo
the entire actual period group. -/
def abelPeriodMap (p q : ComplexRationalPoint C σ) : AbelPeriodTorus C σ hSmooth p :=
  letI := connectedComplexFibre_pathConnectedSpace C σ hSmooth
  abelPeriodProjection C σ hSmooth p
    (abelDualToNormedEquiv C σ hSmooth
      (abelPathIntegral C σ hSmooth (PathConnectedSpace.somePath p q)))

/-- The value can be computed using any actual path to the endpoint. -/
theorem abelPeriodMap_eq_path (p q : ComplexRationalPoint C σ) (γ : Path p q) :
    abelPeriodMap C σ hSmooth p q =
      abelPeriodProjection C σ hSmooth p
        (abelDualToNormedEquiv C σ hSmooth (abelPathIntegral C σ hSmooth γ)) := by
  letI := connectedComplexFibre_pathConnectedSpace C σ hSmooth
  exact abelPathIntegral_quotient_eq C σ hSmooth (PathConnectedSpace.somePath p q) γ

@[simp] theorem abelPeriodMap_base (p : ComplexRationalPoint C σ) :
    abelPeriodMap C σ hSmooth p p = 0 := by
  rw [abelPeriodMap_eq_path C σ hSmooth p p (Path.refl p), abelPathIntegral_refl,
    map_zero, map_zero]

/-- The quotient map has exactly the previously checked anchored local lift. -/
theorem abelPeriodMap_eq_anchoredLocalLift (p : ComplexRationalPoint C σ)
    (D : AbelChartDisk C σ hSmooth) (q : D.domain C σ hSmooth) :
    abelPeriodMap C σ hSmooth p q.val =
      abelPeriodProjection C σ hSmooth p
        (abelDualToNormedEquiv C σ hSmooth (anchoredLocalAbelLift C σ hSmooth p D q)) := by
  rw [anchoredLocalAbelLift_eq_anchoredPath]
  exact abelPeriodMap_eq_path C σ hSmooth p q.val (D.anchoredPath C σ hSmooth p q)

end ArithCoh.Archimedean.ThetaFamily
