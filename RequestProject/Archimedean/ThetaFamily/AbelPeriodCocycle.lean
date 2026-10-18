module

public import RequestProject.Archimedean.ThetaFamily.AbelAnchoredLocalLift

/-!
# The actual period-valued overlap cocycle

Base-path-normalized local Abel lifts differ by integrals of genuine based
loops. Their differences therefore take values in the actual integer-period
module. The cocycle identities are literal telescoping equalities, and the
transition is constant along any actual path contained in the overlap.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelPeriodCocyclePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- The original local lift has the checked integral as its endpoint increment. -/
theorem anchoredLocalAbelLift_increment (p : ComplexRationalPoint C σ)
    (D : AbelChartDisk C σ hSmooth) (x y : D.domain C σ hSmooth)
    (γ : Path x.val y.val) (hγ : range γ ⊆ D.domain C σ hSmooth) :
    anchoredLocalAbelLift C σ hSmooth p D y - anchoredLocalAbelLift C σ hSmooth p D x =
      abelPathIntegral C σ hSmooth γ := by
  rw [abelPathIntegral_eq_chartIncrement C σ hSmooth γ D hγ]
  unfold anchoredLocalAbelLift localAbelChartIncrement
  abel

/-- A genuine period, with the actual loop representative proved from the lifts. -/
def abelPeriodTransition (p : ComplexRationalPoint C σ)
    (D E : AbelChartDisk C σ hSmooth)
    (q : ↥(D.domain C σ hSmooth ∩ E.domain C σ hSmooth)) : abelIntegralPeriods C σ hSmooth p :=
  ⟨anchoredLocalAbelLift C σ hSmooth p E ⟨q.val, q.property.2⟩ -
    anchoredLocalAbelLift C σ hSmooth p D ⟨q.val, q.property.1⟩, by
    apply (mem_abelIntegralPeriods_iff C σ hSmooth p _).mpr
    refine ⟨(E.anchoredPath C σ hSmooth p ⟨q.val, q.property.2⟩).trans
      (D.anchoredPath C σ hSmooth p ⟨q.val, q.property.1⟩).symm, ?_⟩
    rw [abelPathIntegral_trans, abelPathIntegral_symm,
      ← anchoredLocalAbelLift_eq_anchoredPath, ← anchoredLocalAbelLift_eq_anchoredPath]
    rfl⟩

@[simp] theorem abelPeriodTransition_coe (p : ComplexRationalPoint C σ)
    (D E : AbelChartDisk C σ hSmooth)
    (q : ↥(D.domain C σ hSmooth ∩ E.domain C σ hSmooth)) :
    (abelPeriodTransition C σ hSmooth p D E q :
      ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ) =
      anchoredLocalAbelLift C σ hSmooth p E ⟨q.val, q.property.2⟩ -
        anchoredLocalAbelLift C σ hSmooth p D ⟨q.val, q.property.1⟩ := rfl

@[simp] theorem abelPeriodTransition_self (p : ComplexRationalPoint C σ)
    (D : AbelChartDisk C σ hSmooth) (q : ↥(D.domain C σ hSmooth ∩ D.domain C σ hSmooth)) :
    abelPeriodTransition C σ hSmooth p D D q = 0 := by
  apply Subtype.ext
  change _ - _ = 0
  exact sub_self _

theorem abelPeriodTransition_swap (p : ComplexRationalPoint C σ)
    (D E : AbelChartDisk C σ hSmooth)
    (q : ↥(D.domain C σ hSmooth ∩ E.domain C σ hSmooth)) :
    abelPeriodTransition C σ hSmooth p E D ⟨q.val, q.property.2, q.property.1⟩ =
      -abelPeriodTransition C σ hSmooth p D E q := by
  apply Subtype.ext
  change _ - _ = -(_ - _)
  abel

theorem abelPeriodTransition_cocycle (p : ComplexRationalPoint C σ)
    (D E F : AbelChartDisk C σ hSmooth) (q : ComplexRationalPoint C σ)
    (hD : q ∈ D.domain C σ hSmooth) (hE : q ∈ E.domain C σ hSmooth)
    (hF : q ∈ F.domain C σ hSmooth) :
    abelPeriodTransition C σ hSmooth p D F ⟨q, hD, hF⟩ =
      abelPeriodTransition C σ hSmooth p D E ⟨q, hD, hE⟩ +
        abelPeriodTransition C σ hSmooth p E F ⟨q, hE, hF⟩ := by
  apply Subtype.ext
  change _ - _ = (_ - _) + (_ - _)
  abel

/-- Transitions are constant along every actual path inside the overlap. -/
theorem abelPeriodTransition_eq_of_path (p : ComplexRationalPoint C σ)
    (D E : AbelChartDisk C σ hSmooth)
    (x y : ↥(D.domain C σ hSmooth ∩ E.domain C σ hSmooth))
    (γ : Path x.val y.val)
    (hγ : range γ ⊆ D.domain C σ hSmooth ∩ E.domain C σ hSmooth) :
    abelPeriodTransition C σ hSmooth p D E y =
      abelPeriodTransition C σ hSmooth p D E x := by
  have hD := anchoredLocalAbelLift_increment C σ hSmooth p D
    ⟨x.val, x.property.1⟩ ⟨y.val, y.property.1⟩ γ (fun _ h => (hγ h).1)
  have hE := anchoredLocalAbelLift_increment C σ hSmooth p E
    ⟨x.val, x.property.2⟩ ⟨y.val, y.property.2⟩ γ (fun _ h => (hγ h).2)
  apply Subtype.ext
  change _ - _ = _ - _
  exact sub_eq_sub_iff_sub_eq_sub.mp (hE.trans hD.symm)

end ArithCoh.Archimedean.ThetaFamily
