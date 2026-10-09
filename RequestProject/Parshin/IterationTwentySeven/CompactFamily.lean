import RequestProject.Parshin.IterationTwentySeven.DyadicCompact
import RequestProject.Parshin.IterationTwentyOne.FamilyGate

/-! Replaces independently postulated numerical error bounds by actual
compactness deductions. Stable lattice/model norm, residue and Noether
comparisons remain explicit geometric inputs. No new final inequality is
assumed, and no external classical theorem is installed as an axiom. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace ArithCoh.Parshin.IterationTwentySeven
open IterationTwentyOne HodgePatch
variable {X : Type*} [MeasurableSpace X]

def familyParameter (k : ℕ) : ℝ := (24*k+3:ℕ)

theorem familyParameter_ge_three (k : ℕ) : 3≤familyParameter k := by
  unfold familyParameter
  exact_mod_cast (by omega : 3≤24*k+3)

theorem reciprocal_in_compact_interval (k : ℕ) :
    (familyParameter k)⁻¹∈Set.Icc (0:ℝ) (1/3) := by
  have h := familyParameter_ge_three k
  constructor
  · positivity
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h

/-- Uniform finite-place bounds are deduced from continuous positive model
norms on the actual compact dyadic coset. Archimedean bounds are deduced from
positive continuous Gram determinants and continuous delta on [0,1/3]. -/
theorem compact_model_family_cost (mu : Measure X)
    (plane : ℕ → Fin 3 → X → ℂ) (frame : ℝ → Fin 3 → X → ℂ)
    (hodgeNorm boundaryNorm : ℤ_[2] → ℝ) (deltaModel : ℝ → ℝ)
    (hodgeContinuous : ContinuousOn hodgeNorm dyadicParameterSet)
    (hodgePositive : ∀ u∈dyadicParameterSet,0<hodgeNorm u)
    (boundaryContinuous : ContinuousOn boundaryNorm dyadicParameterSet)
    (boundaryPositive : ∀ u∈dyadicParameterSet,0<boundaryNorm u)
    (gramContinuous : ContinuousOn (fun s => (integralGram mu (frame s)).det.re)
      (Set.Icc (0:ℝ) (1/3)))
    (gramPositive : ∀ s∈Set.Icc (0:ℝ) (1/3),0<(integralGram mu (frame s)).det.re)
    (deltaContinuous : ContinuousOn deltaModel (Set.Icc (0:ℝ) (1/3)))
    (h W D delta : ℕ → ℝ) (c : ℝ)
    (residue : ∀ k i x,plane k i x=((familyParameter k)⁻¹:ℝ)*frame ((familyParameter k)⁻¹) i x)
    (heightComparison : ∀ k,h k= -Real.log (hodgeNorm ((24*k+3:ℕ):ℤ_[2])) -
      Real.log (integralGram mu (plane k)).det.re/2)
    (boundaryComparison : ∀ k,D k=oddBoundaryExpression (familyParameter k)-
      Real.log (boundaryNorm ((24*k+3:ℕ):ℤ_[2])))
    (deltaComparison : ∀ k,delta k=deltaModel ((familyParameter k)⁻¹))
    (noetherComparison : ∀ k,12*h k=W k+D k+delta k-c) :
    ∃ C : ℝ,∀ k,|(W k-3*D k)+68*Real.log (familyParameter k)|≤C := by
  obtain ⟨Cf,_,hf⟩ := dyadic_model_log_bound hodgeNorm hodgeContinuous hodgePositive
  obtain ⟨Ct,_,ht⟩ := dyadic_model_log_bound boundaryNorm boundaryContinuous boundaryPositive
  obtain ⟨Cg,_,hg⟩ := compact_positive_log_bound isCompact_Icc gramContinuous gramPositive
  obtain ⟨Cd,_,hd⟩ := compact_abs_bound isCompact_Icc deltaContinuous
  refine ⟨12*Cf+6*Cg+52*Real.log 9+4*Ct+Cd+|c|,?_⟩
  intro k
  have hi := reciprocal_in_compact_interval k
  apply family_cost_bound mu (plane k) (frame ((familyParameter k)⁻¹))
    (N:=familyParameter k) (finite:= -Real.log (hodgeNorm ((24*k+3:ℕ):ℤ_[2])))
    (Dodd:=oddBoundaryExpression (familyParameter k))
    (Dtwo:= -Real.log (boundaryNorm ((24*k+3:ℕ):ℤ_[2])))
    (Cfinite:=Cf) (Cgram:=Cg) (Ctwo:=Ct) (Cdelta:=Cd)
    (familyParameter_ge_three k) (residue k) (gramPositive _ hi) (hg _ hi)
    (heightComparison k) (by simpa only [abs_neg] using hf k) rfl
    (by rw [boundaryComparison];ring)
    (by simpa only [abs_neg] using ht k)
    (by rw [deltaComparison];exact hd _ hi) (noetherComparison k)

end ArithCoh.Parshin.IterationTwentySeven
