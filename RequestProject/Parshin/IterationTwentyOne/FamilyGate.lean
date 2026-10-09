import RequestProject.Parshin.IterationTwentyOne.HodgeScaling
import RequestProject.Parshin.IterationTwentyOne.BoundaryGrowth
import RequestProject.Parshin.IterationTwentyOne.GlobalLedger

/-! Composite realization gate. The actual integral producer removes the
N^-6 Gram factor as a hypothesis; the logarithmic boundary growth is proved.
The remaining compact metric, stable lattice, odd-node and Noether inputs
are independently named. This is a conditional family theorem. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace ArithCoh.Parshin.IterationTwentyOne
open HodgePatch

variable {X : Type*} [MeasurableSpace X]

theorem family_cost_bound (mu : Measure X) (plane weighted : Fin 3→X→ℂ)
    {N h W D Dodd Dtwo finite delta c Cfinite Cgram Ctwo Cdelta : ℝ}
    (hN : 3≤N)
    (hResidue : ∀ i x, plane i x=(N⁻¹:ℝ)*weighted i x)
    (hWeightedPositive : 0<(integralGram mu weighted).det.re)
    (hWeightedLog : |Real.log (integralGram mu weighted).det.re|≤Cgram)
    (hIntegralHodge : h=finite-Real.log (integralGram mu plane).det.re/2)
    (hFinite : |finite|≤Cfinite)
    (hOddRealization : Dodd=oddBoundaryExpression N)
    (hBoundarySplit : D=Dodd+Dtwo) (hTwo : |Dtwo|≤Ctwo)
    (hDelta : |delta|≤Cdelta) (hNoether : 12*h=W+D+delta-c) :
    |(W-3*D)+68*Real.log N|≤
      12*Cfinite+6*Cgram+52*Real.log 9+4*Ctwo+Cdelta+|c| := by
  have hg := actual_residue_gram_scaling mu N hResidue
  have hh := height_frame_scaling (by linarith : 0<N) hWeightedPositive hg hIntegralHodge
  have hheight : |h-3*Real.log N|≤Cfinite+Cgram/2 := by
    obtain ⟨hf1,hf2⟩ := abs_le.mp hFinite
    obtain ⟨hg1,hg2⟩ := abs_le.mp hWeightedLog
    apply abs_le.mpr;constructor <;> linarith
  have hboundary := boundary_from_odd_places hN hOddRealization hBoundarySplit hTwo
  have hb := noether_error_bound hNoether hheight hboundary hDelta
  convert hb using 1 <;> ring

end ArithCoh.Parshin.IterationTwentyOne
