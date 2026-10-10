module

public import RequestProject.Archimedean.HeatPositiveMellinDirichlet
public import RequestProject.Archimedean.HeatTwoTermMellinIdentity

/-! Construct the zeta continuation from spectral control and a genuine
two-term positive-power heat expansion. The positive Dirichlet series,
regular value at zero, differentiability there and pole residue are all
derived from the explicit Mellin formula. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Archimedean.HeatZetaBridge

variable {ι : Type*} {eigenvalue : ι → ℝ}

def constructedZetaContinuation (S : SpectralControl eigenvalue)
    (E : TwoTermExpansion eigenvalue) : ZetaContinuation S E where
  zeta := twoTermMellinZeta eigenvalue E E.time
  dirichlet_summable := fun s hs => S.positive_complexPower_summable hs
  zeta_eq_tsum := by
    intro s hs
    rw [S.twoTermMellinZeta_eq_positiveHeatMellin E E.time_pos le_rfl hs]
    simpa only [div_eq_mul_inv] using (S.positive_dirichlet_tsum hs).symm
  differentiable_zero := S.twoTermMellinZeta_differentiable_zero E E.time_pos le_rfl
  zero_value := twoTermMellinZeta_zero E E.time
  pole_one := S.twoTermMellinZeta_pole_one E E.time_pos le_rfl

theorem constructedZetaContinuation_eq_formula
    (S : SpectralControl eigenvalue) (E : TwoTermExpansion eigenvalue) (s : ℂ) :
    (constructedZetaContinuation S E).zeta s = twoTermMellinZeta eigenvalue E E.time s := rfl

end ArithCoh.Archimedean.HeatZetaBridge
