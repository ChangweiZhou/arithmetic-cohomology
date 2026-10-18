import RequestProject.Parshin.ThicknessErratum.Boundary

namespace ArithCoh.Parshin.ThicknessErratum

/-- Same-model, same-metric inputs. Neither Noether nor the modular height identity
is proved by this structure. They must be produced geometrically. -/
structure SameMetricLedger where
  W : ℝ
  D : ℝ
  R : ℝ
  Ind_Petri : ℝ
  delta_F_arch : ℝ
  S_chi : ℝ
  h_F : ℝ
  logConstant : ℝ
  modularHeight : 18*h_F=2*Ind_Petri+2*D-S_chi
  noether : 12*h_F=W+D+delta_F_arch-12*logConstant

noncomputable def Psi (L : SameMetricLedger) : ℝ :=
  L.delta_F_arch+L.S_chi/6-3*L.logConstant
noncomputable def thickDefect (L : SameMetricLedger) : ℝ := L.W-3*(L.D+L.delta_F_arch)
noncomputable def reducedDefect (L : SameMetricLedger) : ℝ := L.W-3*(L.R+L.delta_F_arch)

theorem thick_ledger (L : SameMetricLedger) :
    thickDefect L=4/3*L.Ind_Petri-8/3*L.D-4*Psi L := by
  unfold thickDefect Psi
  linarith [L.modularHeight,L.noether]

theorem reduced_ledger (L : SameMetricLedger) :
    reducedDefect L=4/3*L.Ind_Petri-8/3*L.D+3*(L.D-L.R)-4*Psi L := by
  unfold reducedDefect
  rw [target_change L.W L.D L.R L.delta_F_arch 3]
  change thickDefect L+3*(L.D-L.R)=_
  rw [thick_ledger]; ring

/-- Prop. 9.6's index/contact comparison is an explicit input. -/
theorem reduced_hyperelliptic_ledger (L : SameMetricLedger) (H D0 D1 : ℝ)
    (hD : L.D=D0+D1) (hI : L.Ind_Petri=H+2*D1) :
    reducedDefect L=4/3*H-8/3*D0+3*(L.D-L.R)-4*Psi L := by
  rw [reduced_ledger, hI]
  linear_combination (-8/3)*hD

theorem reduced_acceptance_iff (L : SameMetricLedger) (c2 d c3 : ℝ) :
    L.W ≤ 3*(L.R+L.delta_F_arch)+4*c2*d+c3 ↔
      L.Ind_Petri ≤ -L.D/4+9*L.R/4+3*Psi L+3*c2*d+3*c3/4 := by
  have he := reduced_ledger L
  unfold reducedDefect at he
  constructor <;> intro h <;> linarith

/-- Dropping -D/4 creates a weaker condition that need not imply acceptance. -/
theorem omitted_negative_term_counterexample :
    (0:ℝ) ≤ 9*1/4 ∧ ¬ ((0:ℝ) ≤ -10/4+9*1/4) := by norm_num

/-- Globally correlated witness route: the constant includes the chosen metric convention. -/
theorem witness_defect_bound (W h D R delta E metricConstant heightConstant : ℝ)
    (hN : 12*h=W+D+delta-metricConstant)
    (hHeight : h ≤ E+heightConstant) :
    W-3*(R+delta) ≤ 12*E-D-3*R-4*delta+metricConstant+12*heightConstant := by
  linarith

theorem witness_sufficient (W h D R delta E metricConstant heightConstant fieldCost C : ℝ)
    (hN : 12*h=W+D+delta-metricConstant)
    (hHeight : h ≤ E+heightConstant)
    (hGlobal : 12*E ≤ D+3*R+4*delta+fieldCost+C) :
    W ≤ 3*(R+delta)+fieldCost+C+metricConstant+12*heightConstant := by
  have := witness_defect_bound W h D R delta E metricConstant heightConstant hN hHeight
  linarith

end ArithCoh.Parshin.ThicknessErratum
