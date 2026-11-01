module
public import RequestProject.Jorgenson.Degeneration.SpinFermiMassSubstitution
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusTests
@[expose] public noncomputable section
open Set MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin

noncomputable def radialLogProfile (τ : Plumbing.Parameter) (f : ℝ → ℂ) (s : ℝ) : ℂ := by
  classical
  exact if s ∈ annulusLogStrip τ then f (inverseOrientedCoordinate (Real.pi/τ.logLength) s) else 0

theorem inverseOrientedCoordinate_oriented {a : ℝ} (ha : 0 < a) (r : ℝ) :
    inverseOrientedCoordinate a (orientedCoordinate a r) = r :=
  (orientedCoordinate_strictMono ha).injective
    (orientedCoordinate_inverse ha (orientedCoordinate_mem ha r))

theorem radialLogProfile_pullback (τ : Plumbing.Parameter) (f : ℝ → ℂ) :
    complexRadialPullback (Real.pi/τ.logLength) (radialLogProfile τ f) = f := by
  funext r
  have ha := div_pos Real.pi_pos τ.logLength_pos
  have hs : orientedCoordinate (Real.pi/τ.logLength) r ∈ annulusLogStrip τ := by
    have hl : -Real.pi/(Real.pi/τ.logLength) = -τ.logLength := by field_simp
    simpa only [annulusLogStrip, hl] using orientedCoordinate_mem ha r
  change radialLogProfile τ f (orientedCoordinate (Real.pi/τ.logLength) r) = f r
  rw [radialLogProfile, if_pos hs, inverseOrientedCoordinate_oriented ha]

theorem radialLogProfile_mass (τ : Plumbing.Parameter) (f : ℝ → ℂ) :
    (∫ s, Collar.lam (Real.pi/τ.logLength) s * ‖radialLogProfile τ f s‖^2) =
      ∫ r, ‖f r‖^2 := by
  have hl : -Real.pi/(Real.pi/τ.logLength) = -τ.logLength := by field_simp
  have he : (∫ s, Collar.lam (Real.pi/τ.logLength) s * ‖radialLogProfile τ f s‖^2) =
      ∫ s in Ioo (-Real.pi/(Real.pi/τ.logLength)) 0,
        Collar.lam (Real.pi/τ.logLength) s * ‖radialLogProfile τ f s‖^2 := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    have hn : s ∉ annulusLogStrip τ := by simpa only [annulusLogStrip, hl] using hs
    simp [radialLogProfile, hn]
  rw [he,complexFermiMass_integral (div_pos Real.pi_pos τ.logLength_pos),radialLogProfile_pullback]
end ArithCoh.Jorgenson.Degeneration.Spin
