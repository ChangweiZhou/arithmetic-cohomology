import RequestProject.Parshin.IterationTwentyFour.LogStability

/-! Explicit finite-error arc counterterm. The only external analytic input
in the last theorem is the named bounded Faltings graph remainder. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyFour
variable {E : Type*} [DecidableEq E]

theorem arc_log_packet_remainder {bases : Finset (Finset E)} (hn : bases.Nonempty)
    (r : ℕ) (hr : ∀ S ∈ bases, S.card=r) {rates lengths : E → ℝ} {L m C : ℝ}
    (hC : 0 ≤ C) (hm : 0 < m) (hL : 0 < L) (hlarge : C < L*m)
    (hrates : ∀ e, m ≤ rates e) (herr : ∀ e, |lengths e-L*rates e| ≤ C) :
    |Real.log (packet bases lengths) - (r:ℝ)*Real.log L - Real.log (packet bases rates)|
      ≤ (r:ℝ)*C/(L*m-C) := by
  have hp : ∀ e, 0<rates e := fun e => lt_of_lt_of_le hm (hrates e)
  have h := log_packet_unit_perturbation hn r hr hC hlarge
    (fun e => mul_le_mul_of_nonneg_left (hrates e) hL.le) herr
  rw [log_packet_scale hn r hr hL hp] at h
  convert h using 1 <;> congr 1 <;> ring

/-- Bounded analytic remainder is explicit, not manufactured. This transports
an actual packet theorem to the delta log-log coefficient once the actual
geometric degeneration formula has independently been supplied. -/
theorem delta_arc_remainder {bases : Finset (Finset E)} (hn : bases.Nonempty)
    (r : ℕ) (hr : ∀ S ∈ bases, S.card=r) {rates lengths : E → ℝ}
    {L m C delta graphSlope A B : ℝ}
    (hC : 0 ≤ C) (hm : 0 < m) (hL : 0 < L) (hlarge : C < L*m)
    (hrates : ∀ e, m ≤ rates e) (herr : ∀ e, |lengths e-L*rates e| ≤ C)
    (hAnalytic : |delta - L*graphSlope + 6*Real.log (packet bases lengths)| ≤ A)
    (hBase : |6*Real.log (packet bases rates)| ≤ B) :
    |delta - L*graphSlope + 6*(r:ℝ)*Real.log L| ≤ A+B+6*((r:ℝ)*C/(L*m-C)) := by
  have h := arc_log_packet_remainder hn r hr hC hm hL hlarge hrates herr
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨h3,h4⟩ := abs_le.mp hAnalytic
  obtain ⟨h5,h6⟩ := abs_le.mp hBase
  apply abs_le.mpr; constructor <;> linarith

end ArithCoh.Parshin.IterationTwentyFour
