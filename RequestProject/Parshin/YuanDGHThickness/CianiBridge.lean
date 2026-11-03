module
public import RequestProject.Parshin.YuanDGHThickness.Residual
public import RequestProject.Parshin.CianiFullThickness.Ledger
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.YuanDGHThickness

/-- Consume the existing restricted Ciani height budget without silently replacing
ordinary Arakelov intersection by admissible intersection. All geometric and
analytic inputs of that budget remain explicit; epsilon is retained exactly. -/
theorem ciani_corrected_residual (Wa E h D0 D1 δ : ℝ)
    (h0 : 0 ≤ D0) (h1 : 0 ≤ D1)
    (hh : 12*h ≤ 3*D0+ArithCoh.Parshin.CianiFullThickness.CH)
    (hN : 12*h = Wa+E+D0+D1+δ-12*Real.log (2*Real.pi))
    (hδ : ArithCoh.Parshin.CompletionCompactType.L3 ≤ δ) :
    (Wa-9*h)+E-12*Real.log (2*Real.pi) < 100 ∧
      Wa+E-3*((D0+D1)+δ) < 420 := by
  have hb := ArithCoh.Parshin.CianiFullThickness.original_targets
    (Wa+E) h D0 D1 δ h0 h1 hh hN hδ
  exact ⟨by linarith [hb.1], hb.2⟩

end ArithCoh.Parshin.YuanDGHThickness
