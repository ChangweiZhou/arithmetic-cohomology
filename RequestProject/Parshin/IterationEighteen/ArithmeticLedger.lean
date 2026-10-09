import Mathlib.Tactic

/-! Algebraic elimination of the two proposed genus-three arithmetic ledgers.
The Noether, modular-form and Gross–Schoen identities are explicit inputs;
this module neither postulates them as axioms nor identifies actual heights. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IterationEighteen

theorem petri_noether_ledger {h W D I S d : ℝ}
    (hmodular : 18*h=2*I+2*D-S) (hnoether : 12*h=W+D+d) :
    W-3*D=(4/3)*I-(8/3)*D-(2/3)*S-d := by linarith

theorem petri_strict_iff {h W D I S d : ℝ}
    (hmodular : 18*h=2*I+2*D-S) (hnoether : 12*h=W+D+d) :
    W<3*D ↔ 2*I-4*D<S+(3/2)*d := by
  have := petri_noether_ledger hmodular hnoether
  constructor <;> intro h <;> linarith

theorem gross_schoen_noether_ledger {h W D d GS phiF phiI eps lamF lamI : ℝ}
    (hgs : GS=21*(h-lamF-lamI))
    (hfinite : lamF=phiF/21+(D+eps)/12)
    (hinfinity : lamI=phiI/21+d/12)
    (hnoether : 12*h=W+D+d) :
    W-3*D=(4/7)*(GS+phiF+phiI)+eps-3*D := by linarith

theorem gross_schoen_strict_iff {h W D d GS phiF phiI eps lamF lamI : ℝ}
    (hgs : GS=21*(h-lamF-lamI))
    (hfinite : lamF=phiF/21+(D+eps)/12)
    (hinfinity : lamI=phiI/21+d/12)
    (hnoether : 12*h=W+D+d) :
    W<3*D ↔ GS+phiF+phiI+(7/4)*eps<(21/4)*D := by
  have := gross_schoen_noether_ledger hgs hfinite hinfinity hnoether
  constructor <;> intro h <;> linarith

/-- Even with both exact modular and Noether identities, identical finite
index/boundary data admit either sign if the archimedean input is unconstrained. -/
theorem finite_ledger_does_not_force_sign :
    ∀ I D : ℝ, ∃ hp hm Sp Sm : ℝ,
      18*hp=2*I+2*D-Sp ∧ 12*hp=(3*D+1)+D ∧
      18*hm=2*I+2*D-Sm ∧ 12*hm=(3*D-1)+D := by
  intro I D
  refine ⟨(4*D+1)/12,(4*D-1)/12,
    2*I+2*D-18*((4*D+1)/12),2*I+2*D-18*((4*D-1)/12),?_⟩
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end ArithCoh.Parshin.IterationEighteen
