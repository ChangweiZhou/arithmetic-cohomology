module

public import RequestProject.Faltings.Calculus.ArakelovReview_Pair
public import Mathlib.Tactic.Ring

/-!
# Faltings "Calculus on Arithmetic Surfaces" §2 — symmetry and bilinearity

The Arakelov intersection product is a symmetric bilinear form on Arakelov
divisors (the paper: "Arakelov shows that `(D,E)` is symmetric in `D` and
`E`").
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (Pl : Type) [Fintype Pl]
variable (ip : Formal.CalcPairing Div) (gs : GreenSystem Div Pl)
variable (ep : EpsilonData Pl) (fd : FibreDegree Div Pl)

public theorem totalPair_symm (D E : ArakelovDivisor Div Pl) :
    totalPair Div Pl ip gs ep fd D E = totalPair Div Pl ip gs ep fd E D := by
  have h1 : ∑ v, ep.eps v * gs.greenLog v D.1 E.1
      = ∑ v, ep.eps v * gs.greenLog v E.1 D.1 :=
    Finset.sum_congr rfl (fun v _ => by rw [gs.symm v D.1 E.1])
  have h2 : ∑ v, (D.2 v * fd.fibDeg v E.1 + E.2 v * fd.fibDeg v D.1)
      = ∑ v, (E.2 v * fd.fibDeg v D.1 + D.2 v * fd.fibDeg v E.1) :=
    Finset.sum_congr rfl (fun v _ => by ring)
  rw [totalPair_expand Div Pl ip gs ep fd D E, totalPair_expand Div Pl ip gs ep fd E D]
  rw [ip.symm D.1 E.1, h1, h2]

public theorem totalPair_add_left (D₁ D₂ E : ArakelovDivisor Div Pl) :
    totalPair Div Pl ip gs ep fd (D₁ + D₂) E
      = totalPair Div Pl ip gs ep fd D₁ E + totalPair Div Pl ip gs ep fd D₂ E := by
  have hgs : ∑ v, ep.eps v * gs.greenLog v (D₁.1 + D₂.1) E.1
      = (∑ v, ep.eps v * gs.greenLog v D₁.1 E.1)
        + ∑ v, ep.eps v * gs.greenLog v D₂.1 E.1 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [gs.add_left v D₁.1 D₂.1 E.1]; ring
  have hfib : ∑ v, ((D₁.2 + D₂.2) v * fd.fibDeg v E.1
        + E.2 v * fd.fibDeg v (D₁.1 + D₂.1))
      = (∑ v, (D₁.2 v * fd.fibDeg v E.1 + E.2 v * fd.fibDeg v D₁.1))
        + ∑ v, (D₂.2 v * fd.fibDeg v E.1 + E.2 v * fd.fibDeg v D₂.1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [fd.add v D₁.1 D₂.1]
    simp only [Pi.add_apply]
    ring
  rw [totalPair_expand Div Pl ip gs ep fd (D₁ + D₂) E,
    totalPair_expand Div Pl ip gs ep fd D₁ E,
    totalPair_expand Div Pl ip gs ep fd D₂ E]
  simp only [arakelov_add_fst, arakelov_add_snd]
  rw [ip.add_left, hgs, hfib]
  ring

end ArithCoh.Faltings.Calculus
