module

public import RequestProject.Faltings.Calculus.ArakelovReview_Symm1
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Faltings "Calculus on Arithmetic Surfaces" §2 — scalar linearity

Scalar linearity of the intersection product (from the left-linearity
proofs via symmetry).
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (Pl : Type) [Fintype Pl]
variable (ip : Formal.CalcPairing Div) (gs : GreenSystem Div Pl)
variable (ep : EpsilonData Pl) (fd : FibreDegree Div Pl)

public theorem totalPair_smul_left (r : ℝ) (D E : ArakelovDivisor Div Pl) :
    totalPair Div Pl ip gs ep fd (r • D) E = r * totalPair Div Pl ip gs ep fd D E := by
  have hgs : ∑ v, ep.eps v * gs.greenLog v (r • D.1) E.1
      = r * ∑ v, ep.eps v * gs.greenLog v D.1 E.1 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [gs.smul_left]; ring
  have hfib : ∑ v, ((r • D.2) v * fd.fibDeg v E.1
        + E.2 v * fd.fibDeg v (r • D.1))
      = r * ∑ v, (D.2 v * fd.fibDeg v E.1 + E.2 v * fd.fibDeg v D.1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [fd.smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [totalPair_expand Div Pl ip gs ep fd (r • D) E,
    totalPair_expand Div Pl ip gs ep fd D E]
  simp only [arakelov_smul_fst, arakelov_smul_snd]
  rw [ip.smul_left, hgs, hfib]
  ring

public theorem totalPair_add_right (D E₁ E₂ : ArakelovDivisor Div Pl) :
    totalPair Div Pl ip gs ep fd D (E₁ + E₂)
      = totalPair Div Pl ip gs ep fd D E₁ + totalPair Div Pl ip gs ep fd D E₂ := by
  rw [totalPair_symm Div Pl ip gs ep fd D (E₁ + E₂), totalPair_symm Div Pl ip gs ep fd D E₁,
    totalPair_symm Div Pl ip gs ep fd D E₂, totalPair_add_left Div Pl ip gs ep fd E₁ E₂ D]

public theorem totalPair_smul_right (r : ℝ) (D E : ArakelovDivisor Div Pl) :
    totalPair Div Pl ip gs ep fd D (r • E) = r * totalPair Div Pl ip gs ep fd D E := by
  rw [totalPair_symm Div Pl ip gs ep fd D (r • E), totalPair_symm Div Pl ip gs ep fd D E,
    totalPair_smul_left Div Pl ip gs ep fd r E D]

end ArithCoh.Faltings.Calculus
