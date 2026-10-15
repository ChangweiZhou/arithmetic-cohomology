module

public import RequestProject.Faltings.Calculus.ArakelovReview_Pair
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Faltings "Calculus on Arithmetic Surfaces" §2 — base change

Under `K ⊂ K'` intersection numbers scale by `[K':K]` (the paper p. 391).
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (Pl : Type) [Fintype Pl]
variable (ip : Formal.CalcPairing Div) (gs : GreenSystem Div Pl)
variable (ep : EpsilonData Pl) (fd : FibreDegree Div Pl)

/-- §2 (named): base-change data for `K ⊂ K'`. The paper: "under extensions
    `K ⊂ K'` of the ground-field, the intersection multiplicities are
    multiplied by `[K':K]`". -/
public structure BaseChangeData where
  degree : ℕ
  extFin : Div → Div
  extFin_add : ∀ D₁ D₂, extFin (D₁ + D₂) = extFin D₁ + extFin D₂
  extFin_smul : ∀ (r : ℝ) D, extFin (r • D) = r • extFin D
  extInf : (Pl → ℝ) → (Pl → ℝ)
  extInf_scale : ∀ c : Pl → ℝ, extInf c = (degree : ℝ) • c
  scale_fin : ∀ D E,
    ip.pair (extFin D) (extFin E) = (degree : ℝ) * ip.pair D E
  scale_arch : ∀ D E,
    (∑ v, ep.eps v * gs.greenLog v (extFin D) (extFin E))
      = (degree : ℝ) * ∑ v, ep.eps v * gs.greenLog v D E
  scale_fib : ∀ v D, fd.fibDeg v (extFin D) = fd.fibDeg v D

/-- The extension of an Arakelov divisor to `K'`. -/
@[expose] public def BaseChangeData.extend
    (bc : BaseChangeData Div Pl ip gs ep fd)
    (D : ArakelovDivisor Div Pl) : ArakelovDivisor Div Pl :=
  (bc.extFin D.1, bc.extInf D.2)

/-- §2: intersection numbers scale by `[K':K]` under base change. -/
public theorem baseChange_scale (bc : BaseChangeData Div Pl ip gs ep fd)
    (D E : ArakelovDivisor Div Pl) :
    totalPair Div Pl ip gs ep fd (BaseChangeData.extend Div Pl ip gs ep fd bc D) (BaseChangeData.extend Div Pl ip gs ep fd bc E)
      = (bc.degree : ℝ) * totalPair Div Pl ip gs ep fd D E := by
  have hfin := bc.scale_fin D.1 E.1
  have harch := bc.scale_arch D.1 E.1
  have p1 : ∀ v, (bc.extInf D.2) v = (bc.degree : ℝ) * D.2 v := by
    intro v; rw [bc.extInf_scale D.2]; simp only [Pi.smul_apply, smul_eq_mul]
  have p2 : ∀ v, (bc.extInf E.2) v = (bc.degree : ℝ) * E.2 v := by
    intro v; rw [bc.extInf_scale E.2]; simp only [Pi.smul_apply, smul_eq_mul]
  have hfib : ∑ v, ((bc.extInf D.2) v * fd.fibDeg v (bc.extFin E.1)
        + (bc.extInf E.2) v * fd.fibDeg v (bc.extFin D.1))
      = (bc.degree : ℝ)
        * ∑ v, (D.2 v * fd.fibDeg v E.1 + E.2 v * fd.fibDeg v D.1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [bc.scale_fib v E.1, bc.scale_fib v D.1, p1 v, p2 v]
    ring
  show ip.pair (bc.extFin D.1) (bc.extFin E.1)
      + ∑ v, ep.eps v * gs.greenLog v (bc.extFin D.1) (bc.extFin E.1)
      + ∑ v, ((bc.extInf D.2) v * fd.fibDeg v (bc.extFin E.1)
        + (bc.extInf E.2) v * fd.fibDeg v (bc.extFin D.1))
      = (bc.degree : ℝ) * (ip.pair D.1 E.1
        + ∑ v, ep.eps v * gs.greenLog v D.1 E.1
        + ∑ v, (D.2 v * fd.fibDeg v E.1 + E.2 v * fd.fibDeg v D.1))
  rw [hfin, harch, hfib]
  ring

end ArithCoh.Faltings.Calculus
