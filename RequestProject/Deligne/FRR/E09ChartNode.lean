import RequestProject.Deligne.FRR.E09Chart
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div

/-! # E09: the node of the chart `R[x,y]/(xy − ϖ)` (worker wF1)

* `frrChart_x_mem_nonZeroDivisors`: `x` is a non-zero-divisor (`R` a domain, `ϖ ≠ 0`);
* `frrChartLine ϖ : R[x,y]/(xy − ϖ) → (R/ϖ)[Y]` (`x ↦ 0`, `y ↦ Y`), the special-fibre component `x = 0`;
* `frrChartPt ϖ`, its value at `Y = 0`, and `frrChartNode ϖ := ker (frrChartPt ϖ)`, the node `(ϖ, x, y)`;
* `frrChartNode_eq`: `frrChartNode ϖ = (x, y)`.
-/

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ArithCoh.Deligne.FRR
variable {R : Type*} [CommRing R]

local notation "q₁" ϖ => Ideal.Quotient.mk (Ideal.span {frrChartRel ϖ 1})

/-- `x` is a non-zero-divisor of `R[x,y]/(xy − ϖ)` (`R` a domain, `ϖ ≠ 0`). -/
theorem frrChart_x_mem_nonZeroDivisors [IsDomain R] (ϖ : R) (hϖ : ϖ ≠ 0) :
    (q₁ ϖ) (X 0) ∈ nonZeroDivisors (frrChart ϖ 1) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro a ha
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at ha
  obtain ⟨g, hg⟩ := ha
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  set e := finSuccEquiv R 1
  have he := congrArg e hg
  simp only [map_mul, frrChartRel, map_sub, pow_one, finSuccEquiv_X_zero, e] at he
  have hx1 : e (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
  have hc : e (C ϖ) = Polynomial.C (C ϖ) := by
    simp [e, finSuccEquiv_apply]
  rw [hx1, hc] at he
  have h0 := congrArg (fun p => Polynomial.coeff p 0) he
  simp only [Polynomial.coeff_X_mul_zero, sub_mul, Polynomial.coeff_sub, mul_assoc,
    Polynomial.coeff_C_mul] at h0
  rw [Polynomial.coeff_mul_X_zero] at h0
  have hg0 : (e g).coeff 0 = 0 := by
    have hC : (C ϖ : MvPolynomial (Fin 1) R) ≠ 0 := by simpa using hϖ
    have := h0.symm
    rw [zero_sub, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_left hC
  obtain ⟨h, hh⟩ : Polynomial.X ∣ e g := Polynomial.X_dvd_iff.mpr hg0
  refine ⟨e.symm h, ?_⟩
  apply e.injective
  rw [map_mul, AlgEquiv.apply_symm_apply]
  rw [hh] at he
  have hX : (Polynomial.X : Polynomial (MvPolynomial (Fin 1) R)) ≠ 0 := Polynomial.X_ne_zero
  apply mul_left_cancel₀ hX
  rw [mul_comm, he]
  simp only [frrChartRel, map_sub, map_mul, pow_one, finSuccEquiv_X_zero, e, hx1, hc]
  ring

/-- `f − f(0,0) ∈ (x, y)` in `R[x,y]`. -/
theorem frr_sub_C_constantCoeff_mem (f : MvPolynomial (Fin 2) R) :
    f - C (constantCoeff f) ∈ (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) R)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ hp hq
  | mul_X p i _ =>
    rw [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    fin_cases i <;> simp

/-- The special fibre component `u = 0` of the chart: `R[x,y]/(xy − ϖ) → (R/ϖ)[Y]`, `x ↦ 0`, `y ↦ Y`. -/
def frrChartLine (ϖ : R) : frrChart ϖ 1 →+* Polynomial (R ⧸ Ideal.span {ϖ}) := by
  refine Ideal.Quotient.lift _ (eval₂Hom (Polynomial.C.comp (Ideal.Quotient.mk _))
    (fun j => if j = 0 then 0 else Polynomial.X)) ?_
  intro a ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
  have hq : (Ideal.Quotient.mk (Ideal.span {ϖ})) ϖ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self ϖ)
  simp [frrChartRel, hq]

/-- The node `(ϖ, x, y) ↦ 0`: `R[x,y]/(xy − ϖ) → R/ϖ`. -/
def frrChartPt (ϖ : R) : frrChart ϖ 1 →+* R ⧸ Ideal.span {ϖ} :=
  (Polynomial.evalRingHom 0).comp (frrChartLine ϖ)

/-- The node of the chart `R[x,y]/(xy − ϖ)`: the ideal `(ϖ, x, y)`. -/
def frrChartNode (ϖ : R) : Ideal (frrChart ϖ 1) := RingHom.ker (frrChartPt ϖ)

theorem frrChartLine_x (ϖ : R) : frrChartLine ϖ ((q₁ ϖ) (X 0)) = 0 := by
  simp [frrChartLine]

theorem frrChartLine_y (ϖ : R) : frrChartLine ϖ ((q₁ ϖ) (X 1)) = Polynomial.X := by
  simp [frrChartLine]

theorem frrChartLine_C (ϖ : R) (r : R) :
    frrChartLine ϖ ((q₁ ϖ) (C r)) = Polynomial.C (Ideal.Quotient.mk _ r) := by
  simp [frrChartLine]

theorem frrChart_C_ϖ (ϖ : R) : (q₁ ϖ) (C ϖ) = (q₁ ϖ) (X 0) * (q₁ ϖ) (X 1) := by
  rw [← map_mul, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  exact Ideal.subset_span (by simp [frrChartRel])

/-- The node is `(x, y)`. -/
theorem frrChartNode_eq (ϖ : R) :
    frrChartNode ϖ = Ideal.span {(q₁ ϖ) (X 0), (q₁ ϖ) (X 1)} := by
  have hge : Ideal.span {(q₁ ϖ) (X 0), (q₁ ϖ) (X 1)} ≤ frrChartNode ϖ := by
    rw [Ideal.span_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · show frrChartPt ϖ _ = 0; simp [frrChartPt, frrChartLine_x]
    · show frrChartPt ϖ _ = 0; simp [frrChartPt, frrChartLine_y]
  refine le_antisymm ?_ hge
  intro a ha
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hmap := Ideal.mem_map_of_mem (q₁ ϖ) (frr_sub_C_constantCoeff_mem f)
  rw [Ideal.map_span] at hmap
  have hset : (q₁ ϖ) '' {X 0, X 1} = {(q₁ ϖ) (X 0), (q₁ ϖ) (X 1)} := by
    simp [Set.image_insert_eq]
  rw [hset] at hmap
  have hsplit : (q₁ ϖ) f = (q₁ ϖ) (f - C (constantCoeff f)) + (q₁ ϖ) (C (constantCoeff f)) := by
    rw [← map_add, sub_add_cancel]
  rw [hsplit]
  refine Ideal.add_mem _ hmap ?_
  have h0 : frrChartPt ϖ ((q₁ ϖ) f) = 0 := ha
  have h1 : frrChartPt ϖ ((q₁ ϖ) (f - C (constantCoeff f))) = 0 := hge hmap
  have h2 : frrChartPt ϖ ((q₁ ϖ) (C (constantCoeff f))) = 0 := by
    rw [hsplit, map_add, h1, zero_add] at h0; exact h0
  simp only [frrChartPt, RingHom.comp_apply, frrChartLine_C, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h2
  obtain ⟨r, hr⟩ := h2
  rw [hr, map_mul, map_mul, frrChart_C_ϖ, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))

end ArithCoh.Deligne.FRR
