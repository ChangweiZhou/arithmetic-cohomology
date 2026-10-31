import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination

/-! # E09 (b'): thickness of the node of the Tate equation (worker wF1)

For `f = y² + xy − x³ − a₄x − a₆` over a Henselian local ring `R` with `a₄ = q₀A`, `a₆ = q₀B`
(`B` a unit, `q₀ ∈ 𝔪`), `frrNode_jacobian_thickness`: the Jacobian ideal `J = (f, f_x, f_y)`
(`frrNode_pderiv_x`, `frrNode_pderiv_y`) has a point `(−2c, c)` in `𝔪`
(`c − 12c² = a₄`, Hensel, `frrNode_hensel_root`), and after inverting `s = 1 − 12y − 12c`
(a unit at the node) `J` becomes `ker(ev_c) + (q₀)`; i.e. the local ring of `R[x,y]/J` at the node
is `R/(q₀)`.
-/

set_option autoImplicit false
noncomputable section
open IsLocalRing

namespace ArithCoh.Deligne.FRR

variable {R : Type*} [CommRing R]

theorem frrNode_isUnit_add [IsLocalRing R] {b x : R} (hb : IsUnit b) (hx : x ∈ maximalIdeal R) :
    IsUnit (b + x) := by
  by_contra h
  have h1 : b + x ∈ maximalIdeal R := (mem_maximalIdeal _).mpr h
  have h2 : b ∈ maximalIdeal R := by
    have := Ideal.sub_mem _ h1 hx; rwa [add_sub_cancel_right] at this
  exact (mem_maximalIdeal _).mp h2 hb

/-- Hensel step: `c − 12c² = a₄` has a root `c = a₄·w` with `w` a unit. -/
theorem frrNode_hensel_root [HenselianLocalRing R] (a₄ : R) (ha : a₄ ∈ maximalIdeal R) :
    ∃ w : R, IsUnit w ∧ a₄ * w - 12 * (a₄ * w) ^ 2 = a₄ := by
  let P : Polynomial R := Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (12 * a₄)
  have hP : P.Monic := by
    unfold P
    refine Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2 |>.sub_of_left ?_) ?_
    · rw [Polynomial.degree_X, Polynomial.degree_X_pow]; norm_num
    · refine lt_of_le_of_lt (Polynomial.degree_C_le) ?_
      rw [Polynomial.degree_sub_eq_left_of_degree_lt] <;>
        simp [Polynomial.degree_X, Polynomial.degree_X_pow]
  have h1 : P.eval 1 ∈ maximalIdeal R := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    simpa using Ideal.mul_mem_left _ 12 ha
  have h2 : IsUnit (P.derivative.eval 1) := by
    simp only [P, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    norm_num
  obtain ⟨u, hu, hu1⟩ := HenselianLocalRing.is_henselian P hP 1 h1 h2
  have huU : IsUnit u := by
    have := frrNode_isUnit_add (isUnit_one (M := R)) hu1
    rwa [add_sub_cancel] at this
  obtain ⟨w, hw⟩ := huU.exists_left_inv
  have hu' : u ^ 2 - u + 12 * a₄ = 0 := by
    have := hu; simp only [P, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at this; exact this
  refine ⟨w, IsUnit.of_mul_eq_one u hw, ?_⟩
  linear_combination (-a₄ * w ^ 2) * hu' + (a₄ * (w * u + 1) - a₄ * w) * hw


open MvPolynomial

/-- `p − p(a) ∈ (X i − a i)ᵢ`. -/
theorem frrNode_sub_eval_mem {σ : Type*} (a : σ → R) (p : MvPolynomial σ R) :
    p - C (aeval a p : R) ∈
      Ideal.span (Set.range fun i : σ => (X i - C (a i) : MvPolynomial σ R)) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have e : p * X i - C (aeval a (p * X i)) =
        (p - C (aeval a p)) * X i + C (aeval a p) * (X i - C (a i)) := by
      rw [map_mul, aeval_X, map_mul]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp)
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

/-- `x = X 0`, `y = X 1` in `R[x, y]`. -/
abbrev frrNodeX : MvPolynomial (Fin 2) R := X 0
abbrev frrNodeY : MvPolynomial (Fin 2) R := X 1

/-- The Weierstrass polynomial `y² + xy − x³ − a₄x − a₆`. -/
def frrNodeF (a₄ a₆ : R) : MvPolynomial (Fin 2) R :=
  (frrNodeY (R := R)) ^ 2 + frrNodeX * frrNodeY - frrNodeX ^ 3 - C a₄ * frrNodeX - C a₆

/-- `∂f/∂x = y − 3x² − a₄`. -/
def frrNodeFx (a₄ : R) : MvPolynomial (Fin 2) R := (frrNodeY (R := R)) - 3 * frrNodeX ^ 2 - C a₄

/-- `∂f/∂y = 2y + x`. -/
def frrNodeFy : MvPolynomial (Fin 2) R := 2 * (frrNodeY (R := R)) + frrNodeX

theorem frrNode_pderiv_x (a₄ a₆ : R) : pderiv 0 (frrNodeF a₄ a₆) = frrNodeFx a₄ := by
  simp [frrNodeF, frrNodeFx, pderiv_X]

theorem frrNode_pderiv_y (a₄ a₆ : R) : pderiv 1 (frrNodeF a₄ a₆) = frrNodeFy := by
  simp [frrNodeF, frrNodeFy, pderiv_X]

/-- The Jacobian ideal `(f, ∂f/∂x, ∂f/∂y)`. -/
def frrNodeJac (a₄ a₆ : R) : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {frrNodeF a₄ a₆, frrNodeFx a₄, frrNodeFy}


/-- The node: `x = −2c`, `y = c`. -/
def frrNodePt (c : R) : MvPolynomial (Fin 2) R →ₐ[R] R := aeval ![-2 * c, c]

/-- The unit `1 − 12y − 12c` at the node. -/
def frrNodeUnit (c : R) : MvPolynomial (Fin 2) R := 1 - 12 * frrNodeY - 12 * C c

theorem frrNode_mul_mem (a₄ a₆ c : R) (hc : c - 12 * c ^ 2 = a₄) (p : MvPolynomial (Fin 2) R)
    (hp : p ∈ RingHom.ker (frrNodePt c)) : frrNodeUnit c * p ∈ frrNodeJac a₄ a₆ := by
  have hp' : p ∈ Ideal.span (Set.range fun i : Fin 2 =>
      (X i - C (![-2 * c, c] i) : MvPolynomial (Fin 2) R)) := by
    have h := frrNode_sub_eval_mem ![-2 * c, c] p
    have h0 : (aeval ![-2 * c, c]) p = 0 := hp
    rwa [h0, map_zero, sub_zero] at h
  have hC : (C c : MvPolynomial (Fin 2) R) - 12 * C c ^ 2 = C a₄ := by
    rw [← hc, map_sub, map_mul, map_pow, map_ofNat]
  have hJ : ∀ q ∈ ({frrNodeF a₄ a₆, frrNodeFx a₄, frrNodeFy} : Set (MvPolynomial (Fin 2) R)),
      q ∈ frrNodeJac a₄ a₆ := fun q hq => Ideal.subset_span hq
  have hfx := hJ (frrNodeFx a₄) (by simp)
  have hfy := hJ (frrNodeFy) (by simp)
  have hy : frrNodeUnit c * (X 1 - C c) =
      frrNodeFx a₄ + 3 * (X 0 - 2 * X 1) * frrNodeFy := by
    simp only [frrNodeUnit, frrNodeFx, frrNodeFy, frrNodeX, frrNodeY]
    linear_combination (-1 : MvPolynomial (Fin 2) R) * hC
  have hyJ : frrNodeUnit c * (X 1 - C c) ∈ frrNodeJac a₄ a₆ := by
    rw [hy]; exact Ideal.add_mem _ hfx (Ideal.mul_mem_left _ _ hfy)
  clear hp hJ
  induction hp' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · have e : frrNodeUnit c * (X 0 - C (![-2 * c, c] 0)) =
          frrNodeUnit c * frrNodeFy - 2 * (frrNodeUnit c * (X 1 - C c)) := by
        simp only [frrNodeFy, frrNodeY, frrNodeX, Matrix.cons_val_zero, map_mul, map_neg, map_ofNat]
        ring
      simp only [Fin.zero_eta] at e ⊢
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hfy) (Ideal.mul_mem_left _ _ hyJ)
    · simpa using hyJ
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Ideal.add_mem _ hx hy
  | smul r x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx


theorem frrNode_eval_F (a₄ a₆ c : R) :
    frrNodePt c (frrNodeF a₄ a₆) = -c ^ 2 + 8 * c ^ 3 + 2 * a₄ * c - a₆ := by
  simp [frrNodePt, frrNodeF]; ring

theorem frrNode_eval_Fx (a₄ c : R) (hc : c - 12 * c ^ 2 = a₄) :
    frrNodePt c (frrNodeFx a₄) = 0 := by
  simp [frrNodePt, frrNodeFx]; linear_combination hc

theorem frrNode_eval_Fy (c : R) : frrNodePt c frrNodeFy = 0 := by
  simp [frrNodePt, frrNodeFy]

theorem frrNode_eval_unit (c : R) : frrNodePt c (frrNodeUnit c) = 1 - 24 * c := by
  simp [frrNodePt, frrNodeUnit]; ring

theorem frrNode_map_jac (a₄ a₆ c : R) (hc : c - 12 * c ^ 2 = a₄) :
    (frrNodeJac a₄ a₆).map (frrNodePt c) =
      Ideal.span {-c ^ 2 + 8 * c ^ 3 + 2 * a₄ * c - a₆} := by
  rw [frrNodeJac, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    frrNode_eval_F, frrNode_eval_Fx a₄ c hc, frrNode_eval_Fy, Set.pair_eq_singleton,
    Set.pair_comm, Ideal.span_insert_zero]


/-- **Thickness of the node of `y² + xy = x³ + a₄x + a₆`** over a Henselian local ring, when
`a₄ = q₀A`, `a₆ = q₀B` with `B` a unit and `q₀ ∈ 𝔪`. There is a point `(x, y) = (−2c, c)` with
`c ∈ (q₀)` and an element `s` with `s(c) ∈ R×` such that `s · ker(ev_c) ⊆ J` (so `J` and `ker(ev_c)`
agree after inverting `s`, i.e. at the node) and `ev_c(J) = (q₀)`. Hence the local ring of the
Jacobian quotient at the node is `R/(q₀)` (thickness `v(q₀)`). -/
theorem frrNode_jacobian_thickness [HenselianLocalRing R] (q₀ A B : R)
    (hq : q₀ ∈ maximalIdeal R) (hB : IsUnit B) :
    ∃ c : R, c ∈ Ideal.span {q₀} ∧ IsUnit (frrNodePt c (frrNodeUnit c)) ∧
      (∀ p ∈ RingHom.ker (frrNodePt c), frrNodeUnit c * p ∈ frrNodeJac (q₀ * A) (q₀ * B)) ∧
      (frrNodeJac (q₀ * A) (q₀ * B)).map (frrNodePt c) = Ideal.span {q₀} := by
  obtain ⟨w, -, hw⟩ := frrNode_hensel_root (q₀ * A) (Ideal.mul_mem_right _ _ hq)
  set c : R := q₀ * A * w with hcdef
  have hc : c - 12 * c ^ 2 = q₀ * A := hw
  have hcm : c ∈ Ideal.span {q₀} := Ideal.mem_span_singleton'.mpr ⟨A * w, by rw [hcdef]; ring⟩
  have hcM : c ∈ maximalIdeal R := by rw [hcdef, mul_assoc]; exact Ideal.mul_mem_right _ _ hq
  refine ⟨c, hcm, ?_, frrNode_mul_mem _ _ c hc, ?_⟩
  · rw [frrNode_eval_unit, sub_eq_add_neg]
    refine frrNode_isUnit_add isUnit_one ?_
    rw [← neg_mul]; exact Ideal.mul_mem_left _ _ hcM
  · rw [frrNode_map_jac _ _ c hc]
    have hU : IsUnit (-B + q₀ * (-(A * w) ^ 2 + 8 * q₀ * (A * w) ^ 3 + 2 * A * (A * w))) :=
      frrNode_isUnit_add hB.neg (Ideal.mul_mem_right _ _ hq)
    have e : -c ^ 2 + 8 * c ^ 3 + 2 * (q₀ * A) * c - q₀ * B =
        q₀ * (-B + q₀ * (-(A * w) ^ 2 + 8 * q₀ * (A * w) ^ 3 + 2 * A * (A * w))) := by
      rw [hcdef]; ring
    rw [e, Ideal.span_singleton_mul_right_unit hU]

end ArithCoh.Deligne.FRR
