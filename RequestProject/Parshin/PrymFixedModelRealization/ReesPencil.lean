import RequestProject.RelativeCanonical.RegularRelations
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Local Rees presentation of the two-generator pencil

For a regular pair `(q,w)`, the kernel of `(a,b) ↦ q*a+w*b` is generated
by `(-w,q)`. Homogeneous division then proves the complete kernel of the
actual evaluation `U ↦ qT`, `V ↦ wT` is `(wU-qV)`. The proof uses regularity
and polynomial coefficient identities, without assuming a Rees kernel.

Identifying the ensuing relative Proj with the geometric blow-up, and
proving the actual pencil equations are regular at their base points,
remain separate geometric obligations.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MvPolynomial
open scoped BigOperators

namespace ArithCoh.Parshin.PrymFixedModelRealization

variable {R : Type*} [CommRing R]

/-- The two explicit local regularity conditions needed below. -/
structure RegularPencilPair (q w : R) : Prop where
  first_regular : ∀ a : R, q * a = 0 → a = 0
  second_regular : ∀ b : R, b * w ∈ Ideal.span ({q} : Set R) →
    b ∈ Ideal.span ({q} : Set R)

/-- The second condition is actual regularity on `R/(q)`. -/
theorem second_regular_iff (q w : R) :
    IsSMulRegular (R ⧸ Ideal.span ({q} : Set R)) w ↔
      ∀ b : R, b * w ∈ Ideal.span ({q} : Set R) →
        b ∈ Ideal.span ({q} : Set R) :=
  ArithCoh.RelativeCanonical.quotient_regular_iff _ _

/-- The hypotheses are standard regularity on the ring and quotient,
not an alternate formal regular-sequence convention. -/
def RegularPencilPair.ofRegular (q w : R) (hq : IsSMulRegular R q)
    (hw : IsSMulRegular (R ⧸ Ideal.span ({q} : Set R)) w) :
    RegularPencilPair q w where
  first_regular := by
    intro a ha
    apply (isSMulRegular_iff_right_eq_zero_of_smul.mp hq)
    exact ha
  second_regular := (second_regular_iff q w).mp hw

def pencilRelationMap (q w : R) : R × R →ₗ[R] R where
  toFun p := q * p.1 + w * p.2
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c a := by simp only [Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, RingHom.id_apply]; ring

def pencilKoszulMap (q w : R) : R →ₗ[R] R × R where
  toFun t := (-w * t, q * t)
  map_add' a b := by ext <;> simp [mul_add]
  map_smul' c a := by ext <;> simp [smul_eq_mul] <;> ring

/-- Every actual first syzygy is an explicit multiple of `(-w,q)`. -/
theorem regular_pencil_first_syzygy (q w : R) (h : RegularPencilPair q w)
    (a b : R) (hab : q * a + w * b = 0) :
    ∃ t : R, a = -w * t ∧ b = q * t := by
  have hb : b ∈ Ideal.span ({q} : Set R) := by
    apply h.second_regular
    have hqa : q * a ∈ Ideal.span ({q} : Set R) :=
      Ideal.mul_mem_right a _ (Ideal.subset_span (by simp))
    have heq : b * w = -(q * a) := by
      linear_combination hab
    rw [heq]
    exact (Ideal.span ({q} : Set R)).neg_mem hqa
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hb
  have hbt : b = q * t := by simpa [mul_comm] using ht.symm
  have hz : q * (a + w * t) = 0 := by
    calc
      q * (a + w * t) = q * a + w * b := by rw [hbt]; ring
      _ = 0 := hab
  have hat : a = -w * t := by
    have hzero := h.first_regular _ hz
    linear_combination hzero
  exact ⟨t, hat, hbt⟩

/-- Exactness of the first two maps of the local Koszul complex. -/
theorem regular_pencil_kernel_eq_range (q w : R) (h : RegularPencilPair q w) :
    LinearMap.ker (pencilRelationMap q w) = LinearMap.range (pencilKoszulMap q w) := by
  ext p
  constructor
  · intro hp
    have hp' : q * p.1 + w * p.2 = 0 := hp
    obtain ⟨t, ha, hb⟩ := regular_pencil_first_syzygy q w h p.1 p.2 hp'
    exact ⟨t, Prod.ext ha.symm hb.symm⟩
  · rintro ⟨t, rfl⟩
    change q * (-w * t) + w * (q * t) = 0
    ring

/-- Actual map to the polynomial ambient ring containing the Rees algebra:
`U ↦ qT`, `V ↦ wT`. -/
def reesEvaluation (q w : R) : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval ![Polynomial.C q * Polynomial.X,
    Polynomial.C w * Polynomial.X]

/-- The incidence relation for `[u:v]=[q:w]`. -/
def pencilIncidenceRelation (q w : R) : MvPolynomial (Fin 2) R :=
  C w * X 0 - C q * X 1

theorem reesEvaluation_incidence (q w : R) :
    reesEvaluation q w (pencilIncidenceRelation q w) = 0 := by
  simp [reesEvaluation, pencilIncidenceRelation, MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq] <;> ring

/-- The displayed graph ideal is actually contained in the Rees kernel.
This inclusion needs no regularity; the converse is proved below. -/
theorem incidence_ideal_le_rees_kernel (q w : R) :
    Ideal.span ({pencilIncidenceRelation q w} : Set (MvPolynomial (Fin 2) R)) ≤
      RingHom.ker (reesEvaluation q w).toRingHom := by
  rw [Ideal.span_le]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst x
  exact reesEvaluation_incidence q w

/-- Regularity of `w` modulo `q` eliminates every power of `w`. -/
theorem regular_pencil_pow_mem (q w : R) (h : RegularPencilPair q w)
    (a : R) (n : ℕ) (ha : a * w ^ n ∈ Ideal.span ({q} : Set R)) :
    a ∈ Ideal.span ({q} : Set R) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    apply ih
    apply h.second_regular
    simpa [pow_succ, mul_assoc] using ha

private theorem degree_fin_two (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum]
  simp [Fin.sum_univ_succ]

/-- Homogeneous division by `U` lowers the degree by one. -/
theorem homogeneous_div_U {f : MvPolynomial (Fin 2) R} {n : ℕ}
    (hf : f.IsHomogeneous (n + 1)) :
    (divMonomial f (Finsupp.single 0 1)).IsHomogeneous n := by
  intro d hd
  have hc : coeff (Finsupp.single 0 1 + d) f ≠ 0 := by
    simpa [coeff_divMonomial] using hd
  have he : (Finsupp.single 0 1 + d).degree = n + 1 := by
    simpa [Finsupp.degree_eq_weight_one] using hf hc
  have hd' : d.degree = n := by
    rw [map_add, Finsupp.degree_single] at he
    omega
  simpa [Finsupp.degree_eq_weight_one] using hd'

/-- The homogeneous remainder after division by `U` is its sole pure
`V` term. This is an actual polynomial identity. -/
theorem homogeneous_remainder_U {f : MvPolynomial (Fin 2) R} {n : ℕ}
    (hf : f.IsHomogeneous n) :
    modMonomial f (Finsupp.single 0 1) =
      C (coeff (Finsupp.single 1 n) f) * X 1 ^ n := by
  classical
  rw [C_mul_X_pow_eq_monomial]
  ext d
  by_cases he : d = Finsupp.single 1 n
  · subst d
    rw [coeff_modMonomial_of_not_le]
    · simp
    · intro hle
      have := hle 0
      simpa using this
  · rw [coeff_monomial]
    simp only [if_neg (Ne.symm he)]
    by_cases hle : Finsupp.single 0 1 ≤ d
    · exact coeff_modMonomial_of_le _ hle
    · rw [coeff_modMonomial_of_not_le _ hle]
      apply hf.coeff_eq_zero
      intro hd
      have hd0 : d 0 = 0 := by
        by_contra hz
        apply hle
        intro i
        fin_cases i <;> simp [Finsupp.single_apply] <;> omega
      have hd1 : d 1 = n := by rw [degree_fin_two, hd0, zero_add] at hd; exact hd
      apply he
      ext i
      fin_cases i <;> simp [Finsupp.single_apply, hd0, hd1]

private theorem monomial_fin_two (d : Fin 2 →₀ ℕ) (a : R) :
    monomial d a = C a * X 0 ^ d 0 * X 1 ^ d 1 := by
  rw [monomial_eq, Finsupp.prod_pow]
  simp [Fin.prod_univ_succ, mul_assoc]

private theorem eval_monomial_fin_two (q w : R) (d : Fin 2 →₀ ℕ) (a : R) :
    MvPolynomial.eval ![q, w] (monomial d a) = a * q ^ d 0 * w ^ d 1 := by
  rw [monomial_fin_two]
  simp

/-- Every homogeneous relation of a regular pencil is generated by the
incidence equation, by induction on its actual homogeneous degree. -/
theorem regular_pencil_homogeneous_relation (q w : R) (h : RegularPencilPair q w)
    (n : ℕ) (f : MvPolynomial (Fin 2) R) (hf : f.IsHomogeneous n)
    (heval : MvPolynomial.eval ![q, w] f = 0) :
    f ∈ Ideal.span ({pencilIncidenceRelation q w} : Set (MvPolynomial (Fin 2) R)) := by
  induction n generalizing f with
  | zero =>
    have hconst : f = C (coeff 0 f) := by
      have hh := homogeneousComponent_of_mem (m := 0)
        (show f ∈ homogeneousSubmodule (Fin 2) R 0 from hf)
      simpa using hh.symm
    rw [hconst] at heval ⊢
    have hz : coeff 0 f = 0 := by simpa using heval
    simp [hz]
  | succ n ih =>
    let a : R := coeff (Finsupp.single 1 (n + 1)) f
    let g : MvPolynomial (Fin 2) R := divMonomial f (Finsupp.single 0 1)
    have hsplit : f = X 0 * g + C a * X 1 ^ (n + 1) := by
      have hh := divMonomial_add_modMonomial_single f (0 : Fin 2)
      rw [homogeneous_remainder_U hf] at hh
      exact hh.symm
    have hg : g.IsHomogeneous n := homogeneous_div_U hf
    have hrel : q * MvPolynomial.eval ![q, w] g + a * w ^ (n + 1) = 0 := by
      rw [hsplit] at heval
      simpa using heval
    have ha : a ∈ Ideal.span ({q} : Set R) := by
      apply regular_pencil_pow_mem q w h a (n + 1)
      have hx : a * w ^ (n + 1) = -(q * MvPolynomial.eval ![q, w] g) := by
        linear_combination hrel
      rw [hx]
      exact (Ideal.span ({q} : Set R)).neg_mem
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ha
    have hab : a = q * b := by simpa [mul_comm] using hb.symm
    let g' : MvPolynomial (Fin 2) R := g + C (b * w) * X 1 ^ n
    have hg' : g'.IsHomogeneous n :=
      hg.add (MvPolynomial.isHomogeneous_C_mul_X_pow (b * w) 1 n)
    have hzero : MvPolynomial.eval ![q, w] g' = 0 := by
      apply h.first_regular
      have he : MvPolynomial.eval ![q, w] g' =
          MvPolynomial.eval ![q, w] g + b * w * w ^ n := by simp [g']
      rw [he]
      rw [hab, pow_succ] at hrel
      linear_combination hrel
    have hi := ih g' hg' hzero
    have hdecomp : f = X 0 * g' -
        C b * X 1 ^ n * pencilIncidenceRelation q w := by
      rw [hsplit, hab]
      simp only [g', pencilIncidenceRelation, map_mul, pow_succ]
      ring
    rw [hdecomp]
    apply Ideal.sub_mem
    · exact Ideal.mul_mem_left _ _ hi
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

private theorem reesEvaluation_monomial (q w : R) (d : Fin 2 →₀ ℕ) (a : R) :
    reesEvaluation q w (monomial d a) =
      Polynomial.C (a * q ^ d 0 * w ^ d 1) * Polynomial.X ^ d.degree := by
  rw [monomial_fin_two]
  simp only [map_mul, map_pow, reesEvaluation, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, degree_fin_two, pow_add]
  ring

/-- Taking the coefficient of `Tⁿ` in actual Rees evaluation recovers
scalar evaluation of the degree-`n` homogeneous component. -/
theorem reesEvaluation_coefficient (q w : R) (f : MvPolynomial (Fin 2) R) (n : ℕ) :
    (reesEvaluation q w f).coeff n =
      MvPolynomial.eval ![q, w] (homogeneousComponent n f) := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Polynomial.finset_sum_coeff, homogeneousComponent_apply, map_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  rw [reesEvaluation_monomial]
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hdn : d.degree = n
  · simp only [hdn, if_pos rfl, eval_monomial_fin_two]
  · simp only [if_neg hdn, if_neg (Ne.symm hdn)]

/-- Complete two-generator regular-sequence Rees-kernel presentation.
The reverse inclusion is derived from homogeneous induction and actual
polynomial coefficient identities; it is not an accepted input. -/
theorem regular_pencil_rees_kernel (q w : R) (h : RegularPencilPair q w) :
    RingHom.ker (reesEvaluation q w).toRingHom =
      Ideal.span ({pencilIncidenceRelation q w} : Set (MvPolynomial (Fin 2) R)) := by
  apply le_antisymm
  · intro f hf
    have hf' : reesEvaluation q w f = 0 := hf
    rw [← f.sum_homogeneousComponent]
    apply Ideal.sum_mem
    intro n hn
    apply regular_pencil_homogeneous_relation q w h n _
      (homogeneousComponent_isHomogeneous n f)
    rw [← reesEvaluation_coefficient, hf']
    simp
  · exact incidence_ideal_le_rees_kernel q w

/-- The actual ideal generated by the two pencil sections. -/
def pencilIdeal (q w : R) : Ideal R := Ideal.span (Set.range ![q, w])

/-- The actual image of `U ↦ qT`, `V ↦ wT` is Mathlib's Rees algebra,
not merely an unnamed subring of the polynomial ambient ring. -/
theorem reesEvaluation_range (q w : R) :
    (reesEvaluation q w).range = reesAlgebra (pencilIdeal q w) := by
  rw [← adjoin_monomial_eq_reesAlgebra]
  change (reesEvaluation q w).range =
    Algebra.adjoin R (Submodule.map (Polynomial.monomial 1 : R →ₗ[R] Polynomial R)
      (Submodule.span R (Set.range ![q, w])) : Set (Polynomial R))
  rw [Submodule.map_span, Algebra.adjoin_span, ← Set.range_comp]
  unfold reesEvaluation
  rw [← Algebra.adjoin_range_eq_range_aeval]
  congr 1
  congr 1
  funext i
  fin_cases i <;> simp [Polynomial.C_mul_X_eq_monomial]

/-- The incidence quotient is the actual two-generator Rees algebra.
Its input is regularity of the pair, with no supplied presentation. -/
def regularPencilReesPresentation (q w : R) (h : RegularPencilPair q w) :
    (MvPolynomial (Fin 2) R ⧸
      Ideal.span ({pencilIncidenceRelation q w} : Set (MvPolynomial (Fin 2) R))) ≃ₐ[R]
        reesAlgebra (pencilIdeal q w) :=
  ((Ideal.quotientEquivAlgOfEq R (regular_pencil_rees_kernel q w h).symm).trans
    (Ideal.quotientKerEquivRange (reesEvaluation q w))).trans
      (Subalgebra.equivOfEq _ _ (reesEvaluation_range q w))

end ArithCoh.Parshin.PrymFixedModelRealization
