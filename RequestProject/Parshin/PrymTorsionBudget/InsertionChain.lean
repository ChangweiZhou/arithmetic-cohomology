import RequestProject.Parshin.PrymTorsionBudget.Bosonization

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymTorsionBudget

/-!
This file consumes the individual Wentworth point-insertion identities,
rather than assuming an inequality for their final spectral combination.
For a nontrivial two-torsion eta on a genus-three curve, a nonzero section
of K tensor eta has an effective divisor D of degree four, and
(K tensor eta)(D) is isomorphic to K squared. Its four points may repeat.
H1 vanishes before and after each insertion. Green-normalized insertion
metrics give an admissible final metric, hence differ from the reference
admissible metric by a constant; that constant does not change the operator.
The geometric facts, Dolbeault operators, and analytic insertion theorem
remain external producers of the step equalities below. They are not
constructed or asserted as axioms here.
-/

/-- The logarithmic insertion cost, including its universal constant.
The inputs a and b are logarithms of the Toeplitz determinant and Bergman
evaluation density, respectively, rather than prescribed spectral bounds. -/
def insertionTotal {J : Type*} [Fintype J] (a b : J → ℝ) (c : ℝ) : ℝ :=
  ∑ j, (a j - b j - c)

/-- The part of the insertion cost before subtracting the point constant. -/
def insertionVariableTotal {J : Type*} [Fintype J] (a b : J → ℝ) : ℝ :=
  ∑ j, (a j - b j)

theorem insertion_total_constant {J : Type*} [Fintype J]
    (a b : J → ℝ) (c : ℝ) :
    insertionTotal a b c =
      insertionVariableTotal a b - (Fintype.card J : ℝ) * c := by
  simp [insertionTotal, insertionVariableTotal, Finset.sum_sub_distrib]

/-- Four successive spectral differences telescope without any estimate. -/
theorem four_step_telescope (t : Fin 5 → ℝ) :
    (∑ j : Fin 4, (t j.succ - t j.castSucc)) = t 4 - t 0 := by
  simp [Fin.sum_univ_succ]
  ring

/-- Individual point-insertion identities imply the endpoint identity. -/
theorem four_insertion_endpoint (t : Fin 5 → ℝ) (a b : Fin 4 → ℝ)
    (hstep : ∀ j, t j.succ - t j.castSucc =
      a j - b j - Real.log (2 * Real.pi)) :
    t 4 - t 0 = insertionTotal a b (Real.log (2 * Real.pi)) := by
  rw [← four_step_telescope t]
  exact Finset.sum_congr rfl (fun j _ => hstep j)

theorem four_insertion_constant (a b : Fin 4 → ℝ) :
    insertionTotal a b (Real.log (2 * Real.pi)) =
      insertionVariableTotal a b - 4 * Real.log (2 * Real.pi) := by
  simpa using insertion_total_constant a b (Real.log (2 * Real.pi))

/-- A general finite packet whose members share the same final bundle.
The coefficient depends on the number of members and their weight. -/
def weightedSpectralCombination {E : Type*} [Fintype E]
    (w logT₂ : ℝ) (logT : E → ℝ) : ℝ :=
  -(logT₂ / 2) + w * ∑ eta, logT eta / 2

theorem common_endpoint_combination {E : Type*} [Fintype E]
    (w logT₂ : ℝ) (logT cost : E → ℝ)
    (hendpoint : ∀ eta, logT₂ - logT eta = cost eta) :
    weightedSpectralCombination w logT₂ logT =
      ((w * (Fintype.card E : ℝ) - 1) / 2) * logT₂ -
        (w / 2) * ∑ eta, cost eta := by
  have hmember : ∀ eta, logT eta = logT₂ - cost eta := by
    intro eta
    linarith [hendpoint eta]
  simp_rw [weightedSpectralCombination, hmember]
  simp only [sub_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.sum_div]
  ring

/-- The 63 four-step chains have the same degree-eight endpoint. -/
theorem genus_three_four_insertion_endpoints
    (logT₂ : ℝ) (logT : Fin 63 → ℝ) (t : Fin 63 → Fin 5 → ℝ)
    (a b : Fin 63 → Fin 4 → ℝ)
    (hstart : ∀ eta, t eta 0 = logT eta)
    (hfinish : ∀ eta, t eta 4 = logT₂)
    (hstep : ∀ eta j, t eta j.succ - t eta j.castSucc =
      a eta j - b eta j - Real.log (2 * Real.pi)) :
    ∀ eta, logT₂ - logT eta =
      insertionTotal (a eta) (b eta) (Real.log (2 * Real.pi)) := by
  intro eta
  simpa only [hstart, hfinish] using
    four_insertion_endpoint (t eta) (a eta) (b eta) (hstep eta)

/-- Exact torsion ledger produced by the individual point identities.
Neither the insertion sum nor the degree-eight torsion is bounded here. -/
theorem genus_three_insertion_spectral_ledger
    (logT₂ : ℝ) (logT : Fin 63 → ℝ) (t : Fin 63 → Fin 5 → ℝ)
    (a b : Fin 63 → Fin 4 → ℝ)
    (hstart : ∀ eta, t eta 0 = logT eta)
    (hfinish : ∀ eta, t eta 4 = logT₂)
    (hstep : ∀ eta j, t eta j.succ - t eta j.castSucc =
      a eta j - b eta j - Real.log (2 * Real.pi)) :
    spectralCombination logT₂ logT = (5 / 2) * logT₂ -
      (1 / 21) * ∑ eta,
        insertionTotal (a eta) (b eta) (Real.log (2 * Real.pi)) := by
  have h := common_endpoint_combination (2 / 21 : ℝ) logT₂ logT
    (fun eta => insertionTotal (a eta) (b eta) (Real.log (2 * Real.pi)))
    (genus_three_four_insertion_endpoints logT₂ logT t a b hstart hfinish hstep)
  norm_num [weightedSpectralCombination, spectralCombination] at h ⊢
  exact h

/-- Removing all 252 point constants contributes exactly 12 log(2 pi). -/
theorem genus_three_insertion_point_constant (a b : Fin 63 → Fin 4 → ℝ) :
    (1 / 21 : ℝ) * ∑ eta,
        insertionTotal (a eta) (b eta) (Real.log (2 * Real.pi)) =
      (1 / 21 : ℝ) * ∑ eta, insertionVariableTotal (a eta) (b eta) -
        12 * Real.log (2 * Real.pi) := by
  simp_rw [four_insertion_constant]
  simp only [Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem genus_three_insertion_variable_ledger
    (logT₂ : ℝ) (logT : Fin 63 → ℝ) (t : Fin 63 → Fin 5 → ℝ)
    (a b : Fin 63 → Fin 4 → ℝ)
    (hstart : ∀ eta, t eta 0 = logT eta)
    (hfinish : ∀ eta, t eta 4 = logT₂)
    (hstep : ∀ eta j, t eta j.succ - t eta j.castSucc =
      a eta j - b eta j - Real.log (2 * Real.pi)) :
    spectralCombination logT₂ logT = (5 / 2) * logT₂ -
      (1 / 21) * ∑ eta, insertionVariableTotal (a eta) (b eta) +
        12 * Real.log (2 * Real.pi) := by
  rw [genus_three_insertion_spectral_ledger logT₂ logT t a b
    hstart hfinish hstep, genus_three_insertion_point_constant]
  ring

/-- Sufficient analytic inputs with their correct one-sided directions:
an upper bound for the averaged insertion cost and a lower bound for the
degree-eight log determinant give a lower bound for rho. -/
theorem genus_three_insertion_lower_bound
    (logT₂ L A : ℝ) (logT : Fin 63 → ℝ) (t : Fin 63 → Fin 5 → ℝ)
    (a b : Fin 63 → Fin 4 → ℝ)
    (hstart : ∀ eta, t eta 0 = logT eta)
    (hfinish : ∀ eta, t eta 4 = logT₂)
    (hstep : ∀ eta j, t eta j.succ - t eta j.castSucc =
      a eta j - b eta j - Real.log (2 * Real.pi))
    (hdegreeEight : L ≤ logT₂)
    (hcost : (1 / 21 : ℝ) * ∑ eta,
      insertionTotal (a eta) (b eta) (Real.log (2 * Real.pi)) ≤ A) :
    (5 / 2) * L - A ≤ spectralCombination logT₂ logT := by
  rw [genus_three_insertion_spectral_ledger logT₂ logT t a b
    hstart hfinish hstep]
  linarith

/-- The exact remaining joint estimate, which is weaker than separate
uniform bounds for the two terms in the insertion ledger. -/
theorem genus_three_insertion_lower_bound_iff
    (logT₂ L : ℝ) (logT : Fin 63 → ℝ) (t : Fin 63 → Fin 5 → ℝ)
    (a b : Fin 63 → Fin 4 → ℝ)
    (hstart : ∀ eta, t eta 0 = logT eta)
    (hfinish : ∀ eta, t eta 4 = logT₂)
    (hstep : ∀ eta j, t eta j.succ - t eta j.castSucc =
      a eta j - b eta j - Real.log (2 * Real.pi)) :
    L ≤ spectralCombination logT₂ logT ↔
      (1 / 21 : ℝ) * ∑ eta,
        insertionTotal (a eta) (b eta) (Real.log (2 * Real.pi)) ≤
          (5 / 2) * logT₂ - L := by
  rw [genus_three_insertion_spectral_ledger logT₂ logT t a b
    hstart hfinish hstep]
  constructor <;> intro h <;> linarith

/-- Converter for spectral operator conventions only. Wentworth's
Addendum, Lemma 4.1 and section 4(i), gives the displayed member relations
when Box_BGS = Box_Wentworth / 2: zeta_4(0) = -2/3 and zeta_8(0) = -8/3.
This does not identify the additional L2 or determinant-line conventions. -/
theorem genus_three_bgs_half_operator_converter
    (logT₂W logT₂B : ℝ) (logTW logTB : Fin 63 → ℝ)
    (h₂ : logT₂B = logT₂W + (8 / 3) * Real.log 2)
    (hmember : ∀ eta, logTB eta = logTW eta + (2 / 3) * Real.log 2) :
    spectralCombination logT₂B logTB =
      spectralCombination logT₂W logTW + (2 / 3) * Real.log 2 := by
  simp_rw [spectralCombination, h₂, hmember, add_div]
  simp only [Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end ArithCoh.Parshin.PrymTorsionBudget
