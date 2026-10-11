import RequestProject.Faltings.Calculus.ReducibleDivisorPoleGap
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Faltings 1984 pp.422-423: actual reducible-divisor convolution, step 1

For a positive divisor D of generic degree d which splits as
D = A + B, deg(A)>0, deg(B)>0, the source bounds its weighted
Dirichlet sum by the sum over ALL ordered positive pairs (A,B).

A red flag in naive conditional formalizations is to take the
convolution inequality itself as an assumption. Here it is DERIVED:
  1. choose one ordered positive split of every reducible D;
  2. prove the chosen-pair map is INJECTIVE by recovering D=A+B;
  3. prove w(D)=w(A)w(B) from multiplicativity;
  4. apply the nonnegative infinite-sum injection comparison.

No hypothesis assumes the desired series inequality. The target pair
index is restricted to deg(A)+deg(B)=d, so this is genuinely stronger
than a useless bound by all possible divisors of arbitrary degree.

The remaining two pieces are (a) exact regrouping of this pair index
over 1<=j<d with Tonelli, and (b) constructing the original Arakelov
effective-divisor addition/degree/height on the quotient by -2-curves.
This file does not discharge (a)/(b) and is unverified Lean WIP.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {Div : Type*} [AddCommMonoid Div]
variable (degree : Div → ℕ) (d : ℕ)

/-- An effective degree-d divisor admitting a decomposition into two
genuinely positive-degree effective divisors. -/
def IsReducibleAtDegree (D : Div) : Prop :=
  degree D = d ∧
    ∃ A B : Div, 0 < degree A ∧ 0 < degree B ∧ A + B = D

/-- Only degree-d ordered pairs are included in the series majorant. -/
def IsPositivePairAtDegree (p : Div × Div) : Prop :=
  0 < degree p.1 ∧ 0 < degree p.2 ∧ degree p.1 + degree p.2 = d

noncomputable def reducibleChosenLeft
    (D : {D : Div // IsReducibleAtDegree degree d D}) : Div :=
  Classical.choose D.property.2

noncomputable def reducibleChosenRight
    (D : {D : Div // IsReducibleAtDegree degree d D}) : Div :=
  Classical.choose (Classical.choose_spec D.property.2)

/-- The original reducible witness, exposed so no equality of divisors
or positivity is silently provided by a structure type. -/
theorem reducibleChosenSplit_spec
    (D : {D : Div // IsReducibleAtDegree degree d D}) :
    0 < degree (reducibleChosenLeft degree d D) ∧
    0 < degree (reducibleChosenRight degree d D) ∧
    reducibleChosenLeft degree d D +
      reducibleChosenRight degree d D = D.val :=
  Classical.choose_spec (Classical.choose_spec D.property.2)

noncomputable def reducibleSelectedPair
    (hDegreeAdd : ∀ A B : Div,
      degree (A+B) = degree A + degree B)
    (D : {D : Div // IsReducibleAtDegree degree d D}) :
    {p : Div × Div // IsPositivePairAtDegree degree d p} :=
  ⟨(reducibleChosenLeft degree d D,
    reducibleChosenRight degree d D), by
    obtain ⟨hLeft, hRight, hSplit⟩ :=
      reducibleChosenSplit_spec degree d D
    refine ⟨hLeft, hRight, ?_⟩
    have hdeg := congrArg degree hSplit
    rw [hDegreeAdd] at hdeg
    exact hdeg.trans D.property.1⟩

/-- No double-counting from the choice of one split: its ordered pair
reconstructs the original divisor by addition. -/
theorem reducibleSelectedPair_injective
    (hDegreeAdd : ∀ A B : Div,
      degree (A+B) = degree A + degree B) :
    Function.Injective (reducibleSelectedPair degree d hDegreeAdd) := by
  intro D E hDE
  apply Subtype.ext
  have hL :
      reducibleChosenLeft degree d D =
        reducibleChosenLeft degree d E :=
    congrArg (fun p => p.val.1) hDE
  have hR :
      reducibleChosenRight degree d D =
        reducibleChosenRight degree d E :=
    congrArg (fun p => p.val.2) hDE
  calc
    D.val = reducibleChosenLeft degree d D +
        reducibleChosenRight degree d D :=
      (reducibleChosenSplit_spec degree d D).2.2.symm
    _ = reducibleChosenLeft degree d E +
        reducibleChosenRight degree d E := by rw [hL, hR]
    _ = E.val := (reducibleChosenSplit_spec degree d E).2.2

/-- The genuine infinite weighted majorant over ordered positive
degree-d pairs. Weight multiplicativity is the source height-additivity
calculation; the inequality is the OUTPUT, not an input. -/
theorem reducible_tsum_le_positive_pair_tsum
    (hDegreeAdd : ∀ A B : Div,
      degree (A+B) = degree A + degree B)
    (weight : Div → ℝ≥0∞)
    (hWeightMul : ∀ A B : Div,
      weight (A+B) = weight A * weight B) :
    (∑' D : {D : Div // IsReducibleAtDegree degree d D},
      weight D.val) ≤
      ∑' p : {p : Div × Div // IsPositivePairAtDegree degree d p},
        weight p.val.1 * weight p.val.2 := by
  have hinj :=
    reducibleSelectedPair_injective degree d hDegreeAdd
  have hTerm (D : {D : Div // IsReducibleAtDegree degree d D}) :
      weight D.val =
        weight (reducibleSelectedPair degree d hDegreeAdd D).val.1 *
          weight (reducibleSelectedPair degree d hDegreeAdd D).val.2 := by
    change weight D.val =
      weight (reducibleChosenLeft degree d D) *
        weight (reducibleChosenRight degree d D)
    calc
      weight D.val = weight (reducibleChosenLeft degree d D +
        reducibleChosenRight degree d D) := by
          rw [(reducibleChosenSplit_spec degree d D).2.2]
      _ = _ := hWeightMul _ _
  exact Summable.tsum_le_tsum_of_inj
    (reducibleSelectedPair degree d hDegreeAdd) hinj
    (fun p _ => zero_le (weight p.val.1 * weight p.val.2))
    (fun D => le_of_eq (hTerm D))
    ENNReal.summable ENNReal.summable

end ArithCoh.Faltings.Calculus
