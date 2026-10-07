module
public import RequestProject.Parshin.PrymPair.Labels
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymOneNodeMetric
open PrymPair

/-- Canonical nonzero branch labels, for the collision of indices 1 and 2. -/
def metricLabels : Finset Label := twoLabels ∪ fourLabels

/-- Squared Hodge-norm exponents of the factor-form bases. Their geometric
identification uses the supplied factor curves and one-node plumbing input. -/
def hodgeWeights (S : Label) : Fin 2 → ℕ :=
  if S.card = 2 then
    if 1 ∉ S ∧ 2 ∉ S then ![1,0] else ![0,0]
  else ![if 1 ∉ S ∧ 2 ∉ S then 1 else 0, if 1 ∈ S ∧ 2 ∈ S then 1 else 0]

def squareWeights (S : Label) : Fin 3 → ℕ :=
  ![2*hodgeWeights S 0,hodgeWeights S 0+hodgeWeights S 1,2*hodgeWeights S 1]

def gradedColumns : Finset (Label × Fin 3) := metricLabels.product Finset.univ

theorem metricLabels_card : metricLabels.card = 63 := by decide

theorem two_toric_count :
    (twoLabels.filter (fun S => hodgeWeights S 0 + hodgeWeights S 1 = 1)).card = 15 := by
  decide

theorem four_toric_count :
    (fourLabels.filter (fun S => hodgeWeights S 0 + hodgeWeights S 1 = 1)).card = 15 := by
  decide

theorem toric_count :
    (metricLabels.filter (fun S => hodgeWeights S 0 + hodgeWeights S 1 = 1)).card = 30 := by
  decide

theorem bounded_count :
    (metricLabels.filter (fun S => hodgeWeights S 0 + hodgeWeights S 1 = 0)).card = 33 := by
  decide

theorem no_two_toric_directions :
    ∀ S ∈ metricLabels, hodgeWeights S 0 + hodgeWeights S 1 ≤ 1 := by decide

theorem gradedColumns_card : gradedColumns.card = 189 := by decide

theorem square_weight_zero_count :
    (gradedColumns.filter (fun j => squareWeights j.1 j.2 = 0)).card = 129 := by decide

theorem square_weight_one_count :
    (gradedColumns.filter (fun j => squareWeights j.1 j.2 = 1)).card = 30 := by decide

theorem square_weight_two_count :
    (gradedColumns.filter (fun j => squareWeights j.1 j.2 = 2)).card = 30 := by decide

theorem old_weights :
    squareWeights {0,1} = ![0,0,0] ∧ squareWeights {0,2,3,4} = ![0,0,0] := by decide

theorem repair_weights :
    squareWeights {2,5} = ![0,0,0] ∧ squareWeights {1,2,3,4} = ![0,1,2] := by decide

theorem mixed_selected_weight_sum :
    squareWeights {0,1} 0 + squareWeights {0,1} 1 + squareWeights {0,1} 2 +
      squareWeights {0,2,3,4} 2 + squareWeights {1,2,3,4} 2 +
      squareWeights {0,2,3,4} 1 = 2 := by decide

end ArithCoh.Parshin.PrymOneNodeMetric
