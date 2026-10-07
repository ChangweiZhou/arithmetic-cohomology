module
public import RequestProject.Parshin.PrymTriple.Weights
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
@[expose] public section
noncomputable section
attribute [local instance 2000] Finset.decidableDforallFinset
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary

theorem changed_pair_count : ∀ C∈triples,
    (twoLabels.filter (fun I => hit C I=0)).card=10 := by decide +kernel

theorem changed_four_count : ∀ C∈triples,
    (fourLabels.filter (fun S => hit C S=0 ∨ hit C S=3)).card=5 := by decide +kernel

theorem toric_pair_count : ∀ C∈triples,
    (twoLabels.filter (fun I => hit C I=1)).card=15 := by decide +kernel

theorem toric_four_count : ∀ C∈triples,
    (fourLabels.filter (fun S => hit C S=1 ∨ hit C S=2)).card=30 := by decide +kernel

theorem census : ∀ C∈triples,
    (goodLabels.filter (fun z => 2*internalEdges C z=2 ∧ hodgeChanges C z=0 ∧ grade C z=0)).card=180 ∧
    (goodLabels.filter (fun z => 2*internalEdges C z=0 ∧ hodgeChanges C z=1 ∧ grade C z=1)).card=240 ∧
    (goodLabels.filter (fun z => 2*internalEdges C z=4 ∧ hodgeChanges C z=0 ∧ grade C z=2)).card=120 ∧
    (goodLabels.filter (fun z => 2*internalEdges C z=0 ∧ hodgeChanges C z=2 ∧ grade C z=4)).card=20 := by decide +kernel

end ArithCoh.Parshin.PrymTriple
