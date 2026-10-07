import RequestProject.Parshin.PrymMultiNode.Transvections

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
open scoped BigOperators

namespace ArithCoh.Parshin.PrymMultiNode

def basisCycle (i : Fin 3) : Vector 3 := Pi.single i 1
def independentTwo : Fin 2 → Vector 3 := ![basisCycle 0, basisCycle 1]
def independentThree : Fin 3 → Vector 3 := ![basisCycle 0, basisCycle 1, basisCycle 2]
def thetaCycles : Fin 3 → Vector 3 :=
  ![basisCycle 0, basisCycle 1, basisCycle 0 + basisCycle 1]
def k4Cycles : Fin 6 → Vector 3 :=
  ![basisCycle 0, basisCycle 1, basisCycle 2,
    basisCycle 0 + basisCycle 1, basisCycle 0 + basisCycle 2,
    basisCycle 1 + basisCycle 2]

def characterWeight {k : ℕ} (e : Vector k) : ℕ :=
  (Finset.univ.filter (fun i => e i = 1)).card

def orbitCount {g k : ℕ} (v : Fin k → Vector g) (n : ℕ) : ℕ :=
  ((orbitPartition v).filter (fun O => O.card = n)).card

theorem label_count : (nonzeroLabels 3).card = 63 := by decide +kernel

/-- All seven nonzero vanishing cycles have the same one-node census. -/
theorem single_cycle_fixed_count : ∀ v : Vector 3, v ≠ 0 →
    fixedCount (fun _ : Fin 1 => v) (fun _ => 1) = 31 := by decide +kernel

theorem single_cycle_orbit_census : ∀ v : Vector 3, v ≠ 0 →
    orbitCount (fun _ : Fin 1 => v) 1 = 31 ∧
    orbitCount (fun _ : Fin 1 => v) 2 = 16 ∧
    (orbitPartition (fun _ : Fin 1 => v)).card = 47 := by decide +kernel

theorem independent_two_orbit_census :
    orbitCount independentTwo 1 = 15 ∧ orbitCount independentTwo 2 = 16 ∧
    orbitCount independentTwo 4 = 4 ∧ (orbitPartition independentTwo).card = 35 :=
  by decide +kernel

theorem independent_three_orbit_census :
    orbitCount independentThree 1 = 7 ∧ orbitCount independentThree 2 = 12 ∧
    orbitCount independentThree 4 = 6 ∧ orbitCount independentThree 8 = 1 ∧
    (orbitPartition independentThree).card = 26 := by decide +kernel

/-- The three theta cycles are dependent as vectors, but all three actual
commuting transvections participate in the action. -/
theorem theta_orbit_census :
    orbitCount thetaCycles 1 = 15 ∧ orbitCount thetaCycles 4 = 12 ∧
    (orbitPartition thetaCycles).card = 27 := by decide +kernel

theorem k4_orbit_census :
    orbitCount k4Cycles 1 = 7 ∧ orbitCount k4Cycles 8 = 7 ∧
    (orbitPartition k4Cycles).card = 14 := by decide +kernel

/-- Finite Fourier traces of the actual label action, with three literal
permutation coordinates at every label. No geometric Hodge action or
eigenspace diagonalization is asserted by this census. -/
theorem independent_two_character_trace : ∀ e : Vector 2,
    characterTraceMultiplicity independentTwo e =
      (if characterWeight e = 0 then 105 else
       if characterWeight e = 1 then 36 else 12) := by decide +kernel

theorem independent_three_character_trace : ∀ e : Vector 3,
    characterTraceMultiplicity independentThree e =
      (if characterWeight e = 0 then 78 else
       if characterWeight e = 1 then 27 else
       if characterWeight e = 2 then 9 else 3) := by decide +kernel

theorem theta_character_trace : ∀ e : Vector 3,
    characterTraceMultiplicity thetaCycles e =
      (if characterWeight e = 0 then 81 else
       if characterWeight e = 1 then 24 else
       if characterWeight e = 2 then 12 else 0) := by decide +kernel

theorem k4_trivial_character_trace : characterTraceMultiplicity k4Cycles 0 = 42 :=
  by decide +kernel

theorem k4_character_trace_histogram :
    (Finset.univ.filter (fun e : Vector 6 => characterTraceMultiplicity k4Cycles e = 3)).card = 7 ∧
    (Finset.univ.filter (fun e : Vector 6 => characterTraceMultiplicity k4Cycles e = 6)).card = 21 ∧
    (Finset.univ.filter (fun e : Vector 6 => characterTraceMultiplicity k4Cycles e = 0)).card = 35 ∧
    (Finset.univ.filter (fun e : Vector 6 => characterTraceMultiplicity k4Cycles e = 42)).card = 1 :=
  by decide +kernel

theorem character_trace_total :
    (∑ e : Vector 2, characterTraceMultiplicity independentTwo e) = 189 ∧
    (∑ e : Vector 3, characterTraceMultiplicity independentThree e) = 189 ∧
    (∑ e : Vector 3, characterTraceMultiplicity thetaCycles e) = 189 ∧
    (∑ e : Vector 6, characterTraceMultiplicity k4Cycles e) = 189 := by decide +kernel

theorem k4_individual_generator_fixed_count : ∀ i : Fin 6,
    fixedCount k4Cycles (Pi.single i 1) = 31 := by decide +kernel

/-- The negative-character trace for every individual K4 ghost is 48;
simultaneous nontrivial-character mass must not be confused with this. -/
theorem k4_individual_negative_trace : ∀ i : Fin 6,
    (∑ e : Vector 6, if e i = 1 then characterTraceMultiplicity k4Cycles e else 0) = 48 :=
  by decide +kernel

theorem theta_cycle_dependency : thetaCycles 2 = thetaCycles 0 + thetaCycles 1 := rfl

end ArithCoh.Parshin.PrymMultiNode
