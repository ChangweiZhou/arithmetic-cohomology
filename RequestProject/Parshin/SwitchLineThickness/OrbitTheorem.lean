import RequestProject.Parshin.SwitchLineThickness.Normalization
import RequestProject.Parshin.SwitchLineThickness.OrbitCertificate
import RequestProject.Parshin.SwitchLineThickness.Orbits.Part0
import RequestProject.Parshin.SwitchLineThickness.Orbits.Part1
import RequestProject.Parshin.SwitchLineThickness.Orbits.Part2
import RequestProject.Parshin.SwitchLineThickness.Orbits.Part3
import RequestProject.Parshin.SwitchLineThickness.Orbits.Part4
import RequestProject.Parshin.SwitchLineThickness.Orbits.Part5
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem partitions (c : Case) : ∀ i x, labels c (kernelRotation (representatives c i) x)=labels c x := by
  fin_cases c
  · exact partition_0
  · exact partition_1
  · exact partition_2
  · exact partition_3
  · exact partition_4
  · exact partition_5
  · exact partition_6
  · exact partition_7
  · exact partition_8
  · exact partition_9
  · exact partition_10
  · exact partition_11
  · exact partition_12
  · exact partition_13
  · exact partition_14
  · exact partition_15
  · exact partition_16
  · exact partition_17
  · exact partition_18
  · exact partition_19
  · exact partition_20
  · exact partition_21
  · exact partition_22
  · exact partition_23

theorem reachability (c : Case) : ∀ x, run (representatives c) (paths c x) (roots c (labels c x))=x := by
  fin_cases c
  · exact paths_0
  · exact paths_1
  · exact paths_2
  · exact paths_3
  · exact paths_4
  · exact paths_5
  · exact paths_6
  · exact paths_7
  · exact paths_8
  · exact paths_9
  · exact paths_10
  · exact paths_11
  · exact paths_12
  · exact paths_13
  · exact paths_14
  · exact paths_15
  · exact paths_16
  · exact paths_17
  · exact paths_18
  · exact paths_19
  · exact paths_20
  · exact paths_21
  · exact paths_22
  · exact paths_23

theorem actual_counts (c : Case) : ∀ r, (cell c r).card=counts c r := by
  fin_cases c
  · exact counts_0
  · exact counts_1
  · exact counts_2
  · exact counts_3
  · exact counts_4
  · exact counts_5
  · exact counts_6
  · exact counts_7
  · exact counts_8
  · exact counts_9
  · exact counts_10
  · exact counts_11
  · exact counts_12
  · exact counts_13
  · exact counts_14
  · exact counts_15
  · exact counts_16
  · exact counts_17
  · exact counts_18
  · exact counts_19
  · exact counts_20
  · exact counts_21
  · exact counts_22
  · exact counts_23

theorem actual_split_counts (c : Case) : ∀ r i, ((cell c r).filter (fun x => split (representatives c i) x)).card=splitCounts c r i := by
  fin_cases c
  · exact split_counts_0
  · exact split_counts_1
  · exact split_counts_2
  · exact split_counts_3
  · exact split_counts_4
  · exact split_counts_5
  · exact split_counts_6
  · exact split_counts_7
  · exact split_counts_8
  · exact split_counts_9
  · exact split_counts_10
  · exact split_counts_11
  · exact split_counts_12
  · exact split_counts_13
  · exact split_counts_14
  · exact split_counts_15
  · exact split_counts_16
  · exact split_counts_17
  · exact split_counts_18
  · exact split_counts_19
  · exact split_counts_20
  · exact split_counts_21
  · exact split_counts_22
  · exact split_counts_23

theorem quarter_arithmetic (c : Case) : ∀ r i, counts c r ≤ 4*splitCounts c r i := by
  fin_cases c
  · exact quarter_0
  · exact quarter_1
  · exact quarter_2
  · exact quarter_3
  · exact quarter_4
  · exact quarter_5
  · exact quarter_6
  · exact quarter_7
  · exact quarter_8
  · exact quarter_9
  · exact quarter_10
  · exact quarter_11
  · exact quarter_12
  · exact quarter_13
  · exact quarter_14
  · exact quarter_15
  · exact quarter_16
  · exact quarter_17
  · exact quarter_18
  · exact quarter_19
  · exact quarter_20
  · exact quarter_21
  · exact quarter_22
  · exact quarter_23


theorem run_agrees (c : Config) (word : List (Fin 4)) (x : Kernel) :
    Orbit.run (fun i => kernelRotation (c i)) word x=run c word x := by
  induction word generalizing x with
  | nil => rfl
  | cons i is ih => exact ih (kernelRotation (c i) x)

def certificate (c : Case) : Orbit.Certificate
    (fun i => kernelRotation (representatives c i)) (labels c) where
  root := roots c
  path := paths c
  invariant := partitions c
  reaches x := by rw [run_agrees]; exact reachability c x

theorem representative_quarter (c : Case) : Orbit.Quarter
    (fun i => kernelRotation (representatives c i)) (fun i => split (representatives c i)) := by
  apply Orbit.quarter_certificate _ _ (labels c) (certificate c)
  intro r i
  change (cell c r).card ≤ 4*((cell c r).filter (fun x => split (representatives c i) x)).card
  rw [actual_counts,actual_split_counts]
  exact quarter_arithmetic c r i

/-- Universal over all four rotation choices satisfying the specified
nonidentity infinity relation; no selected orbit or stabilizer is assumed. -/
theorem all_configuration_quarter (c : Config) (h : product c=infinity) :
    Orbit.Quarter (fun i => kernelRotation (c i)) (fun i => split (c i)) :=
  Orbit.quarter_conjugate _ _ _ _ (transport c) (transport_action c h)
    (transport_split c h) (representative_quarter (chosenCase c))

theorem orbit_nonempty (c : Config) (x : Kernel) :
    0<(Orbit.orbit (fun i => kernelRotation (c i)) x).card := by
  classical
  apply Finset.card_pos.mpr
  refine ⟨x,?_⟩
  simp only [Orbit.orbit,Finset.mem_filter,Finset.mem_univ,true_and]
  exact .refl x

def fraction (c : Config) (x : Kernel) (i : Fin 4) : ℝ :=
  (((Orbit.orbit (fun i => kernelRotation (c i)) x).filter (fun y => split (c i) y)).card:ℝ)/
    (Orbit.orbit (fun i => kernelRotation (c i)) x).card

theorem quarter_fraction (c : Config) (h : product c=infinity) (x : Kernel) (i : Fin 4) :
    (1/4:ℝ) ≤ fraction c x i :=
  Orbit.fraction_lower _ _ (orbit_nonempty c x) (all_configuration_quarter c h x i)

theorem no_zero_fraction (c : Config) (h : product c=infinity) (x : Kernel) (i : Fin 4) :
    0<fraction c x i := lt_of_lt_of_le (by norm_num) (quarter_fraction c h x i)
/-- The finite-model quarter bound is sharp, independently of whether
its minimal discriminant account is attained by an arithmetic family. -/
theorem quarter_attained : product (representatives 0)=infinity ∧
    fraction (representatives 0) 39 0=1/4 := by
  constructor
  · decide +kernel
  · simp only [fraction,Orbit.orbit_eq_cell _ _ (certificate 0) 39]
    change (((cell 0 (labels 0 39)).filter (fun y => split (representatives 0 0) y)).card:ℝ)/
      (cell 0 (labels 0 39)).card=1/4
    rw [actual_split_counts,actual_counts]
    norm_num [labels,counts,splitCounts]
end ArithCoh.Parshin.SwitchLineThickness.Model
