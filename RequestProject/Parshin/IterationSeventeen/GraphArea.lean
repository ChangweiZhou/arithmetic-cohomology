import RequestProject.Parshin.IterationSeventeen.GraphMeasure

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set MeasureTheory
namespace ArithCoh.Parshin.IterationSeventeen

theorem component_support_mass (e : ℝ) (he : 0<e) (heb : e≤1/100) (j k : Fin 3) :
    patchGraphMeasure e he heb j (graphPatchSupport e he heb k) =
      if j=k then patchGraphMeasure e he heb j univ else 0 := by
  rw [patchGraphMeasure,Measure.map_apply (physical_graph_embedding e he heb j).measurable
    (graph_patch_support_measurable e he heb k)]
  split_ifs with hjk
  · subst k
    have hpre : ((physicalDisc e j).restrict (physicalGraph e he heb j)) ⁻¹'
        graphPatchSupport e he heb j = univ := by
      ext x
      change (∃ y : physicalDisc e j, physicalGraph e he heb j y = physicalGraph e he heb j x) ↔ True
      exact iff_true_intro ⟨x,rfl⟩
    rw [hpre]
    exact (Measure.map_apply (physical_graph_embedding e he heb j).measurable
      MeasurableSet.univ).symm.trans (by simp)
  · have hpre : ((physicalDisc e j).restrict (physicalGraph e he heb j)) ⁻¹'
        graphPatchSupport e he heb k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (Set.disjoint_left.mp (graph_supports_disjoint e he heb hjk))
        ⟨x,rfl⟩ hx
    rw [hpre,measure_empty]

theorem total_support_mass (e : ℝ) (he : 0<e) (heb : e≤1/100) (k : Fin 3) :
    graphPatchMeasure e he heb (graphPatchSupport e he heb k) =
      patchGraphMeasure e he heb k univ := by
  unfold graphPatchMeasure
  rw [Measure.finset_sum_apply Finset.univ (fun j : Fin 3 => patchGraphMeasure e he heb j) (graphPatchSupport e he heb k)]
  simp_rw [component_support_mass]
  simp

def orderedGraphSupport (e : ℝ) (he : 0<e) (heb : e≤1/100)
    (p : Equiv.Perm (Fin 3)) : Set (Fin 3 → ℂ × ℂ) :=
  univ.pi (fun j => graphPatchSupport e he heb (p j))

def sixGraphSupport (e : ℝ) (he : 0<e) (heb : e≤1/100) : Set (Fin 3 → ℂ × ℂ) :=
  ⋃ p : Equiv.Perm (Fin 3), orderedGraphSupport e he heb p

theorem ordered_graph_support_measurable (e : ℝ) (he : 0<e) (heb : e≤1/100)
    (p : Equiv.Perm (Fin 3)) : MeasurableSet (orderedGraphSupport e he heb p) :=
  MeasurableSet.univ_pi (fun _ => graph_patch_support_measurable e he heb _)

theorem six_graph_support_measurable (e : ℝ) (he : 0<e) (heb : e≤1/100) :
    MeasurableSet (sixGraphSupport e he heb) :=
  MeasurableSet.iUnion (fun p => ordered_graph_support_measurable e he heb p)

theorem ordered_graph_support_mass (e : ℝ) (he : 0<e) (heb : e≤1/100)
    (p : Equiv.Perm (Fin 3)) :
    (Measure.pi (fun _ : Fin 3 => graphPatchMeasure e he heb)).real
      (orderedGraphSupport e he heb p) = Real.pi^3*(1/100:ℝ)^6*e^2 := by
  rw [Measure.real,orderedGraphSupport,Measure.pi_pi]
  simp_rw [total_support_mass]
  rw [← Measure.pi_univ]
  exact ordered_graph_product_mass e he heb p

theorem ordered_graph_supports_disjoint (e : ℝ) (he : 0<e) (heb : e≤1/100) :
    Pairwise (fun p q : Equiv.Perm (Fin 3) => Disjoint
      (orderedGraphSupport e he heb p) (orderedGraphSupport e he heb q)) := by
  intro p q hpq
  obtain ⟨j,hj⟩ : ∃ j, p j≠q j := by
    by_contra h
    apply hpq
    apply Equiv.ext
    intro j
    exact not_not.mp (not_exists.mp h j)
  apply Set.disjoint_left.mpr
  intro x hxp hxq
  exact Set.disjoint_left.mp (graph_supports_disjoint e he heb hj)
    (hxp j (mem_univ j)) (hxq j (mem_univ j))

/-- Exact product area of the six disjoint permutations of actual graphs.
No mass or support premise is supplied by a caller. -/
theorem six_graph_support_mass (e : ℝ) (he : 0<e) (heb : e≤1/100) :
    (Measure.pi (fun _ : Fin 3 => graphPatchMeasure e he heb)).real
      (sixGraphSupport e he heb) = 6*Real.pi^3*(1/100:ℝ)^6*e^2 := by
  rw [sixGraphSupport,measureReal_iUnion_fintype
    (ordered_graph_supports_disjoint e he heb)
    (ordered_graph_support_measurable e he heb)]
  simp_rw [ordered_graph_support_mass]
  norm_num [Fintype.card_perm]
  ring

end ArithCoh.Parshin.IterationSeventeen
