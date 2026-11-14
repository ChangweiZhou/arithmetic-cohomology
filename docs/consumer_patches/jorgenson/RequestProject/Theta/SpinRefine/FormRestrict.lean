module

public import RequestProject.Theta.SpinRefine.RestrictH0
public import RequestProject.Theta.Surface.PartitionIndependence

/-!
# Holomorphic forms, chains and the area pairing on a disc refinement

For a disc refinement `R` of `S` (same coordinates, smaller chart domains):

* `restrictCocycle_canonical`: the canonical cocycle restricts to the canonical cocycle of
  `R.atlas`; hence `formsEquiv : holForms S ≃ₗ[ℂ] holForms R.atlas` (restriction, an isomorphism
  by `RestrictH0`), with `formsEquiv_apply`: `(formsEquiv f)_a = f_{parent a}` on the disc;
* `liftLoop`: a closed chain of `R.atlas` is a closed chain of `S` (same curves, parent charts),
  with the same periods (`chainIntegral_liftLoop`);
* `pushPartition`: a chart partition of `R.atlas` summed over the fibres of `parent` is a chart
  partition of `S`, and `formInner_pushPartition`: the area pairings agree.
-/

@[expose] public noncomputable section

open Set Metric Topology MeasureTheory
open scoped ComplexConjugate
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing

namespace ArithCoh.Theta.SpinRefine.DiscRefinement

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M} (R : DiscRefinement S)

attribute [local instance] FiniteHolAtlas.fintype

theorem lineCocycle_ext {T : FiniteHolAtlas M} {c d : LineCocycle T} (h : c.coeff = d.coeff) :
    c = d := by
  cases c; cases d; cases h; rfl

theorem restrictCocycle_canonical :
    R.restrictCocycle (canonicalCocycle S) = canonicalCocycle R.atlas := by
  classical
  refine lineCocycle_ext (funext fun a => funext fun b => funext fun z => ?_)
  by_cases hz : z ∈ (transition R.chart a b).source
  · rw [R.restrictCocycle_coeff_of_mem _ hz, canonicalCocycle_coeff_of_mem S
      (R.transition_source_subset a b hz), canonicalCocycle_coeff_of_mem R.atlas hz]
    rfl
  · rw [(R.restrictCocycle _).coeff_zero a b z hz, (canonicalCocycle R.atlas).coeff_zero a b z hz]

/-- Restriction of holomorphic forms to the refinement. -/
def formsEquiv : holForms S ≃ₗ[ℂ] holForms R.atlas :=
  (R.restrictSectionsEquiv (canonicalCocycle S)).trans
    (LinearEquiv.ofEq _ _ (congrArg LineCocycle.sections R.restrictCocycle_canonical))

theorem formsEquiv_apply (f : holForms S) {a : R.ι} {z : ℂ} (hz : z ∈ (R.atlas.chart a).target) :
    (R.formsEquiv f).1 a z = f.1 (R.parent a) z := by
  classical
  exact if_pos hz

/-! ### Chains -/

/-- A chain of `R.atlas`, read in the parent charts of `S`. -/
def liftChain {n : ℕ} (C : ChartChain R.atlas n) : ChartChain S n where
  index k := R.parent (C.index k)
  curve := C.curve
  smooth := C.smooth
  mem k _ ht := R.chart_target_subset _ (C.mem k ht)
  join k := C.join k

/-- A closed chain of `R.atlas`, read in `S`. -/
def liftLoop (γ : ChartLoop R.atlas) : ChartLoop S := ⟨γ.len, R.liftChain γ.chain, γ.closed⟩

theorem chartChainIntegral_liftChain {n : ℕ} (C : ChartChain R.atlas n) (f : holForms S) :
    chartChainIntegral S (R.liftChain C) f = chartChainIntegral R.atlas C (R.formsEquiv f) := by
  change ∑ k : Fin (n + 1), period _ _ _ = ∑ k : Fin (n + 1), period _ _ _
  refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_congr fun t ht => ?_
  change deriv (C.curve k) t • f.1 (R.parent (C.index k)) (C.curve k t) =
    deriv (C.curve k) t • (R.formsEquiv f).1 (C.index k) (C.curve k t)
  rw [R.formsEquiv_apply f (C.mem k ht)]

theorem chainIntegral_liftLoop (γ : ChartLoop R.atlas) (f : holForms S) :
    chainIntegral S (R.liftLoop γ) f = chainIntegral R.atlas γ (R.formsEquiv f) :=
  R.chartChainIntegral_liftChain γ.chain f

/-! ### Chart partitions and the area pairing -/

theorem chart_source_subset (a : R.ι) :
    (R.atlas.chart a).source ⊆ (S.chart (R.parent a)).source := fun _ h => h.1

open scoped Classical in
/-- The weight of the pushed partition at the chart `i`: the sum over the discs with parent `i`. -/
def pushFun (P : ChartPartition R.atlas) (i : S.ι) : C(M, ℝ) :=
  ∑ a ∈ Finset.univ.filter (fun a : R.atlas.ι => R.parent a = i), P.toPartitionOfUnity a

open scoped Classical in
theorem pushFun_apply (P : ChartPartition R.atlas) (i : S.ι) (p : M) :
      R.pushFun P i p = ∑ a ∈ Finset.univ.filter (fun a : R.atlas.ι => R.parent a = i), P.toPartitionOfUnity a p := by
  simp [pushFun]

open scoped Classical in
theorem sum_pushFun (P : ChartPartition R.atlas) (p : M) :
      ∑ i, R.pushFun P i p = ∑ a, P.toPartitionOfUnity a p := by
  simp only [pushFun_apply]
  exact Finset.sum_fiberwise _ _ _

theorem sum_partition (P : ChartPartition R.atlas) (p : M) :
      ∑ a, P.toPartitionOfUnity a p = 1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact P.toPartitionOfUnity.sum_eq_one (mem_univ p)

open scoped Classical in
theorem pushFun_subordinate (P : ChartPartition R.atlas) (i : S.ι) :
    tsupport (R.pushFun P i) ⊆ (S.chart i).source := by
  refine (closure_minimal ?_ (isClosed_biUnion_finset
    (s := Finset.univ.filter (fun a : R.atlas.ι => R.parent a = i)) fun a _ =>
    isClosed_tsupport (P.toPartitionOfUnity a))).trans (iUnion₂_subset fun a ha => ?_)
  · change Function.support (fun p => R.pushFun P i p) ⊆ _
    simp only [R.pushFun_apply]
    exact (Finset.support_sum _ _).trans (iUnion₂_mono fun a _ => subset_tsupport _)
  · rw [← (Finset.mem_filter.mp ha).2]
    exact (P.subordinate a).trans (R.chart_source_subset a)

open scoped Classical in
/-- **The pushed chart partition** of `S`. -/
def pushPartition (P : ChartPartition R.atlas) : ChartPartition S :=
  { toPartitionOfUnity :=
      { toFun := R.pushFun P
        locallyFinite' := locallyFinite_of_finite _
        nonneg' := fun i p => by
          show (0 : ℝ) ≤ R.pushFun P i p
          rw [R.pushFun_apply]
          exact Finset.sum_nonneg fun a _ => P.toPartitionOfUnity.nonneg a p
        sum_eq_one' := fun p _ => by
          rw [finsum_eq_sum_of_fintype, R.sum_pushFun, R.sum_partition]
        sum_le_one' := fun p => by
          rw [finsum_eq_sum_of_fintype, R.sum_pushFun, R.sum_partition] }
    subordinate := R.pushFun_subordinate P }

theorem pushPartition_apply (P : ChartPartition R.atlas) (i : S.ι) :
    ⇑((R.pushPartition P).toPartitionOfUnity i) = R.pushFun P i := rfl

theorem chartIntegral_parent (P : ChartPartition R.atlas) (f g : holForms S) (a : R.ι) :
    chartIntegral S f g (R.parent a) (P.toPartitionOfUnity a) =
      chartIntegral R.atlas (R.formsEquiv f) (R.formsEquiv g) a (P.toPartitionOfUnity a) := by
  unfold chartIntegral
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (S.chart (R.parent a)).open_target.measurableSet
    (R.chart_target_subset a) fun z hz => ?_]
  · refine setIntegral_congr_fun (R.atlas.chart a).open_target.measurableSet fun z hz => ?_
    simp only [R.formsEquiv_apply f hz, R.formsEquiv_apply g hz]
    rfl
  · have hnot : (S.chart (R.parent a)).symm z ∉ tsupport (P.toPartitionOfUnity a) := fun h => by
      have hs := P.subordinate a h
      refine hz.2 ⟨?_, hz.1⟩
      have h2 : (S.chart (R.parent a)) ((S.chart (R.parent a)).symm z) ∈
          ball (R.center a) (R.radius a) := hs.2
      rwa [(S.chart (R.parent a)).right_inv hz.1] at h2
    simp [image_eq_zero_of_notMem_tsupport hnot]

variable [CompactSpace M] [T2Space M]

open scoped Classical in
/-- **The area pairing is unchanged** under restriction to the refinement. -/
theorem formInner_pushPartition (P : ChartPartition R.atlas) (f g : holForms S) :
    formInner S (R.pushPartition P) f g = formInner R.atlas P (R.formsEquiv f) (R.formsEquiv g) := by
  rw [formInner_eq_sum_chartIntegral, formInner_eq_sum_chartIntegral]
  have hsplit : ∀ i, chartIntegral S f g i ((R.pushPartition P).toPartitionOfUnity i) =
      ∑ a ∈ Finset.univ.filter (fun a : R.atlas.ι => R.parent a = i),
        chartIntegral S f g i (P.toPartitionOfUnity a) := by
    intro i
    unfold chartIntegral
    have hint : ∀ a ∈ Finset.univ.filter (fun a : R.atlas.ι => R.parent a = i),
        Integrable (fun z => (((P.toPartitionOfUnity a) ((S.chart i).symm z) : ℝ) : ℂ) *
          f.1 i z * conj (g.1 i z)) (volume.restrict (S.chart i).target) := fun a ha =>
      integrableOn_chartIntegrand S f g i (P.toPartitionOfUnity a).continuous
        (by rw [← (Finset.mem_filter.mp ha).2]; exact (P.subordinate a).trans (R.chart_source_subset a))
    rw [← integral_finset_sum _ hint]
    refine setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z _ => ?_
    simp only [pushPartition_apply, R.pushFun_apply]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
  simp only [hsplit]
  calc _ = ∑ i, ∑ a ∈ Finset.univ.filter (fun a : R.atlas.ι => R.parent a = i),
        chartIntegral R.atlas (R.formsEquiv f) (R.formsEquiv g) a (P.toPartitionOfUnity a) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a ha => by
          rw [← (Finset.mem_filter.mp ha).2]; exact R.chartIntegral_parent P f g a
    _ = _ := Finset.sum_fiberwise _ _ _

end ArithCoh.Theta.SpinRefine.DiscRefinement
