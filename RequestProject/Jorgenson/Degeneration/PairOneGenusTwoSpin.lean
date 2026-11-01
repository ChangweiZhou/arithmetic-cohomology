module

public import RequestProject.Jorgenson.Degeneration.PairOneGenusTwoAtlas

/-!
# The spin characteristic of the genus-2 base of the (3,2) pair

* `sub_spinQuadratic` (generic): if two spin atlases on `U ⊇ S` have the same transition
  functions on the charts of `S`, the spin quadratic forms agree on loops of `S` read in `U`;
* `p1_spin_change`: on the charts of `pz1Fib m`, Codex's plumbed spin structure `p1Q₁` of
  `torusSpin4 1 true true` has the same transition functions as pair 0's `pz1Spin m` (plumbed
  `torusMarkedSpin 1 true true`);
* **`p1MarkingOf_spin`**: the spin characteristic of `p1Q₁` with respect to the marking
  `p1MarkingOf m hb hβ hγ` is `0` (`IsSpinCharacteristic … 0`), from pair 0's computation of the
  fibre characteristic (`fibreChar₁_iff`, `pz1BNew_spinQuadratic`).
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairOne

open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Degeneration.FayBaseTate ArithCoh.Jorgenson.Degeneration.Fay
open ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.Degeneration.PairZero
open ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Theta

/-! ### Generic: spin values along a sub-atlas -/

section Generic

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
variable {U S : FiniteHolAtlas M} {e : S.ι → U.ι} (he : ∀ i, S.chart i = U.chart (e i))

include he

theorem sub_spinLiftPeriodic_iff {cU : LineCocycle U} {cS : LineCocycle S}
    (hc : ∀ i j z, cU.coeff (e i) (e j) z = cS.coeff i j z) (γ : ImmersedLoop S) :
    SpinLiftPeriodic U cU (fun _ _ => 1) (subPushImmersed he γ) ↔
      SpinLiftPeriodic S cS (fun _ _ => 1) γ := by
  unfold SpinLiftPeriodic
  refine exists_congr fun u => and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · refine forall_congr' fun k => ?_
    change u _ 1 = cU.coeff (e _) (e _) _ * _ ↔ _
    rw [hc]; exact Iff.rfl
  · change u _ 1 = cU.coeff (e _) (e _) _ * _ ↔ _
    rw [hc]; exact Iff.rfl

theorem sub_spinCoeff (QU : SpinAtlas U) (QS : SpinAtlas S)
    (hQ : ∀ i j p, p ∈ (S.chart i).source ∩ (S.chart j).source →
      QU.change (e i) (e j) p = QS.change i j p) (i j : S.ι) (z : ℂ) :
    (spinCocycle QU).coeff (e i) (e j) z = (spinCocycle QS).coeff i j z := by
  classical
  change spinLineCoeff QU (e i) (e j) z = spinLineCoeff QS i j z
  unfold spinLineCoeff
  rw [← sub_transition he]
  by_cases hz : z ∈ (transition S.chart i j).source
  · rw [if_pos hz, if_pos hz, ← he]
    exact hQ j i _ ⟨hz.2, (S.chart i).map_target hz.1⟩
  · rw [if_neg hz, if_neg hz]

theorem sub_spinQuadratic [PreconnectedSpace M] (QU : SpinAtlas U) (QS : SpinAtlas S)
    (hQ : ∀ i j p, p ∈ (S.chart i).source ∩ (S.chart j).source →
      QU.change (e i) (e j) p = QS.change i j p) (γ : ImmersedLoop S) :
    spinQuadratic U (spinCocycle QU) (spinData_spinCocycle QU) (subPushImmersed he γ) =
      spinQuadratic S (spinCocycle QS) (spinData_spinCocycle QS) γ := by
  classical
  rw [spinQuadratic_spinCocycle_eq_one, spinQuadratic_spinCocycle_eq_one]
  unfold spinQuadraticOf
  simp only [sub_spinLiftPeriodic_iff he (sub_spinCoeff he QU QS hQ) γ]

end Generic

/-! ### The (3,2) pair -/

attribute [local instance] pzCS pzMan

theorem p1_spin_change (m : ℕ) (i j : (pz1Fib m).ι) (p : P1Base (p1τ m))
    (hp : p ∈ ((pz1Fib m).chart i).source ∩ ((pz1Fib m).chart j).source) :
    (p1Q₁ (p1τ m)).change (p1Emb m i) (p1Emb m j) p = (pz1Spin m).change i j p := by
  -- the body–neck transition
  have hbn : ∀ (a : Idx) (p : P1Base (p1τ m)),
      p ∈ ((pz1Fib m).chart (.inl a)).source ∩ ((pz1Fib m).chart (.inr ())).source →
      (p1Q₁ (p1τ m)).change (.inl (.inl a)) (.inr ()) p = (pz1Spin m).change (.inl a) (.inr ()) p := by
    intro a p hp
    have h1 : p ∈ (differentialChart (torusBase 1 one_pos) (p1τ m) (torusBaseAtlas 1 one_pos)
        (.inl a)).source := hp.1
    rw [IteratedPlumbing.differentialChart_inl_source] at h1
    obtain ⟨x, -, rfl⟩ := h1
    have hn : x ∈ (overlap (torusBase 1 one_pos) (p1τ m)).source :=
      (exteriorInclusion_mem_neck_range _ _ x).mp (by
        have := hp.2
        change exteriorInclusion _ _ x ∈ (neckInclusion _ _) '' _ at this
        obtain ⟨z, -, hz⟩ := this
        exact ⟨z, hz⟩)
    exact (plumbingSpinChange_neck (torusBase 1 one_pos) (p1τ m) (torusAtlas4 1 one_pos)
      (torusSpin4 1 one_pos true true) (.inl markedFirst) (.inl markedSecond) rfl rfl
      (.inl a) x hn).trans
      (plumbingSpinChange_neck (torusBase 1 one_pos) (p1τ m) (torusBaseAtlas 1 one_pos)
      (torusMarkedSpin 1 one_pos true true) markedFirst markedSecond rfl rfl a x hn).symm
  rcases i with a | u <;> rcases j with b | v <;> (try cases u) <;> (try cases v) <;>
    simp only [p1Emb, Sum.map_inl, Sum.map_inr, id_eq]
  · have h1 : p ∈ (differentialChart (torusBase 1 one_pos) (p1τ m) (torusBaseAtlas 1 one_pos)
        (.inl a)).source := hp.1
    have h2 : p ∈ (differentialChart (torusBase 1 one_pos) (p1τ m) (torusBaseAtlas 1 one_pos)
        (.inl b)).source := hp.2
    rw [IteratedPlumbing.differentialChart_inl_source] at h1 h2
    obtain ⟨x, hx, rfl⟩ := h1
    obtain ⟨y, hy, hxy⟩ := h2
    obtain rfl := (exterior_openEmbedding (torusBase 1 one_pos) (p1τ m)).injective hxy
    exact (plumbingSpinChange_exterior (torusBase 1 one_pos) (p1τ m) (torusAtlas4 1 one_pos)
      (torusSpin4 1 one_pos true true) (.inl markedFirst) (.inl markedSecond) rfl rfl
      (.inl a) (.inl b) y ⟨hx, hy⟩).trans
      (plumbingSpinChange_exterior (torusBase 1 one_pos) (p1τ m) (torusBaseAtlas 1 one_pos)
      (torusMarkedSpin 1 one_pos true true) markedFirst markedSecond rfl rfl a b y ⟨hx, hy⟩).symm
  · exact hbn a p hp
  · -- neck–body: inverse of body–neck
    have hc1 := plumbingSpinChange_comp (torusBase 1 one_pos) (p1τ m) (torusAtlas4 1 one_pos)
      (torusSpin4 1 one_pos true true) (.inl markedFirst) (.inl markedSecond) rfl rfl
      (.inl (.inl b)) (.inr ()) (.inl (.inl b)) p ⟨⟨hp.2, hp.1⟩, hp.2⟩
    have hc2 := plumbingSpinChange_comp (torusBase 1 one_pos) (p1τ m) (torusBaseAtlas 1 one_pos)
      (torusMarkedSpin 1 one_pos true true) markedFirst markedSecond rfl rfl
      (.inl b) (.inr ()) (.inl b) p ⟨⟨hp.2, hp.1⟩, hp.2⟩
    rw [plumbingSpinChange_self (torusBase 1 one_pos) (p1τ m) (torusAtlas4 1 one_pos)
      (torusSpin4 1 one_pos true true) (.inl markedFirst) (.inl markedSecond) rfl rfl
      (.inl (.inl b)) p hp.2] at hc1
    rw [plumbingSpinChange_self (torusBase 1 one_pos) (p1τ m) (torusBaseAtlas 1 one_pos)
      (torusMarkedSpin 1 one_pos true true) markedFirst markedSecond rfl rfl
      (.inl b) p hp.2] at hc2
    have hb := hbn b p ⟨hp.2, hp.1⟩
    change plumbingSpinChange _ _ _ _ _ _ _ _ _ _ p = plumbingSpinChange _ _ _ _ _ _ _ _ _ _ p
    change _ * (p1Q₁ (p1τ m)).change _ _ p = 1 at hc1
    change _ * (pz1Spin m).change _ _ p = 1 at hc2
    rw [hb] at hc1
    have hne : (pz1Spin m).change (.inl b) (.inr ()) p ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hc2; exact zero_ne_one hc2
    exact mul_right_cancel₀ hne (hc1.trans hc2.symm)
  · change plumbingSpinChange _ _ _ _ _ _ _ _ _ _ p = plumbingSpinChange _ _ _ _ _ _ _ _ _ _ p
    rw [plumbingSpinChange_self (torusBase 1 one_pos) (p1τ m) (torusAtlas4 1 one_pos)
      (torusSpin4 1 one_pos true true) (.inl markedFirst) (.inl markedSecond) rfl rfl
      (.inr ()) p hp.1, plumbingSpinChange_self (torusBase 1 one_pos) (p1τ m) (torusBaseAtlas 1 one_pos)
      (torusMarkedSpin 1 one_pos true true) markedFirst markedSecond rfl rfl
      (.inr ()) p hp.1]

/-- **The spin values of `p1Q₁` on loops of `pz1Fib m` are those of pair 0's `pz1Spin m`.** -/
theorem p1_spinQuadratic (m : ℕ) (γ : ImmersedLoop (pz1Fib m)) :
    spinQuadratic _ (spinCocycle (p1Q₁ (p1τ m))) (spinData_spinCocycle (p1Q₁ (p1τ m)))
        (subPushImmersed (p1_chart m) γ) = pz1Q m γ :=
  sub_spinQuadratic (p1_chart m) (p1Q₁ (p1τ m)) (pz1Spin m) (p1_spin_change m) γ

/-- The spin characteristic of pair 0's fibre-marking input vanishes. -/
theorem p1PZInput_char (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3) (hβ : PZ1AreaBasis m)
    (hγ : PZ1LatticePeriods m) :
    (p1PZInput m hb hβ hγ).char (torusMarkedSpin 1 one_pos true true) = 0 := by
  have h := (fibreChar₁_iff (p1PZInput m hb hβ hγ)).mpr (pz1BNew_spinQuadratic m hb)
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · have := congrFun h1 j
    exact (zmod2_val_half_eq_zero_iff _).mp
      (this.symm.trans (by rcases j with ⟨⟩ | ⟨⟩ <;> rfl))
  · have := congrFun h2 j
    exact (zmod2_val_half_eq_zero_iff _).mp
      (this.symm.trans (by rcases j with ⟨⟩ | ⟨⟩ <;> rfl))

/-- **The spin characteristic of the genus-2 base is `0`** for the marking `p1MarkingOf`. -/
theorem p1MarkingOf_spin (m : ℕ) (hb : bet (pz1S m) + bet (pz1S m) ≤ 3) (hβ : PZ1AreaBasis m)
    (hγ : PZ1LatticePeriods m) :
    IsSpinCharacteristic (p1S₁ (p1τ m)) (p1MarkingOf m hb hβ hγ) (spinCocycle (p1Q₁ (p1τ m)))
      (spinData_spinCocycle (p1Q₁ (p1τ m))) 0 := by
  rw [← p1PZInput_char m hb hβ hγ]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · exact (p1_spinQuadratic m _).symm
  · exact (p1_spinQuadratic m _).symm

end ArithCoh.Jorgenson.Degeneration.PairOne
