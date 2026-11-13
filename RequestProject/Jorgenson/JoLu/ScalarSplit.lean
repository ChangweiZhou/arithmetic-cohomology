module

public import RequestProject.Jorgenson.JoLu.ScalarGate

/-!
# C2, step 2: the scalar double difference splits into log det* and log vol

`c = log det*Δ − log vol` (`Lemma62Surface.structureConst`), so the scalar double difference
`scalarDD` of `JoLu/ScalarGate` is

  `scalarDD = scalarLogDetDD − scalarLogVolDD`  (`scalarDD_eq_sub`, by `rfl`-unfolding),

with `scalarLogDetDD` the double difference of `log det*Δ` (the quantity the scalar Krein chain
computes: one zero mode on each of the four connected surfaces, so the `1/λ` poles cancel in Σ±)
and `scalarLogVolDD` the double difference of `log vol`.

**The volume part is elementary** once the areas split additively:

* `FibreVolSplit p`: `vol(flatFibre_{i}) = vol(Xᵢ, Aᵢ) + D n` with the *same* `D n` for both
  members (removed marked disks are matched; the flat neck is identical) and `D n → +∞`
  (the flat neck `{4|τ| ≤ |z| ≤ ¼}` has area `2π log(1/(16|τ|))`);
* `CapVolSplit p Lcap`: `vol(mcapᵢ) = vol(Xᵢ, Aᵢ) + E n`, same `E n`, `E n → +∞` (cap length
  `Lcap n → ∞`).

`scalarLogVolDD_tendsto` proves `scalarLogVolDD → 0` from these two (`log(V₁+D) − log(V₀+D) → 0`
as `D → ∞`, `tendsto_log_add_sub_log_add`), and **`c3_of_logDetDD_volSplit`** /
**`citedJoLuOnPairs_of_residuals`** give C3 / C2 from `scalarLogDetDD → 0` and the two splits.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.JoLu

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2

/-! ### An elementary limit -/

/-- `log(V₁ + D) − log(V₀ + D) → 0` as `D → +∞`. -/
theorem tendsto_log_add_sub_log_add {D : ℕ → ℝ} (hD : Tendsto D atTop atTop) (V₁ V₀ : ℝ) :
    Tendsto (fun n => Real.log (V₁ + D n) - Real.log (V₀ + D n)) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun n => V₀ + D n) atTop atTop := tendsto_atTop_add_const_left _ _ hD
  have hinv : Tendsto (fun n => (V₀ + D n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp h₀
  have hq : Tendsto (fun n => 1 + (V₁ - V₀) * (V₀ + D n)⁻¹) atTop (𝓝 1) := by
    simpa using (hinv.const_mul (V₁ - V₀)).const_add 1
  have hlog : Tendsto (fun n => Real.log (1 + (V₁ - V₀) * (V₀ + D n)⁻¹)) atTop (𝓝 0) := by
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto).comp hq
  refine hlog.congr' ?_
  have hpos₀ := h₀.eventually_gt_atTop 0
  have hpos₁ := (tendsto_atTop_add_const_left _ V₁ hD).eventually_gt_atTop 0
  filter_upwards [hpos₀, hpos₁] with n h0 h1
  rw [← Real.log_div h1.ne' h0.ne']
  congr 1
  field_simp
  ring

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  (p : GeometricOneNodePair X₁ X₀ ι₁ ι₀)

/-! ### log det* and vol of the four surfaces -/

/-- `log det*Δ` of the flat-neck fibre, member 1. -/
def flatLogDet₁ (n : ℕ) : ℝ :=
  Lemma62Surface.logDet (plumbingLineAtlas p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
    (plumbingPartition p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
    ((Gluing.flatNeckWeightScalar p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁).conformalArea
      (plumbingArea p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁) 1)
    (plumbingUnitMetric p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)

/-- `vol` of the flat-neck fibre, member 1. -/
def flatVol₁ (n : ℕ) : ℝ :=
  Lemma62Surface.vol (plumbingLineAtlas p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
    (plumbingPartition p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁)
    ((Gluing.flatNeckWeightScalar p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁).conformalArea
      (plumbingArea p.B₁ (p.τ n) p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁) 1)

/-- `log det*Δ` of the flat-neck fibre, member 0. -/
def flatLogDet₀ (n : ℕ) : ℝ :=
  Lemma62Surface.logDet (plumbingLineAtlas p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
    (plumbingPartition p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
    ((Gluing.flatNeckWeightScalar p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀).conformalArea
      (plumbingArea p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀) 1)
    (plumbingUnitMetric p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)

/-- `vol` of the flat-neck fibre, member 0. -/
def flatVol₀ (n : ℕ) : ℝ :=
  Lemma62Surface.vol (plumbingLineAtlas p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
    (plumbingPartition p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀)
    ((Gluing.flatNeckWeightScalar p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀).conformalArea
      (plumbingArea p.B₀ (p.τ n) p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀) 1)

/-- `log det*Δ` of the matched capped base, member 1, cap length `L`. -/
def mcapLogDet₁ (L : ℝ) : ℝ :=
  Lemma62Surface.logDet (CitedInputs.baseLineAtlas p.S₁ p.hcharts₁ p.A₁)
    (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁)
    ((Gluing.matchedCappedBaseWeightScalar p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
      L).conformalArea (CitedInputs.baseArea p.S₁ p.hcharts₁ p.A₁) 1)
    (CitedInputs.baseUnitMetric p.S₁ p.hcharts₁ p.A₁)

/-- `vol` of the matched capped base, member 1, cap length `L`. -/
def mcapVol₁ (L : ℝ) : ℝ :=
  Lemma62Surface.vol (CitedInputs.baseLineAtlas p.S₁ p.hcharts₁ p.A₁)
    (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁)
    ((Gluing.matchedCappedBaseWeightScalar p.B₁ p.S₁ p.hcharts₁ p.A₁ p.e₁₁ p.e₂₁ p.he₁₁ p.he₂₁
      L).conformalArea (CitedInputs.baseArea p.S₁ p.hcharts₁ p.A₁) 1)

/-- `log det*Δ` of the matched capped base, member 0, cap length `L`. -/
def mcapLogDet₀ (L : ℝ) : ℝ :=
  Lemma62Surface.logDet (CitedInputs.baseLineAtlas p.S₀ p.hcharts₀ p.A₀)
    (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀)
    ((Gluing.matchedCappedBaseWeightScalar p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
      L).conformalArea (CitedInputs.baseArea p.S₀ p.hcharts₀ p.A₀) 1)
    (CitedInputs.baseUnitMetric p.S₀ p.hcharts₀ p.A₀)

/-- `vol` of the matched capped base, member 0, cap length `L`. -/
def mcapVol₀ (L : ℝ) : ℝ :=
  Lemma62Surface.vol (CitedInputs.baseLineAtlas p.S₀ p.hcharts₀ p.A₀)
    (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀)
    ((Gluing.matchedCappedBaseWeightScalar p.B₀ p.S₀ p.hcharts₀ p.A₀ p.e₁₀ p.e₂₀ p.he₁₀ p.he₂₀
      L).conformalArea (CitedInputs.baseArea p.S₀ p.hcharts₀ p.A₀) 1)

/-- `vol(X₁, A₁)`. -/
def baseVol₁ : ℝ :=
  Lemma62Surface.vol (CitedInputs.baseLineAtlas p.S₁ p.hcharts₁ p.A₁)
    (CitedInputs.basePartition p.S₁ p.hcharts₁ p.A₁) (CitedInputs.baseArea p.S₁ p.hcharts₁ p.A₁)

/-- `vol(X₀, A₀)`. -/
def baseVol₀ : ℝ :=
  Lemma62Surface.vol (CitedInputs.baseLineAtlas p.S₀ p.hcharts₀ p.A₀)
    (CitedInputs.basePartition p.S₀ p.hcharts₀ p.A₀) (CitedInputs.baseArea p.S₀ p.hcharts₀ p.A₀)

theorem flat₁_eq (n : ℕ) : flat₁ p n = flatLogDet₁ p n - Real.log (flatVol₁ p n) := rfl
theorem flat₀_eq (n : ℕ) : flat₀ p n = flatLogDet₀ p n - Real.log (flatVol₀ p n) := rfl
theorem mcap₁_eq (L : ℝ) : mcap₁ p L = mcapLogDet₁ p L - Real.log (mcapVol₁ p L) := rfl
theorem mcap₀_eq (L : ℝ) : mcap₀ p L = mcapLogDet₀ p L - Real.log (mcapVol₀ p L) := rfl

/-! ### The split -/

/-- **Double difference of `log det*Δ`** (flat-neck fibres minus matched capped bases). -/
def scalarLogDetDD (Lcap : ℕ → ℝ) (n : ℕ) : ℝ :=
  flatLogDet₁ p n - flatLogDet₀ p n - (mcapLogDet₁ p (Lcap n) - mcapLogDet₀ p (Lcap n))

/-- **Double difference of `log vol`**. -/
def scalarLogVolDD (Lcap : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (flatVol₁ p n) - Real.log (flatVol₀ p n) -
    (Real.log (mcapVol₁ p (Lcap n)) - Real.log (mcapVol₀ p (Lcap n)))

theorem scalarDD_eq_sub (Lcap : ℕ → ℝ) (n : ℕ) :
    scalarDD p Lcap n = scalarLogDetDD p Lcap n - scalarLogVolDD p Lcap n := by
  unfold scalarDD scalarLogDetDD scalarLogVolDD
  rw [flat₁_eq, flat₀_eq, mcap₁_eq, mcap₀_eq]
  ring

/-- **Residual (volume, fibres).** The flat-neck fibre areas are the base areas plus a common
`D n` (matched disks, identical flat neck), and `D n → +∞`. -/
def FibreVolSplit : Prop :=
  ∃ D : ℕ → ℝ, Tendsto D atTop atTop ∧
    ∀ n, flatVol₁ p n = baseVol₁ p + D n ∧ flatVol₀ p n = baseVol₀ p + D n

/-- **Residual (volume, caps).** The matched capped base areas are the base areas plus a
common `E n` (matched disks, identical cap), and `E n → +∞` (cap lengths `→ ∞`). -/
def CapVolSplit (Lcap : ℕ → ℝ) : Prop :=
  ∃ E : ℕ → ℝ, Tendsto E atTop atTop ∧
    ∀ n, mcapVol₁ p (Lcap n) = baseVol₁ p + E n ∧ mcapVol₀ p (Lcap n) = baseVol₀ p + E n

/-- **The `log vol` double difference tends to 0** under the two volume splits. -/
theorem scalarLogVolDD_tendsto (Lcap : ℕ → ℝ) (hF : FibreVolSplit p) (hC : CapVolSplit p Lcap) :
    Tendsto (scalarLogVolDD p Lcap) atTop (𝓝 0) := by
  obtain ⟨D, hD, hDs⟩ := hF
  obtain ⟨E, hE, hEs⟩ := hC
  have h := (tendsto_log_add_sub_log_add hD (baseVol₁ p) (baseVol₀ p)).sub
    (tendsto_log_add_sub_log_add hE (baseVol₁ p) (baseVol₀ p))
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  unfold scalarLogVolDD
  rw [(hDs n).1, (hDs n).2, (hEs n).1, (hEs n).2]

/-- **C3 of a pair from the log-det residual and the two volume splits.** -/
theorem c3_of_logDetDD_volSplit [ConnectedSpace X₁] [ConnectedSpace X₀] (Lcap : ℕ → ℝ)
    (hdet : Tendsto (scalarLogDetDD p Lcap) atTop (𝓝 0)) (hF : FibreVolSplit p)
    (hC : CapVolSplit p Lcap) : p.C3 := by
  refine c3_of_scalarDD p Lcap ?_
  have h := hdet.sub (scalarLogVolDD_tendsto p Lcap hF hC)
  rw [sub_zero] at h
  exact h.congr fun n => (scalarDD_eq_sub p Lcap n).symm

end Pair

/-! ### On a supply -/

/-- **The C2 residuals on a supply**: cap lengths, the `log det*` double-difference limit, and
the two volume splits, for every supplied pair. -/
structure ScalarGateResiduals (S : SupplyOfPairs) where
  Lcap : ℕ → ℕ → ℝ
  hdet : ∀ n, Tendsto (scalarLogDetDD (S.geom n).pair (Lcap n)) atTop (𝓝 0)
  hF : ∀ n, FibreVolSplit (S.geom n).pair
  hC : ∀ n, CapVolSplit (S.geom n).pair (Lcap n)

/-- The scalar gate from the residuals. -/
def ScalarGateResiduals.toGate {S : SupplyOfPairs} (R : ScalarGateResiduals S) :
    GluingGateScalarMatched S where
  Lcap := R.Lcap
  hdd n := by
    have h := (R.hdet n).sub (scalarLogVolDD_tendsto (S.geom n).pair (R.Lcap n) (R.hF n) (R.hC n))
    rw [sub_zero] at h
    exact h.congr fun m => (scalarDD_eq_sub (S.geom n).pair (R.Lcap n) m).symm

/-- **C2 from the residuals.** -/
def citedJoLuOnPairs_of_residuals (S : SupplyOfPairs) (R : ScalarGateResiduals S) :
    CitedJoLuOnPairs S :=
  citedJoLuOnPairs_of_scalarGate S R.toGate

end ArithCoh.Jorgenson.JoLu
