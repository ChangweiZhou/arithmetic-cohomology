import RequestProject.Faltings.Degenerating.Graph.Weights

/-!
# Foster's identity, the cycle rank, and bridges (Faltings 2021, p.77)

* `sum_weight`: **Foster's identity** `Σ_e w_e = rank X` (trace of the
  projection `P_s`, computed in the coordinate basis);
* `finrank_cycles_add_card`: `rank X + |V| = |E| + 1` for a connected graph
  (rank–nullity for `d`, whose image is the sum-zero hyperplane);
* `weight_eq_zero_iff_isBridge`: `w_e = 0` iff `e` is a bridge, i.e. its
  endpoints are disconnected in `Γ ∖ e`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.Graph

open ArithCoh.Faltings ArithCoh.Faltings.Degeneration
open ArithCoh.Parshin ArithCoh.Parshin.Envelope ArithCoh.Parshin.PrymCommonCover

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace GenusGraph

variable (Γ : GenusGraph V E)

/-- **Foster's identity** (Faltings 2021, p.77: "their sum is ≤ r, and
approaches r"; at the graph level it is an equality): `Σ_e w_e = rank X`. -/
theorem sum_weight {s : E → ℝ} (hs : ∀ e, 0 < s e) :
    ∑ e, Γ.weight s e = (Module.finrank ℝ Γ.cycles : ℝ) := by
  have h := (projLin_isProj (Γ := Γ) hs).trace
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ E), Matrix.trace] at h
  rw [← h]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [weight, projLin]

/-- Total mass as a linear functional. -/
def sumLin : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun ρ := ∑ v, ρ v
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

theorem range_divLin : LinearMap.range Γ.divLin = LinearMap.ker (sumLin (V := V)) := by
  ext ρ
  simp only [LinearMap.mem_range, LinearMap.mem_ker, sumLin, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨x, rfl⟩; exact Γ.sum_divergence x
  · intro hρ
    obtain ⟨u, hu⟩ := Γ.exists_poisson (s := fun _ => 1) (fun _ => one_pos) ρ hρ
    exact ⟨current Γ.src Γ.dst (fun _ => 1) u, funext hu⟩

/-- Cycle rank of a connected graph: `rank X + |V| = |E| + 1`. -/
theorem finrank_cycles_add_card [Nonempty V] :
    Module.finrank ℝ Γ.cycles + Fintype.card V = Fintype.card E + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker Γ.divLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (sumLin (V := V))
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  have htop : LinearMap.range (sumLin (V := V)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    obtain ⟨a⟩ := ‹Nonempty V›
    refine ⟨Pi.single a c, ?_⟩
    simp [sumLin]
  rw [htop, finrank_top, Module.finrank_self] at h2
  rw [range_divLin] at h1
  change Module.finrank ℝ (LinearMap.ker Γ.divLin) + Fintype.card V = Fintype.card E + 1
  omega

/-- `e` is a bridge: its endpoints are not connected in `Γ ∖ e`. -/
def IsBridge (e : E) : Prop :=
  ¬ EdgeReachable (fun f : {f : E // f ≠ e} => Γ.src f) (fun f => Γ.dst f)
    (Γ.src e) (Γ.dst e)

theorem divergence_add (F G : E → ℝ) (v : V) :
    divergence Γ.src Γ.dst (F + G) v =
      divergence Γ.src Γ.dst F v + divergence Γ.src Γ.dst G v :=
  congrFun (Γ.divLin.map_add F G) v

/-- A path in `Γ ∖ e` yields a flow avoiding `e` with the endpoint charges. -/
theorem flow_of_reach (e : E) {a b : V}
    (h : EdgeReachable (fun f : {f : E // f ≠ e} => Γ.src f) (fun f => Γ.dst f) a b) :
    ∃ F : E → ℝ, F e = 0 ∧
      ∀ v, divergence Γ.src Γ.dst F v = vertexCharge a v - vertexCharge b v := by
  induction h with
  | refl v => exact ⟨0, rfl, fun x => by simp [divergence]⟩
  | edge f =>
    refine ⟨edgeUnitFlow f.1, by simp [edgeUnitFlow, Ne.symm f.2], fun x => ?_⟩
    exact edgeUnitFlow_divergence Γ.src Γ.dst f.1 x
  | symm _ ih =>
    obtain ⟨F, h0, hF⟩ := ih
    refine ⟨fun x => -1 * F x, by simp [h0], fun x => ?_⟩
    rw [divergence_scalar, hF]; ring
  | trans _ _ ih1 ih2 =>
    obtain ⟨F, h0, hF⟩ := ih1
    obtain ⟨G, g0, hG⟩ := ih2
    refine ⟨F + G, by simp [h0, g0], fun x => ?_⟩
    rw [divergence_add, hF, hG]; ring

theorem isBridge_iff_cycles (e : E) : Γ.IsBridge e ↔ ∀ z ∈ Γ.cycles, z e = 0 := by
  classical
  constructor
  · intro hb z hz
    let R := EdgeReachable (fun f : {f : E // f ≠ e} => Γ.src f) (fun f => Γ.dst f) (Γ.src e)
    let S : Finset V := Finset.univ.filter R
    refine bridge_flow_zero Γ.src Γ.dst z S e ((mem_cycles Γ).mp hz)
      (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact .refl _)
      (by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hb)
      (fun f hf => ?_)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, R]
    have he := EdgeReachable.edge (src := fun f : {f : E // f ≠ e} => Γ.src f)
      (dst := fun f => Γ.dst f) ⟨f, hf⟩
    exact ⟨fun h => h.trans he, fun h => h.trans he.symm⟩
  · intro h hreach
    obtain ⟨F, h0, hF⟩ := Γ.flow_of_reach e hreach
    have hz : (fun a => edgeUnitFlow e a - F a) ∈ Γ.cycles := by
      rw [mem_cycles]; intro v
      rw [divergence_sub, edgeUnitFlow_divergence, hF]; ring
    have := h _ hz
    simp [edgeUnitFlow, h0] at this

/-- `w_e = 0` iff `e` is a bridge. -/
theorem weight_eq_zero_iff_isBridge {s : E → ℝ} (hs : ∀ e, 0 < s e) (e : E) :
    Γ.weight s e = 0 ↔ Γ.IsBridge e := by
  rw [weight_eq_zero_iff_cycles hs, isBridge_iff_cycles]

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
