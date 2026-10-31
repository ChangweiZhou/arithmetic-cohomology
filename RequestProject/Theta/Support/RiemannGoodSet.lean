module

public import RequestProject.Theta.Surface.FaltingsThetaVanishing
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Riemann's theorem, layer R1 (continued): the parameter set `U = {e : θ(AJ(·) − e) ≢ 0}`

Plan steps R1.10–R1.12 (`docs/Jorgenson/RIEMANN_THEOREM_PLAN.md`). The proof of `AJ(D_e) = e − κ`
shows that `e ↦ AJ(D_e) − [e]` is locally constant on `U`, so `U` must be connected; Jacobi
inversion needs `U` dense. Both come from one-variable facts about `θ` on complex lines.

* `analyticOnNhd_riemannTheta_line`: `t ↦ θ(z + t v)` is entire;
* `countable_riemannTheta_line_zeros`: its zero set is countable when it is not `≡ 0`;
* **`dense_riemannTheta_ne_zero`**: `θ` vanishes on no open set;
* **`isPreconnected_riemannTheta_ne_zero`**: `{θ ≠ 0}` is connected (join along complex lines,
  avoiding countably many points: `Set.Countable.isPathConnected_compl_of_one_lt_rank`);
* `NondegChainMarking.goodSet m p₀ = {e | ∃ p, AJ(p) − [e] ∉ Θ}`, with
  **`isOpen_goodSet`**, **`dense_goodSet`**, **`isPreconnected_goodSet`**;
* scope flag: **`not_riemannClassical_of_genus_eq_zero`** (`RiemannClassical` is false in genus 0,
  since `θ ≡ 1` there: `riemannTheta_ne_zero_of_isEmpty`).
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter
open scoped Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

section Lines

variable {κ : Type w} [Fintype κ] {Ω : Matrix κ κ ℂ}

theorem analyticOnNhd_riemannTheta_line (hΩ : (Ω.map Complex.im).PosDef) (z v : κ → ℂ) :
    AnalyticOnNhd ℂ (fun t : ℂ => riemannTheta Ω (z + t • v)) univ := fun t _ =>
  (riemannTheta_differentiable_line hΩ z v).analyticAt t

/-- **The zeros of `θ` on a complex line are countable** unless `θ ≡ 0` on the line. -/
theorem countable_riemannTheta_line_zeros (hΩ : (Ω.map Complex.im).PosDef) {z : κ → ℂ}
    (v : κ → ℂ) (hz : riemannTheta Ω z ≠ 0) :
    {t : ℂ | riemannTheta Ω (z + t • v) = 0}.Countable := by
  set f := fun t : ℂ => riemannTheta Ω (z + t • v)
  rcases (analyticOnNhd_riemannTheta_line hΩ z v).eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ with h0 | h0
  · exact absurd (by simpa [f] using h0 (mem_univ (0 : ℂ))) hz
  · refine (HereditarilyLindelofSpace.isLindelof _).countable ?_
    rw [discreteTopology_subtype_iff]
    intro t _
    have := (mem_codiscreteWithin.1 h0) t (mem_univ t)
    rw [disjoint_principal_right] at this
    rw [inf_principal_eq_bot]
    refine mem_of_superset this fun s hs => ?_
    simp only [mem_compl_iff, mem_diff, mem_univ, true_and, mem_setOf_eq, not_not] at hs ⊢
    exact hs

/-- **`θ` vanishes on no non-empty open set.** -/
theorem dense_riemannTheta_ne_zero (hΩ : (Ω.map Complex.im).PosDef) :
    Dense {z : κ → ℂ | riemannTheta Ω z ≠ 0} := by
  refine dense_iff_inter_open.2 fun W hW ⟨z₀, hz₀⟩ => ?_
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hW0 : ∀ z ∈ W, riemannTheta Ω z = 0 := fun z hz => by
    by_contra h
    exact (hne ▸ (⟨hz, h⟩ : z ∈ W ∩ _) : z ∈ (∅ : Set (κ → ℂ)))
  obtain ⟨z₁, hz₁⟩ := riemannTheta_ne_zero_somewhere hΩ
  set v := z₁ - z₀
  have hev : (fun t : ℂ => riemannTheta Ω (z₀ + t • v)) =ᶠ[𝓝 0] 0 := by
    have hc : Continuous fun t : ℂ => z₀ + t • v := continuous_const.add (continuous_id.smul
      continuous_const)
    have : ∀ᶠ t in 𝓝 (0 : ℂ), z₀ + t • v ∈ W :=
      hc.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact hW0 _ ht
  have := (analyticOnNhd_riemannTheta_line hΩ z₀ v).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ 0) hev (mem_univ 1)
  apply hz₁
  simpa [v] using this

/-- **`{θ ≠ 0}` is connected.** -/
theorem isPreconnected_riemannTheta_ne_zero (hΩ : (Ω.map Complex.im).PosDef) :
    IsPreconnected {z : κ → ℂ | riemannTheta Ω z ≠ 0} := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  set f : ℂ → κ → ℂ := fun t => x + t • (y - x)
  set Z := {t : ℂ | riemannTheta Ω (x + t • (y - x)) = 0}
  have hZ : Z.Countable := countable_riemannTheta_line_zeros hΩ (y - x) hx
  have hpc : IsPathConnected Zᶜ :=
    hZ.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  refine ⟨f '' Zᶜ, ?_, ⟨0, ?_, by simp [f]⟩, ⟨1, ?_, by simp [f]⟩, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ht
  · simpa [Z] using hx
  · simpa [Z] using hy
  · exact hpc.isConnected.isPreconnected.image f
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn

end Lines

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

variable (m : NondegChainMarking S κ) (p₀ : M)

/-- **The parameter set** `U = {e | θ(AJ(·) − e) ≢ 0}`. -/
def goodSet : Set (κ → ℂ) :=
  {e | ∃ p, m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix}

/-- The slice `{e | AJ(p) − [e] ∉ Θ} = {e | θ(ℓ − e) ≠ 0}` for a lift `ℓ` of `AJ(p)`. -/
theorem slice_eq (p : M) {ℓ : κ → ℂ} (hℓ : Jac.mk _ ℓ = m.abelJacobi p₀ p) :
    {e : κ → ℂ | m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix} =
      (Homeomorph.subLeft ℓ) ⁻¹' {z | riemannTheta m.periodMatrix z ≠ 0} := by
  ext e
  simp only [mem_setOf_eq, mem_preimage, Homeomorph.subLeft_apply, ← hℓ, ← map_sub,
    mk_mem_thetaDivisor_iff m.isSiegel.1]

theorem slice_isOpen_dense_preconnected (p : M) :
    IsOpen {e : κ → ℂ | m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix} ∧
      Dense {e : κ → ℂ | m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix} ∧
      IsPreconnected
        {e : κ → ℂ | m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix} := by
  obtain ⟨ℓ, hℓ⟩ := Jac.mk_surjective _ (m.abelJacobi p₀ p)
  rw [m.slice_eq p₀ p hℓ]
  have hopen : IsOpen {z : κ → ℂ | riemannTheta m.periodMatrix z ≠ 0} :=
    isOpen_ne_fun (riemannTheta_continuous m.isSiegel.2) continuous_const
  refine ⟨hopen.preimage (Homeomorph.subLeft ℓ).continuous,
    (dense_riemannTheta_ne_zero m.isSiegel.2).preimage (Homeomorph.subLeft ℓ).isOpenMap, ?_⟩
  rw [← (Homeomorph.subLeft ℓ).image_symm]
  exact (isPreconnected_riemannTheta_ne_zero m.isSiegel.2).image _
    (Homeomorph.subLeft ℓ).symm.continuous.continuousOn

theorem goodSet_eq_iUnion :
    m.goodSet p₀ =
      ⋃ p, {e : κ → ℂ | m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix} := by
  ext e
  simp [goodSet]

/-- **`U` is open.** -/
theorem isOpen_goodSet : IsOpen (m.goodSet p₀) := by
  rw [goodSet_eq_iUnion]
  exact isOpen_iUnion fun p => (m.slice_isOpen_dense_preconnected p₀ p).1

/-- **`U` is dense.** -/
theorem dense_goodSet : Dense (m.goodSet p₀) := by
  refine (m.slice_isOpen_dense_preconnected p₀ p₀).2.1.mono ?_
  intro e he
  exact ⟨p₀, he⟩

/-- **`U` is connected.** -/
theorem isPreconnected_goodSet : IsPreconnected (m.goodSet p₀) := by
  set V : M → Set (κ → ℂ) :=
    fun p => {e | m.abelJacobi p₀ p - Jac.mk _ e ∉ thetaDivisor m.periodMatrix}
  have hV := fun p => m.slice_isOpen_dense_preconnected p₀ p
  haveI : Nonempty M := ⟨p₀⟩
  have heq : m.goodSet p₀ = ⋃ p, (V p ∪ V p₀) := by
    rw [goodSet_eq_iUnion, ← iUnion_union]
    exact (union_eq_left.2 (subset_iUnion V p₀)).symm
  rw [heq]
  obtain ⟨x, hx⟩ := (hV p₀).2.1.nonempty
  refine isPreconnected_iUnion ⟨x, mem_iInter.2 fun p => Or.inr hx⟩ fun p => ?_
  obtain ⟨y, hy⟩ := ((hV p).2.1.inter_of_isOpen_left (hV p₀).2.1 (hV p).1).nonempty
  exact IsPreconnected.union y hy.1 hy.2 (hV p).2.2 (hV p₀).2.2

omit [DecidableEq κ] in
/-- In genus `0` (`κ` empty) `θ ≡ 1`, so `Θ = ∅`. -/
theorem riemannTheta_ne_zero_of_isEmpty [IsEmpty κ] (Ω : Matrix κ κ ℂ) (z : κ → ℂ) :
    riemannTheta Ω z ≠ 0 := by
  rw [riemannTheta, tsum_eq_single (default : κ → ℤ)
    (fun n hn => absurd (Subsingleton.elim n default) hn)]
  exact Complex.exp_ne_zero _

/-- **`RiemannClassical` fails in genus `0`** (scope flag): with natural subtraction
`Fin (genus S - 1) = Fin 0`, so `W_{g−1} + c = {c} = Jac` (a point) while `Θ = ∅`. Hence the
targets must be proved under `0 < genus S`. -/
theorem not_riemannClassical_of_genus_eq_zero (hg : genus S = 0) :
    ¬ m.RiemannClassical p₀ := by
  intro h
  haveI : IsEmpty κ := Fintype.card_eq_zero_iff.1 (m.card_eq_genus.trans hg)
  obtain ⟨c, hc⟩ := h.riemann_theorem
  have hP : ∃ P : Fin (genus S - 1) → M, c = m.ajSum p₀ P + c := by
    let P : Fin (genus S - 1) → M := fun i => absurd i.2 (by omega)
    refine ⟨P, ?_⟩
    obtain ⟨x, hx⟩ := Jac.mk_surjective _ c
    obtain ⟨y, hy⟩ := Jac.mk_surjective _ (m.ajSum p₀ P + c)
    rw [← hy, ← hx, Subsingleton.elim x y]
  obtain ⟨z, hz, -⟩ := (hc c).2 hP
  exact riemannTheta_ne_zero_of_isEmpty _ z hz

end NondegChainMarking

end ArithCoh.Theta
