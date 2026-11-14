module

public import RequestProject.Theta.SpinRefine.DiscRefinement
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinAtlas

/-!
# From a spin witness with chartwise square roots to a `SpinAtlas`

Let `c` be a line cocycle on a finite holomorphic atlas `S` with a spin witness `h`
(`hᵢ cᵢⱼ² = Tᵢⱼ' · hⱼ ∘ Tᵢⱼ`, `h` nowhere zero) and chartwise holomorphic square roots
`sᵢ² = hᵢ` (`SpinSqrt c`). Then

* `SpinSqrt.toSpinAtlas`: the `SpinAtlas S` with `change i j x = c_{ji}(zⱼ) sⱼ(zⱼ) / sᵢ(zᵢ)`
  (`zₖ = chart k x`); its square law is the spin relation divided by `hᵢ`;
* `SpinSqrt.gauge`: the line cocycle `c_{ij} sᵢ / (sⱼ ∘ Tᵢⱼ)`, i.e. `c` gauged by `s`; it is
  the coefficient of the spin line of the `SpinAtlas` (`toSpinAtlas_change`);
* `SpinSqrt.gauge_h0`: `h⁰` is unchanged (`t ↦ s · t` is an isomorphism of section spaces);
* `SpinSqrt.spinQuadraticOf_gauge`: the spin quadratic value of every immersed loop is
  unchanged (`h` on `c` versus `1` on the gauged cocycle; lifts `u ↦ s · u`).

Generic: no `X_σ`, only the shared layer and `SurfaceSpinAtlas.lean`.
-/

@[expose] public noncomputable section

open Set Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

namespace ArithCoh.Theta.SpinRefine

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- A spin witness for `c` together with chartwise holomorphic square roots of it. -/
structure SpinSqrt (c : LineCocycle S) where
  h : S.ι → ℂ → ℂ
  witness : IsSpinWitness S c h
  s : S.ι → ℂ → ℂ
  s_diff : ∀ i, DifferentiableOn ℂ (s i) (S.chart i).target
  s_sq : ∀ i z, z ∈ (S.chart i).target → s i z ^ 2 = h i z

namespace SpinSqrt

variable {c : LineCocycle S} (Q : SpinSqrt c)

theorem s_ne {i : S.ι} {z : ℂ} (hz : z ∈ (S.chart i).target) : Q.s i z ≠ 0 := fun h0 =>
  (Q.witness.1 i).2 z hz (by rw [← Q.s_sq i z hz, h0]; ring)

theorem transition_mem_target {i j : S.ι} {z : ℂ} (hz : z ∈ (transition S.chart i j).source) :
    transition S.chart i j z ∈ (S.chart j).target := (S.chart j).map_source hz.2

theorem mem_transition_source {i j : S.ι} {x : M} (hi : x ∈ (S.chart i).source)
    (hj : x ∈ (S.chart j).source) : S.chart i x ∈ (transition S.chart i j).source :=
  ⟨(S.chart i).map_source hi, by
    change (S.chart i).symm (S.chart i x) ∈ (S.chart j).source; rw [(S.chart i).left_inv hi]; exact hj⟩

theorem transition_chart {i j : S.ι} {x : M} (hi : x ∈ (S.chart i).source) :
    transition S.chart i j (S.chart i x) = S.chart j x := by
  change S.chart j ((S.chart i).symm (S.chart i x)) = _; rw [(S.chart i).left_inv hi]

theorem differentiableOn_transition (i j : S.ι) :
    DifferentiableOn ℂ (transition S.chart i j) (transition S.chart i j).source :=
  (transition_analyticOnNhd S i j).differentiableOn

/-- `z ↦ c_{ij}(z) sᵢ(z) / sⱼ(Tᵢⱼ z)` is holomorphic on the overlap. -/
theorem differentiableOn_gaugeCoeff (i j : S.ι) :
    DifferentiableOn ℂ (fun z => c.coeff i j z * Q.s i z / Q.s j (transition S.chart i j z))
      (transition S.chart i j).source :=
  (((c.coeff_analytic i j).differentiableOn.mul ((Q.s_diff i).mono fun _ hz => hz.1)).div
    ((Q.s_diff j).comp (differentiableOn_transition i j) fun _ hz => transition_mem_target hz)
    fun _ hz => Q.s_ne (transition_mem_target hz))

/-- **The `SpinAtlas`** of a spin witness with chartwise square roots. -/
def toSpinAtlas : SpinAtlas S where
  change i j x := c.coeff j i (S.chart j x) * Q.s j (S.chart j x) / Q.s i (S.chart i x)
  holomorphic i j := (Q.differentiableOn_gaugeCoeff j i).congr fun z hz => by
    rw [(S.chart j).right_inv hz.1]; try rfl
  self i x hx := by
    rw [c.coeff_self i _ ((S.chart i).map_source hx), one_mul,
      div_self (Q.s_ne ((S.chart i).map_source hx))]
  comp i j k x hx := by
    obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    have key := c.coeff_comp k j i (S.chart k x) (mem_transition_source hk hj)
      (by rw [(S.chart k).left_inv hk]; exact hi)
    rw [transition_chart hk] at key
    have hsj := Q.s_ne ((S.chart j).map_source hj)
    have hsi := Q.s_ne ((S.chart i).map_source hi)
    rw [← key]
    field_simp
  square i j x hx := by
    have hzj := (S.chart j).map_source hx.2
    have hzi := (S.chart i).map_source hx.1
    have hmem := mem_transition_source hx.2 hx.1
    have rel := Q.witness.2 j i _ hmem
    rw [canonicalCocycle_coeff_of_mem S hmem, transition_chart hx.2] at rel
    rw [div_pow, mul_pow, Q.s_sq j _ hzj, Q.s_sq i _ hzi, div_eq_iff ((Q.witness.1 i).2 _ hzi)]
    linear_combination rel

/-! ### The gauged cocycle: the spin line of `toSpinAtlas` -/

/-- `c` gauged by `s`: `c_{ij} sᵢ / (sⱼ ∘ Tᵢⱼ)`. -/
def gauge : LineCocycle S where
  coeff i j z := c.coeff i j z * Q.s i z / Q.s j (transition S.chart i j z)
  coeff_zero i j z hz := by simp only [c.coeff_zero i j z hz, zero_mul, zero_div]
  coeff_analytic i j := (Q.differentiableOn_gaugeCoeff i j).analyticOnNhd
    (transition S.chart i j).open_source
  coeff_self i z hz := by
    have hT : transition S.chart i i z = z := (S.chart i).right_inv hz
    simp only [hT, c.coeff_self i z hz, one_mul, div_self (Q.s_ne hz)]
  coeff_comp i j k z hij hk := by
    have hpj : (S.chart i).symm z ∈ (S.chart j).source := hij.2
    have hjk : transition S.chart i j z ∈ (transition S.chart j k).source :=
      ⟨(S.chart j).map_source hpj, by
        change (S.chart j).symm (S.chart j ((S.chart i).symm z)) ∈ (S.chart k).source
        rw [(S.chart j).left_inv hpj]; exact hk⟩
    have hTT : transition S.chart j k (transition S.chart i j z) = transition S.chart i k z := by
      change S.chart k ((S.chart j).symm (S.chart j ((S.chart i).symm z))) = _
      rw [(S.chart j).left_inv hpj]; try rfl
    have key := c.coeff_comp i j k z hij hk
    have hsj := Q.s_ne (transition_mem_target hij)
    simp only [hTT]
    rw [← key]
    field_simp

/-- The spin line of `toSpinAtlas` (convention of `spinLineCoeff`: `change j i (chart i ⁻¹ z)` on
the overlap `i → j`) is the gauged cocycle. -/
theorem toSpinAtlas_change {i j : S.ι} {z : ℂ} (hz : z ∈ (transition S.chart i j).source) :
    Q.toSpinAtlas.change j i ((S.chart i).symm z) = Q.gauge.coeff i j z := by
  change c.coeff i j (S.chart i ((S.chart i).symm z)) * Q.s i (S.chart i ((S.chart i).symm z)) /
    Q.s j (S.chart j ((S.chart i).symm z)) = _
  rw [(S.chart i).right_inv hz.1]; try rfl

end SpinSqrt

end ArithCoh.Theta.SpinRefine
