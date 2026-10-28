module

public import RequestProject.Jorgenson.ForwardJorgensonPolyakovSurfaceV
public import RequestProject.Jorgenson.ForwardDeligneAnomalyBalance

/-!
# The torsion anomaly for a change of the line metric: abstract core

Setting (realised on `X_σ` in `ForwardDeligneLineAnomalyActual`): the line metric moves as
`H_u = e^{u f} H` (`u ∈ [0,1]`), the area density `A` is fixed. On the fixed Hilbert space the
mass form `∫ e^{uf} A H |s|²` **and** the energy form `∫ e^{uf} H |∂̄s|²` change. For an
eigenvector `e` (`u`-normalised, `λ > 0`) the Rayleigh quotient gives

  `λ' = ⟨f ∂̄e, ∂̄e⟩_u − λ ⟨f e, e⟩_u`,

so the zero-mode-removed heat trace `θ_u(t) = ∑_{λ>0} e^{-tλ}` satisfies the **line Duhamel
identity**

  `∂_u θ_u(t) = t ∂_t F_u(t)`,  `F_u(t) = T¹_u(t) − T⁰_u(t)`,

with `T⁰_u(t) = ∑_{λ>0} e^{-tλ}⟨f e, e⟩_u` (scalar side) and
`T¹_u(t) = ∑_{λ>0} e^{-tλ}⟨f ∂̄e, ∂̄e⟩_u / λ` (the weighted trace of `∂̄∂̄*` on the nonzero
spectrum of the degree-one side; `∂̄e/√λ` is an orthonormal eigenbasis there,
`ForwardDeligneQuillenSpectralCore`).

## Mellin step (`logDet_line_variation`)
If `θ₁ − θ₀ = t V'` (with `V = ∫₀¹ F_u du`), `V − w/t → v₀` at `0⁺` and `V → V_∞` at `∞`, then
`log det'₁ − log det'₀ = v₀ − V_∞` and the constant heat coefficients agree. This is the
Polyakov Mellin step (`PolyakovSurface.logDet_variation_pos`) applied to `−V`.

## Heat coefficients (`lineAnomaly_constant`)
In the branch normalisation (`exists_spectral_seeley`) the scalar weighted constant term at
`H_u` is `κ⁰(u) = (1/12π)∫fK dµ − W_{log H_u}(f)/(8π) = ∫ f (½ c₁(L,H_u) − ⅙ c₁(ω))`
(`c₁(ω,h_A) = −(1/2π) K dµ`, `c₁(L,H) = −(1/4π) Δ_eucl log H`). The degree-one side is the
scalar operator of the Serre dual `ω ⊗ L⁻¹` (metric `(A H)⁻¹`), whose constant is
`κ¹(u) = ∫ f (⅓ c₁(ω) − ½ c₁(L,H_u))`; their difference is the McKean–Singer local index
density `c₁(L) − ½c₁(ω)` (`ch(L) Td(X)`). With `c₁(L,H_u) = c₁(L,H) + u·ddc f`:

  `d/du log det'_u = κ¹(u) − κ⁰(u) + Z⁰(u) − Z¹(u) = ∫ f (½ c₁(ω) − c₁(L,H_u)) + Z⁰(u) − Z¹(u)`,

`Z⁰(u) = Tr(f P_{H⁰})`, `Z¹(u) = Tr(f P_{H¹})` (zero-mode traces), and integrated

  `log det'₁ − log det'₀ = ½∫f c₁(ω) − ½∫ f (c₁(L,H₀) + c₁(L,H₁)) + ∫₀¹ (Z⁰ − Z¹)`.

## L² metric (`ForwardDeligneLineAnomalyGram`)
`d/du log ‖t‖²_{L²} = Z⁰(u) − Z¹(u)` on `det H⁰ ⊗ (det H¹)⁻¹` (Jacobi's formula for the Gram
determinants of fixed cohomology bases).

## The torsion anomaly (`quillen_anomaly`, `quillen_anomaly_bgsTwelve`)
The zero-mode traces cancel in the Quillen combination `log‖·‖²_{L²} − log det'`:

  `Δ (log‖·‖²_{L²} − log det') = ½∫f (c₁(L,H₀) + c₁(L,H₁)) − ½∫ f c₁(ω)`,

i.e. `12 ΔT = bgsTwelve (c₁(ω), 0) (c₁(L), f)` (`CurveForms.bgsTwelve_fix_omega`).
Note the sign: the *local* anomaly holds for `log‖·‖²_{L²} − log det'` (the branch's
`complexFibreIntegratedCohomologySpectralNorm`, Quillen's convention), whereas
`log ‖·‖²_{a.t.} = log‖·‖²_{L²} + log det'` (`DeligneQuillen.deligneTorsionNorm`) moves by
`2 Δlog‖·‖²_{L²} − (BGS)` (`deligne_convention_anomaly`); the two agree for constant `f`
(where `Δlog det' = 0`), which is the case `torsion_constant_balance`.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter intervalIntegral
open scoped Topology

namespace ArithCoh.Jorgenson.DeligneLineAnomaly

open ArithCoh.Jorgenson.ZetaContinuity ArithCoh.Jorgenson.PolyakovSurface
  ArithCoh.Jorgenson.PolyakovSurfaceV

/-! ### The Mellin step for the line-metric family -/

/-- **Mellin step for the line Duhamel identity** `θ₁ − θ₀ = t V'`. If `V − w/t → v₀` at `0⁺`
and `V → V_∞` at `∞`, and `θ₁ − θ₀` has a two-term expansion, then the leading coefficients
match (`b₁ − b₀ = −w`), the constant coefficients agree, and
`log det'₁ − log det'₀ = v₀ − V_∞` (`log det' = −derivValue`). -/
theorem logDet_line_variation {θ₁ θ₀ V V' : ℝ → ℝ} {b₁ c₁ b₀ c₀ w v₀ Vinf τ B α : ℝ}
    (h₁ : IntegrableOn (fun t => remainder θ₁ b₁ c₁ t / t) (Ioi 0))
    (h₀ : IntegrableOn (fun t => remainder θ₀ b₀ c₀ t / t) (Ioi 0))
    (hτ : 0 < τ) (hα : 0 < α)
    (hexp : ∀ t, 0 < t → t ≤ τ → |(θ₁ t - θ₀ t) - (b₁ - b₀) / t - (c₁ - c₀)| ≤ B * t ^ α)
    (duhamel : ∀ t, 0 < t → θ₁ t - θ₀ t = t * V' t)
    (hderiv : ∀ t, 0 < t → HasDerivAt V (V' t) t)
    (hzero : Tendsto (fun t => V t - w / t) (𝓝[>] 0) (𝓝 v₀))
    (hinf : Tendsto V atTop (𝓝 Vinf)) :
    b₁ - b₀ = -w ∧ c₁ = c₀ ∧ -derivValue θ₁ b₁ c₁ - -derivValue θ₀ b₀ c₀ = v₀ - Vinf := by
  -- work with `X = -V`, for which `θ₁ - θ₀ = -t X'`
  have hX : ∀ t, 0 < t → HasDerivAt (fun s => -V s) (-(θ₁ t - θ₀ t) / t) t := by
    intro t ht
    have := (hderiv t ht).neg
    convert this using 1
    rw [duhamel t ht]; field_simp
  have hlim : Tendsto (fun t => -V t - (-w) / t) (𝓝[>] 0) (𝓝 (-v₀)) := by
    have := hzero.neg
    refine this.congr fun t => ?_
    ring
  obtain ⟨hβ, hc⟩ := leading_eq_of_tendsto (θd := fun t => θ₁ t - θ₀ t) hτ hα hexp hX hlim
  refine ⟨hβ.symm, by linarith, ?_⟩
  have h := logDet_variation_pos (V := fun s => -V s) (V' := fun s => -V' s) (v := -w) h₁ h₀
    (fun t ht => by rw [duhamel t ht]; ring) hβ.symm (by linarith)
    (fun t ht => (hderiv t ht).neg) hlim hinf.neg
  linarith

/-! ### Heat coefficients and the integrated anomaly -/

/-- `∫₀¹ (a + u b) du = a + b/2`. -/
theorem integral_affine (a b : ℝ) : ∫ u in (0 : ℝ)..1, (a + u * b) = a + b / 2 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => a * u + u ^ 2 / 2 * b) (a + x * b) x := by
    intro x _
    have := ((hasDerivAt_id x).const_mul a).add (((hasDerivAt_pow 2 x).div_const 2).mul_const b)
    convert this using 1
    simp
  rw [integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable 0 1)]
  ring

/-- The scalar (degree-zero) weighted Seeley constant at `H_u`:
`κ⁰(u) = ∫ f (½ c₁(L,H_u) − ⅙ c₁(ω))`, written with `pfL = ∫ f c₁(L,H)`,
`pfd = ∫ f ddc f`, `pfω = ∫ f c₁(ω)`. -/
def kappa0 (pfL pfd pfω u : ℝ) : ℝ := (pfL + u * pfd) / 2 - pfω / 6

/-- The degree-one (Serre dual) weighted Seeley constant at `H_u`:
`κ¹(u) = ∫ f (⅓ c₁(ω) − ½ c₁(L,H_u))`. -/
def kappa1 (pfL pfd pfω u : ℝ) : ℝ := pfω / 3 - (pfL + u * pfd) / 2

/-- McKean–Singer: `κ⁰ − κ¹ = ∫ f (c₁(L,H_u) − ½ c₁(ω))` (local index density `ch(L)Td`). -/
theorem kappa0_sub_kappa1 (pfL pfd pfω u : ℝ) :
    kappa0 pfL pfd pfω u - kappa1 pfL pfd pfω u = (pfL + u * pfd) - pfω / 2 := by
  unfold kappa0 kappa1; ring

/-- `∫₀¹ (κ¹ − κ⁰) = ½ ∫ f c₁(ω) − ½ ∫ f (c₁(L,H₀) + c₁(L,H₁))`, `c₁(L,H₁) = c₁(L,H₀) + ddc f`. -/
theorem integral_kappa1_sub_kappa0 (pfL pfd pfω : ℝ) :
    ∫ u in (0 : ℝ)..1, (kappa1 pfL pfd pfω u - kappa0 pfL pfd pfω u) =
      pfω / 2 - (pfL + (pfL + pfd)) / 2 := by
  have : (fun u => kappa1 pfL pfd pfω u - kappa0 pfL pfd pfω u) =
      fun u => (pfω / 2 - pfL) + u * (-pfd) := by
    funext u; unfold kappa0 kappa1; ring
  rw [this, integral_affine]; ring

/-- **The torsion (Quillen) anomaly, numerical form.** Suppose
* `Δlog det' = v₀ − V_∞` with `v₀ = ∫₀¹ ((κ¹ − Z¹) − (κ⁰ − Z⁰))` and `V_∞ = 0` (the constant
  term of `V = ∫₀¹ (T¹ − T⁰)` with zero modes removed, which decays at `∞`);
* `Δlog‖·‖²_{L²} = ∫₀¹ (Z⁰ − Z¹)` (Jacobi's formula for the cohomology Gram determinants).
Then the zero-mode traces cancel and
`Δ(log‖·‖²_{L²} − log det') = ½ ∫ f (c₁(L,H₀) + c₁(L,H₁)) − ½ ∫ f c₁(ω)`. -/
theorem quillen_anomaly {pfL pfd pfω dLogDet dLogL2 : ℝ} {Z0 Z1 : ℝ → ℝ}
    (hZ0 : IntervalIntegrable Z0 volume 0 1) (hZ1 : IntervalIntegrable Z1 volume 0 1)
    (hdet : dLogDet = ∫ u in (0 : ℝ)..1,
      ((kappa1 pfL pfd pfω u - Z1 u) - (kappa0 pfL pfd pfω u - Z0 u)))
    (hL2 : dLogL2 = ∫ u in (0 : ℝ)..1, (Z0 u - Z1 u)) :
    dLogL2 - dLogDet = (pfL + (pfL + pfd)) / 2 - pfω / 2 := by
  have hk : IntervalIntegrable (fun u => kappa1 pfL pfd pfω u - kappa0 pfL pfd pfω u) volume 0 1 :=
    (by unfold kappa0 kappa1; fun_prop : Continuous fun u =>
      kappa1 pfL pfd pfω u - kappa0 pfL pfd pfω u).intervalIntegrable 0 1
  have hsplit : (fun u => (kappa1 pfL pfd pfω u - Z1 u) - (kappa0 pfL pfd pfω u - Z0 u)) =
      fun u => (kappa1 pfL pfd pfω u - kappa0 pfL pfd pfω u) + (Z0 u - Z1 u) := by
    funext u; ring
  rw [hdet, hL2, hsplit, intervalIntegral.integral_add hk (hZ0.sub hZ1),
    integral_kappa1_sub_kappa0]
  ring

/-! ### The instance of `bgsTwelve` -/

open ArithCoh.Jorgenson.DeligneAnomaly

/-- **BGS anomaly as an instance of `bgsTwelve`.** In any curve-forms calculus `T` in which
`pfL = ∫ f c₁(L,H)`, `pfd = ∫ f ddc f`, `pfω = ∫ f c₁(ω)`, the Quillen anomaly of
`quillen_anomaly` is `12 ΔT = bgsTwelve (c₁(ω), 0) (c₁(L,H), f)` (`ω` fixed). -/
theorem quillen_anomaly_bgsTwelve {Fun Ω : Type*} [AddCommGroup Fun] [AddCommGroup Ω]
    (T : CurveForms ℝ Fun Ω) (cω cL : Ω) (f : Fun) {ΔT : ℝ}
    (hΔ : ΔT = (T.pair f cL + (T.pair f cL + T.pair f (T.ddc f))) / 2 - T.pair f cω / 2) :
    12 * ΔT = T.bgsTwelve (cω, 0) (cL, f) := by
  rw [T.bgsTwelve_fix_omega cω (cL, f), hΔ]
  simp only [CurveForms.newC, map_add, map_sub]
  ring

/-- Packaged: the hypotheses of `quillen_anomaly` give the `bgsTwelve` balance input. -/
theorem bgsTwelve_of_line_variation {Fun Ω : Type*} [AddCommGroup Fun] [AddCommGroup Ω]
    (T : CurveForms ℝ Fun Ω) (cω cL : Ω) (f : Fun) {dLogDet dLogL2 : ℝ} {Z0 Z1 : ℝ → ℝ}
    (hZ0 : IntervalIntegrable Z0 volume 0 1) (hZ1 : IntervalIntegrable Z1 volume 0 1)
    (hdet : dLogDet = ∫ u in (0 : ℝ)..1,
      ((kappa1 (T.pair f cL) (T.pair f (T.ddc f)) (T.pair f cω) u - Z1 u) -
        (kappa0 (T.pair f cL) (T.pair f (T.ddc f)) (T.pair f cω) u - Z0 u)))
    (hL2 : dLogL2 = ∫ u in (0 : ℝ)..1, (Z0 u - Z1 u)) :
    12 * (dLogL2 - dLogDet) = T.bgsTwelve (cω, 0) (cL, f) :=
  quillen_anomaly_bgsTwelve T cω cL f (quillen_anomaly hZ0 hZ1 hdet hL2)

/-- **Deligne's convention.** `log ‖·‖²_{a.t.} = log‖·‖²_{L²} + log det'` moves by
`2 Δlog‖·‖²_{L²} − (Quillen anomaly)`; it satisfies the BGS balance only when the L² part
does (e.g. constant `f`, where `Δlog det' = 0`). -/
theorem deligne_convention_anomaly {dLogDet dLogL2 ΔQ : ℝ} (hQ : dLogL2 - dLogDet = ΔQ) :
    dLogL2 + dLogDet = 2 * dLogL2 - ΔQ := by linarith

end ArithCoh.Jorgenson.DeligneLineAnomaly
