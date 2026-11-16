import RequestProject.Zhang.SmoothMetrics

/-!
# Zhang (1992), Theorem 2.1 via Faltings's admissible metrics: the algebra

Zhang's Theorem 2.1 (Faltings, Gillet–Soulé): if `L̄` is a hermitian line
bundle with smooth metric of positive curvature, `deg L_K > 0` and
`L̄² > 0`, then some power of `L̄` has a nonzero small section. The Deligne
branch proves Faltings's Corollary to Theorem 3 for an ARBITRARY smooth
area density `A` (`faltingsRRCorollary_closed_of_lowerBound`): for an
`A`-admissible divisor `D` with `deg D > 0`, `D² > 0`, some `nD + div̂ f` is
positive — the Jensen form `∫ log ‖s‖ dμ_A ≤ 0` of a small section.

The route (task item 3): for `c₁(h) > 0` take `A := c₁(h)/deg`. Write the
metric as the `A`-admissible metric times `e^{-f}` (`(D, f)` in
`SmoothArakelovDivisor`). Testing the curvature against smooth `φ`,

  `∫ φ c₁(h) = deg D · ∫ φ dμ_A + ∫ f dd^c φ = deg D · ⨍ φ − κ E(f, φ)`

(`twistCurvature`); the first equality is the weak Green equation for the
`A`-Green function (Faltings's `dd^c g_A(·, q) = δ_q − μ_A`, a publication
hold on the branch, see rr/ComplexFibreNormalizedLogPotential.lean), which is
why `twistCurvature` is *defined* as the right-hand side and the weak Green
equation is recorded as the meaning of that definition, not used as a
proof step. Then:

* `curvature_admissible_iff`: `c₁(h) = deg D · μ_A` (tested against every
  `φ`) iff `E(f, φ) = 0` for every `φ`;
* `smoothPairing_eq_fibre_of_energy_zero`: such an `(D, f)` pairs exactly
  like the admissible divisor `D + Σ_w (⨍ f_w) F_w` — "`h` is `A`-Green up to
  the constants `⨍ f_w`";
* `zhang_theorem_2_1_jensen_of_effectivity`: hence Faltings's effectivity
  for `A`-admissible divisors gives Zhang's Theorem 2.1 (Jensen form) for
  `(D, f)`.

On the actual fibres, zero energy means `f` is constant
(`smoothFibreEnergy_self_eq_zero_iff`, SmoothMetricsFibre.lean); the
instance with the branch's Corollary is in `FaltingsInstances.lean`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Zhang

open ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D] {ι : Type*} [Fintype ι]
  {V : ι → Type*} [∀ w, AddCommGroup (V w)]
  (I : AdditiveIntersection D) (deg : D →+ ℝ) (ε : ι → ℝ) (κ : ℝ)
  (S : SmoothFibreCalculus V)

/-- The curvature of the metric `e^{-f}·h_A` on a bundle of degree `d`,
tested against the smooth function `φ` and normalized by `μ_A(X_w)`:
`d ⨍ φ dμ_A − κ E_w(f, φ)`, i.e. `deg · ⨍ φ + ∫ f dd^c φ`. Under the weak
Green equation for the `A`-Green function this is `μ_A(X_w)⁻¹ ∫ φ c₁(h)`. -/
def twistCurvature (d : ℝ) (w : ι) (f φ : V w) : ℝ :=
  d * S.avg w φ - κ * S.energy w f φ

omit [Fintype ι] in
/-- **The curvature is `deg · μ_A` iff the twist has no energy pairing.**
With `κ ≠ 0`: `c₁(e^{-f} h_A) = d · μ_A` (against every test function) iff
`E_w(f, φ) = 0` for every `φ`. -/
theorem curvature_admissible_iff (hκ : κ ≠ 0) (d : ℝ) (w : ι) (f : V w) :
    (∀ φ, twistCurvature κ S d w f φ = d * S.avg w φ) ↔ ∀ φ, S.energy w f φ = 0 := by
  unfold twistCurvature
  constructor
  · intro h φ
    have := h φ
    have : κ * S.energy w f φ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hκ
  · intro h φ
    rw [h φ, mul_zero, sub_zero]

/-- **"`h` is `A`-Green up to a constant", pairing form.** If every twist
`f_w` has zero energy pairing (curvature `deg · μ_A`), then `(D, f)` pairs
like the admissible divisor `D + inc(⨍ f)`, where `inc c = Σ_w c_w F_w`
satisfies Faltings's fibre rule. -/
theorem smoothPairing_eq_fibre_of_energy_zero (inc : (ι → ℝ) →+ D)
    (hdeg : ∀ c, deg (inc c) = 0)
    (hfib : ∀ x c, I.pair x (inc c) = deg x * ∑ w, ε w * c w)
    (x : SmoothArakelovDivisor D V) (hflat : ∀ w φ, S.energy w (x.2 w) φ = 0)
    (y : SmoothArakelovDivisor D V) :
    (smoothPairing I deg ε κ S).pair x y =
      (smoothPairing I deg ε κ S).pair (x.1 + inc (fun w => S.avg w (x.2 w)), 0) y := by
  change smoothPair I deg ε κ S _ _ = smoothPair I deg ε κ S _ _
  unfold smoothPair
  simp only [Pi.zero_apply, map_zero, map_add, hdeg, add_zero, I.add_left, mul_zero,
    hflat, sub_zero]
  rw [I.symm (inc _), hfib, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have h0 : S.energy w 0 (y.2 w) = 0 := by
    have h := S.energy_add_left w 0 0 (y.2 w)
    rw [add_zero] at h
    linarith
  rw [h0]
  ring

/-- **Zhang, Theorem 2.1, Jensen form, from Faltings-type effectivity.**
Let `hEff` be the effectivity theorem for admissible divisors (shape of
Faltings's Corollary: `D'² > 0`, `deg D' > 0` ⇒ some `nD' + div̂ g`
positive). Let `(D, f)` be a smooth bundle whose curvature is
`deg D · μ_A` (`hflat`; this is the choice `A = c₁(h)/deg`), with
`deg D > 0` and `(D, f)² > 0`. Then for the admissible model
`D' = D + Σ_w (⨍ f_w) F_w` of `(D, f)` some multiple `n D' + div̂ g` is
positive: `L̄^{⊗ n}` has a section with `∫ log ‖s‖ dμ_A ≤ 0` at every place
and effective finite divisor. -/
theorem zhang_theorem_2_1_jensen_of_effectivity (inc : (ι → ℝ) →+ D)
    (hdeg : ∀ c, deg (inc c) = 0)
    (hfib : ∀ x c, I.pair x (inc c) = deg x * ∑ w, ε w * c w)
    (Eff Princ : Set D)
    (hEff : ∀ D' : D, 0 < I.pair D' D' → 0 < deg D' →
      ∃ n : ℕ, 0 < n ∧ ∃ g ∈ Princ, n • D' + g ∈ Eff)
    (x : SmoothArakelovDivisor D V) (hflat : ∀ w φ, S.energy w (x.2 w) φ = 0)
    (hdegx : 0 < deg x.1) (hsq : 0 < (smoothPairing I deg ε κ S).pair x x) :
    ∃ n : ℕ, 0 < n ∧ ∃ g ∈ Princ,
      n • (x.1 + inc (fun w => S.avg w (x.2 w))) + g ∈ Eff := by
  set D' := x.1 + inc (fun w => S.avg w (x.2 w))
  have h1 := smoothPairing_eq_fibre_of_energy_zero I deg ε κ S inc hdeg hfib x hflat x
  have h2 := smoothPairing_eq_fibre_of_energy_zero I deg ε κ S inc hdeg hfib x hflat (D', 0)
  rw [smoothPairing_admissible] at h2
  have hD' : 0 < I.pair D' D' := by
    rw [h1, (smoothPairing I deg ε κ S).symm, h2] at hsq
    exact hsq
  refine hEff D' hD' ?_
  rw [map_add, hdeg, add_zero]
  exact hdegx

end ArithCoh.Zhang
