import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Faltings talk §5, M6: Frey's modular degree conjecture, as a Prop (NOT proved)

**Statement (talk §1.1, eq. (degree-conj)).** For `E/ℚ` of conductor `N` with optimal modular
parametrization `φ_E : X₀(N) → E`, and every `ε > 0`: `deg φ_E ≪_ε N^{2+ε}`. This is a
CONJECTURE (Frey; Goldfeld §1; Merel, Conj. 0.15). It is open, and nothing here proves it.

**What is abstract.** Mathlib has `WeierstrassCurve` but no conductor, no modularity theorem
and no modular parametrization. So `ModularParametrization E` is abstract data attached to an
integral Weierstrass model `E`: a conductor `N ≥ 1` with `N ∣ Δ(E)` (true for every integral
model: `N ∣ Δ_min ∣ Δ`, Ogg–Saito), and a degree `deg ≥ 1`. The conjecture
`FreyModularDegreeConjecture m` is a predicate on an assignment `m`. Its content is the claim
for `m` = (true conductor, true optimal degree), which cannot be pinned down here. The predicate
is not constant. It holds for some assignments (`frey_of_deg_one`) and fails for others
(`not_frey_example`), so it is neither trivially true nor trivially false.

**The talk's missing bridge (§5), documented, NOT formalized.** Relating `deg φ_E` to Arakelov
data on `X₀(N)` runs through:
* B1. `φ_E^* ω_E = c_E · f(q) dq/q`: Néron differential, newform `f`, Manin constant `c_E`;
* B2. `deg φ_E` in terms of the Petersson norm of `f`, periods, and arithmetic correction factors
  (congruence numbers, `c_E`);
* B3. comparison of the Petersson metric with the Arakelov metric on `ω_{X₀(N)}`, with explicit
  control at the cusps and at `p ∣ N`.
A completion would likely need (talk §6):
* R1. a global Arakelov/Petersson comparison, uniform in `N`, optimal at the cusps;
* R2. bounds on congruence numbers / modular degrees with no loss from Manin constants, bad
  primes, or old/newforms;
* R3. analytic input on special or adjoint `L`-values compatible with the exponent `2 + ε`.
No implication `(B1 ∧ B2 ∧ B3-type comparison) → degree bound` is stated. With the repo's
objects such a Prop would have to take the missing global inequality (R1–R3) as its hypothesis,
so it would only restate the conjecture. The talk itself says (§5.1) that it "does not contain
a complete inequality that isolates `deg φ_E` with exponent `2 + ε`". Stating that implication
would fake the bridge.
-/

noncomputable section
set_option autoImplicit false

namespace ArithCoh.FaltingsTalk

/-- Integral Weierstrass models with nonzero discriminant (elliptic curves over `ℚ`). -/
abbrev IntegralEllipticModel : Type := {E : WeierstrassCurve ℤ // E.Δ ≠ 0}

/-- **Abstract modular parametrization data** attached to `E` (see the module doc): a conductor
`N ≥ 1` with `N ∣ Δ(E)`, and a degree `≥ 1`. Abstract: neither field is computed from `E`. -/
structure ModularParametrization (E : WeierstrassCurve ℤ) where
  conductor : ℕ
  deg : ℕ
  conductor_pos : 0 < conductor
  deg_pos : 0 < deg
  conductor_dvd_disc : (conductor : ℤ) ∣ E.Δ

/-- **Frey's modular degree conjecture** (CONJECTURE, not proved). For the assignment `m` of
conductor and optimal modular degree: `∀ ε > 0, ∃ C, ∀ E, deg φ_E ≤ C · N_E^{2+ε}`. It is the
intended statement only when `m E` is the true conductor and optimal degree of `E`. That cannot
be expressed here (no conductor or modularity in Mathlib). Source: talk §1.1; Goldfeld,
*Modular forms, elliptic curves, and the ABC conjecture*, §1; Merel, Conj. 0.15. -/
def FreyModularDegreeConjecture (m : ∀ E : IntegralEllipticModel, ModularParametrization E.1) :
    Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ E : IntegralEllipticModel,
    ((m E).deg : ℝ) ≤ C * ((m E).conductor : ℝ) ^ (2 + ε)

/-- The assignment with conductor `1` and degree `d E`. -/
def constAssignment (d : IntegralEllipticModel → ℕ) (hd : ∀ E, 0 < d E) :
    ∀ E : IntegralEllipticModel, ModularParametrization E.1 :=
  fun E => ⟨1, d E, one_pos, hd E, by simp⟩

/-- Anti-vacuity (1): the predicate holds for bounded degrees. -/
theorem frey_of_deg_one : FreyModularDegreeConjecture (constAssignment (fun _ => 1) (fun _ => one_pos)) := by
  intro ε _
  refine ⟨1, fun E => ?_⟩
  simp [constAssignment]

/-- The curve `y² = x³ + n`. -/
def mordellCurve (n : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, n⟩

theorem mordellCurve_Δ (n : ℤ) : (mordellCurve n).Δ = -432 * n ^ 2 := by
  simp [mordellCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- Anti-vacuity (2): the predicate fails for an unbounded degree at bounded conductor
(`deg = |a₆| + 1` with conductor `1`, on the curves `y² = x³ + n`). -/
theorem not_frey_example :
    ¬ FreyModularDegreeConjecture (constAssignment (fun E => E.1.a₆.natAbs + 1) (fun _ => Nat.succ_pos _)) := by
  intro h
  obtain ⟨C, hC⟩ := h 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hΔ : (mordellCurve (n + 1 : ℕ)).Δ ≠ 0 := by
    rw [mordellCurve_Δ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (by exact_mod_cast Nat.succ_ne_zero n))
  have := hC ⟨mordellCurve (n + 1 : ℕ), hΔ⟩
  have h2 : (mordellCurve (n + 1 : ℕ)).a₆.natAbs = n + 1 := by
    simp only [mordellCurve]; exact Int.natAbs_natCast _
  simp only [constAssignment, Nat.cast_one, Real.one_rpow, mul_one, h2] at this
  push_cast at this
  linarith

end ArithCoh.FaltingsTalk
