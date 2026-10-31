module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Instances.Matrix

/-!
# Explicit Dirichlet-to-Neumann blocks on the flat (NS / scalar) cylinder

This is item 1 of milestone G0 of the gluing route (`docs/Jorgenson/DESIGN_SPIKE_C3C4.md`, §2.3
and §6). Everything here is elementary one-variable analysis; no surfaces occur.

## Normalization

On the flat cylinder `ζ = t + iθ`, `θ ∈ ℝ/2πℤ`, a function (for `S`: a section written in the
flat frame `(dζ)^{1/2}`, which makes it `θ`-antiperiodic) is expanded as `Σ_ν u_ν(t) e^{iνθ}`,
with `ν ∈ ½ + ℤ` (Neveu–Schwarz, spin operator `S`) or `ν ∈ ℤ` (scalar).
The flat Laplacian `Δ = -(∂_t² + ∂_θ²)` at spectral parameter `λ`, `(Δ + λ)u = 0`, becomes in
mode `ν` the ODE

  `u_ν'' = κ² u_ν`,  `κ = √(ν² + λ)`.

The branch's `S = ∂̄*∂̄` is `¼ Δ` in this frame, so `(S + μ)u = 0` is the same ODE with
`λ = 4μ` (`nsKappa ν (4 * μ)`), and the Dirichlet-to-Neumann map of the energy form
`¼ ∫ |∇u|²` is `¼` times the blocks below (all bounds scale by the same `¼`).
All statements are for the unnormalized blocks: the DtN map of `∫ |∇u|²`, i.e. the outward
normal derivative of the `κ`-harmonic extension.

## Contents

* `ode_exp_repr`: every solution of `u'' = κ²u` on `[0, L]` is `A e^{κt} + B e^{-κt}`
  (explicit `A`, `B`), proved from the ODE (no ODE uniqueness theorem is assumed).
* `annulusDtN`: the 2×2 block of the cylinder `[0, L]`, i.e.
  `κ [[coth κL, -csch κL], [-csch κL, coth κL]]`, written with `Real.exp`;
  `annulusDtN_mulVec_of_ode`: it maps the boundary values `(u 0, u L)` of a solution to its
  outward normal derivatives `(-u' 0, u' L)`.
* `halfCylinder_dtN_of_ode`: a bounded solution on `[0, ∞)` has `-u' 0 = κ u 0`
  (half-cylinder DtN `= κ`); `tendsto_annulusDtN`: `annulusDtN κ L → κ • 1` as `L → ∞`.
* `capDtN`: cylinder of length `T` closed off by a cap with Robin (cap DtN) coefficient `b`;
  `capDtN_mul_of_ode`: it is the DtN of the solution with `u' T = -b u T`;
  `abs_capDtN_sub_le`: `|capDtN κ T b - κ| ≤ 4 κ e^{-2κT}` for `b ≥ 0`, `κT ≥ ½`.
  (`b ≥ 0` is the Lichnerowicz positivity of the cap, kept as an explicit hypothesis.)
* `norm_annulusDtN_sub_le`: `Σ_{ij} |(annulusDtN κ L - κ • 1) i j| ≤ 8 κ e^{-κL}`
  for `κL ≥ 1` (this ℓ¹-entry norm dominates every matrix norm and the trace norm).
* `nsMode_sum_le`: `Σ_{ν ∈ ½+ℤ} κ_ν e^{-κ_ν L} ≤ 4 e^{-L/2}` for `L ≥ 2`, uniformly in `λ ≥ 0`;
  `nsMode_sum_le_decay`: `≤ 4 (1 + √λ) e^{-L/4} e^{-√λ L/2}` for `L ≥ 4` (integrable in `λ`);
  `nsAnnulus_sum_le`, `nsCap_sum_le`: the summed annulus and cap block errors.
* Scalar `ν = 0, λ = 0`: `zeroModeDtN L = (1/L) [[1,-1],[-1,1]]`, rank one
  (`zeroModeDtN_eq_vecMulVec`), and `zeroModeDtN_mulVec_of_ode` from `u'' = 0`.
-/

@[expose] public noncomputable section

open Set Filter Matrix
open scoped Topology

namespace ArithCoh.Jorgenson.Gluing

/-! ### The ODE `u'' = κ² u` -/

/-- **Explicit solution of the mode ODE.** If `u' ` is the derivative of `u` and `κ² u` the
derivative of `u'` on `[0, L]`, then `u = A e^{κt} + B e^{-κt}` there, with
`A = (u' 0 + κ u 0)/(2κ)`, `B = (κ u 0 - u' 0)/(2κ)`. -/
theorem ode_exp_repr {κ L : ℝ} (hκ : κ ≠ 0) {u u' : ℝ → ℝ}
    (hu : ∀ t ∈ Icc 0 L, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc 0 L, HasDerivAt u' (κ ^ 2 * u t) t) :
    ∀ t ∈ Icc 0 L,
      u t = (u' 0 + κ * u 0) / (2 * κ) * Real.exp (κ * t) +
          (κ * u 0 - u' 0) / (2 * κ) * Real.exp (-(κ * t)) ∧
        u' t = κ * ((u' 0 + κ * u 0) / (2 * κ) * Real.exp (κ * t) -
          (κ * u 0 - u' 0) / (2 * κ) * Real.exp (-(κ * t))) := by
  -- `p = (u' + κu) e^{-κt}` and `q = (u' - κu) e^{κt}` are constant.
  set p : ℝ → ℝ := fun t => (u' t + κ * u t) * Real.exp (-(κ * t)) with hp
  set q : ℝ → ℝ := fun t => (u' t - κ * u t) * Real.exp (κ * t) with hq
  have hpd : ∀ t ∈ Icc 0 L, HasDerivAt p 0 t := by
    intro t ht
    have hl : HasDerivAt (fun x : ℝ => -(κ * x)) (-κ) t := by
      simpa using ((hasDerivAt_id t).const_mul κ).neg
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(κ * x))) (Real.exp (-(κ * t)) * (-κ)) t :=
      (Real.hasDerivAt_exp _).comp t hl
    have h1 := ((hu' t ht).add ((hu t ht).const_mul κ)).mul hexp
    convert h1 using 1
    simp only [Pi.add_apply]; ring
  have hqd : ∀ t ∈ Icc 0 L, HasDerivAt q 0 t := by
    intro t ht
    have hl : HasDerivAt (fun x : ℝ => κ * x) κ t := by
      simpa using ((hasDerivAt_id t).const_mul κ)
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (κ * x)) (Real.exp (κ * t) * κ) t :=
      (Real.hasDerivAt_exp _).comp t hl
    have h1 := ((hu' t ht).sub ((hu t ht).const_mul κ)).mul hexp
    convert h1 using 1
    simp only [Pi.sub_apply]; ring
  have hpc : ContinuousOn p (Icc 0 L) := fun t ht => (hpd t ht).continuousAt.continuousWithinAt
  have hqc : ContinuousOn q (Icc 0 L) := fun t ht => (hqd t ht).continuousAt.continuousWithinAt
  have hpconst := constant_of_has_deriv_right_zero hpc
    (fun t ht => (hpd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  have hqconst := constant_of_has_deriv_right_zero hqc
    (fun t ht => (hqd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  intro t ht
  have e1 := hpconst t ht
  have e2 := hqconst t ht
  simp only [hp, hq, mul_zero, neg_zero, Real.exp_zero, mul_one] at e1 e2
  have hE : Real.exp (κ * t) * Real.exp (-(κ * t)) = 1 := by
    rw [← Real.exp_add]; simp
  have hEpos := Real.exp_pos (κ * t)
  have hE'pos := Real.exp_pos (-(κ * t))
  -- solve the 2×2 linear system for `u t`, `u' t`
  have hsum : u' t + κ * u t = (u' 0 + κ * u 0) * Real.exp (κ * t) := by
    have := congrArg (· * Real.exp (κ * t)) e1
    simp only at this
    rw [mul_assoc, mul_comm (Real.exp _) (Real.exp _), hE, mul_one] at this
    exact this
  have hdiff : u' t - κ * u t = (u' 0 - κ * u 0) * Real.exp (-(κ * t)) := by
    have := congrArg (· * Real.exp (-(κ * t))) e2
    simp only at this
    rw [mul_assoc, hE, mul_one] at this
    exact this
  constructor
  · field_simp
    linear_combination hsum - hdiff
  · field_simp
    linear_combination hsum + hdiff

/-! ### The annulus (finite cylinder) block -/

/-- The DtN block of the flat cylinder `[0, L] × S¹` in one angular mode, `κ > 0`:
`κ [[coth κL, -csch κL], [-csch κL, coth κL]]`. -/
def annulusDtN (κ L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)),
     -(2 * κ * Real.exp (-κ * L)) / (1 - Real.exp (-2 * κ * L));
     -(2 * κ * Real.exp (-κ * L)) / (1 - Real.exp (-2 * κ * L)),
     κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L))]

theorem exp_neg_two_mul (κ L : ℝ) :
    Real.exp (-2 * κ * L) = Real.exp (-κ * L) ^ 2 := by
  rw [sq, ← Real.exp_add]; ring_nf

theorem exp_neg_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 :=
  Real.exp_lt_one_iff.mpr (by linarith)

theorem mulVec_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    M *ᵥ ![x, y] = ![M 0 0 * x + M 0 1 * y, M 1 0 * x + M 1 1 * y] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The pure algebra behind `annulusDtN_mulVec_of_ode` (`X = e^{κL}`, `E = e^{-κL}`). -/
theorem annulus_algebra (κ A B E X : ℝ) (hXE : X * E = 1) (hden : 1 - E ^ 2 ≠ 0) :
    κ * (1 + E ^ 2) / (1 - E ^ 2) * (A + B) + -(2 * κ * E) / (1 - E ^ 2) * (A * X + B * E) =
        -(κ * (A - B)) ∧
      -(2 * κ * E) / (1 - E ^ 2) * (A + B) + κ * (1 + E ^ 2) / (1 - E ^ 2) * (A * X + B * E) =
        κ * (A * X - B * E) := by
  constructor
  · rw [show κ * (1 + E ^ 2) / (1 - E ^ 2) * (A + B) + -(2 * κ * E) / (1 - E ^ 2) *
        (A * X + B * E) = (κ * (1 + E ^ 2) * (A + B) - 2 * κ * E * (A * X + B * E)) /
          (1 - E ^ 2) by ring, div_eq_iff hden]
    linear_combination (-2 * κ * A) * hXE
  · rw [show -(2 * κ * E) / (1 - E ^ 2) * (A + B) + κ * (1 + E ^ 2) / (1 - E ^ 2) *
        (A * X + B * E) = (-2 * κ * E * (A + B) + κ * (1 + E ^ 2) * (A * X + B * E)) /
          (1 - E ^ 2) by ring, div_eq_iff hden]
    linear_combination (2 * κ * A * E) * hXE

/-- **The annulus DtN map from the ODE.** For a solution of `u'' = κ²u` on `[0, L]`, the block
maps the Dirichlet data `(u 0, u L)` to the outward normal derivatives `(-u' 0, u' L)`. -/
theorem annulusDtN_mulVec_of_ode {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) {u u' : ℝ → ℝ}
    (hu : ∀ t ∈ Icc 0 L, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc 0 L, HasDerivAt u' (κ ^ 2 * u t) t) :
    annulusDtN κ L *ᵥ ![u 0, u L] = ![-u' 0, u' L] := by
  have h0 := ode_exp_repr hκ.ne' hu hu' 0 ⟨le_rfl, hL.le⟩
  have h1 := ode_exp_repr hκ.ne' hu hu' L ⟨hL.le, le_rfl⟩
  generalize (u' 0 + κ * u 0) / (2 * κ) = A at h0 h1
  generalize (κ * u 0 - u' 0) / (2 * κ) = B at h0 h1
  set E := Real.exp (-κ * L) with hEdef
  set X := Real.exp (κ * L) with hXdef
  have hXE : X * E = 1 := by
    rw [hXdef, hEdef, ← Real.exp_add]; simp
  have hE1 : E < 1 := by
    rw [hEdef, show -κ * L = -(κ * L) by ring]; exact exp_neg_lt_one (mul_pos hκ hL)
  have hEpos : 0 < E := Real.exp_pos _
  have hden : 1 - E ^ 2 ≠ 0 := by nlinarith
  have hneg : Real.exp (-(κ * L)) = E := by rw [hEdef]; ring_nf
  simp only [mul_zero, Real.exp_zero, neg_zero, mul_one] at h0
  rw [hneg] at h1
  obtain ⟨hu0, hu'0⟩ := h0
  obtain ⟨huL, hu'L⟩ := h1
  have halg := annulus_algebra κ A B E X hXE hden
  rw [mulVec_fin_two]
  ext i
  fin_cases i
  · show κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)) * u 0 +
      -(2 * κ * Real.exp (-κ * L)) / (1 - Real.exp (-2 * κ * L)) * u L = -u' 0
    rw [exp_neg_two_mul, ← hEdef, hu0, huL, hu'0]
    exact halg.1
  · show -(2 * κ * Real.exp (-κ * L)) / (1 - Real.exp (-2 * κ * L)) * u 0 +
      κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)) * u L = u' L
    rw [exp_neg_two_mul, ← hEdef, hu0, huL, hu'L]
    exact halg.2

/-! ### Elementary exponential estimates -/

theorem exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-1)]

theorem exp_neg_le_half {x : ℝ} (hx : 1 ≤ x) : Real.exp (-x) ≤ 1 / 2 :=
  (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_one_le_half

/-! ### The half-cylinder -/

/-- **Half-cylinder DtN from the ODE.** A solution of `u'' = κ²u` on `[0, ∞)` that stays bounded
satisfies `-u' 0 = κ u 0`: the DtN map of the half-cylinder in mode `κ` is `κ`. -/
theorem halfCylinder_dtN_of_ode {κ : ℝ} (hκ : 0 < κ) {u u' : ℝ → ℝ}
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Ici (0 : ℝ), HasDerivAt u' (κ ^ 2 * u t) t)
    (hbdd : ∃ M, ∀ t, 0 ≤ t → |u t| ≤ M) :
    -u' 0 = κ * u 0 := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 le_rfl)
  have hA : (u' 0 + κ * u 0) / (2 * κ) = 0 := by
    by_contra hA
    set A := (u' 0 + κ * u 0) / (2 * κ)
    set B := (κ * u 0 - u' 0) / (2 * κ)
    have hApos : 0 < |A| := abs_pos.mpr hA
    set t := (M + |B|) / (|A| * κ) with htdef
    have ht : 0 ≤ t := by positivity
    have hrep := (ode_exp_repr hκ.ne' (L := t) (fun s hs => hu s hs.1)
      (fun s hs => hu' s hs.1) t ⟨ht, le_rfl⟩).1
    have hEle : Real.exp (-(κ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hEpos := Real.exp_pos (-(κ * t))
    have h1 : |A| * Real.exp (κ * t) ≤ M + |B| := by
      have e : A * Real.exp (κ * t) = u t - B * Real.exp (-(κ * t)) := by rw [hrep]; ring
      have hb : |B * Real.exp (-(κ * t))| ≤ |B| := by
        rw [abs_mul, abs_of_pos hEpos]
        exact mul_le_of_le_one_right (abs_nonneg _) hEle
      calc |A| * Real.exp (κ * t) = |A * Real.exp (κ * t)| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ = |u t - B * Real.exp (-(κ * t))| := by rw [e]
        _ ≤ |u t| + |B * Real.exp (-(κ * t))| := abs_sub _ _
        _ ≤ M + |B| := add_le_add (hM t ht) hb
    have h2 : 1 + κ * t ≤ Real.exp (κ * t) := by linarith [Real.add_one_le_exp (κ * t)]
    have h3 : |A| * κ * t = M + |B| := by
      rw [htdef]; field_simp
    nlinarith
  have : u' 0 + κ * u 0 = 0 := by
    rcases div_eq_zero_iff.mp hA with h | h
    · exact h
    · exact absurd h (by positivity)
  linarith

/-! ### The capped cylinder -/

/-- Reflection coefficient of a cylinder of length `T` closed by a cap whose own (Robin) DtN
coefficient in this mode is `b`: `r = e^{-2κT} (κ - b)/(κ + b)`. -/
def capReflection (κ T b : ℝ) : ℝ :=
  Real.exp (-2 * κ * T) * (κ - b) / (κ + b)

/-- DtN of the capped cylinder in one mode: `κ (1 - r)/(1 + r)`. -/
def capDtN (κ T b : ℝ) : ℝ :=
  κ * (1 - capReflection κ T b) / (1 + capReflection κ T b)

theorem abs_capReflection_le {κ T b : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) :
    |capReflection κ T b| ≤ Real.exp (-2 * κ * T) := by
  have hkb : 0 < κ + b := by linarith
  rw [capReflection, mul_div_assoc, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
    abs_of_pos hkb]
  have : |κ - b| / (κ + b) ≤ 1 := by
    rw [div_le_one hkb, abs_le]; constructor <;> linarith
  exact mul_le_of_le_one_right (Real.exp_pos _).le this

theorem one_add_capReflection_pos {κ T b : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (hb : 0 ≤ b) :
    0 < 1 + capReflection κ T b := by
  have hkb : 0 < κ + b := by linarith
  have hE : Real.exp (-2 * κ * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hE0 := Real.exp_pos (-2 * κ * T)
  rw [capReflection, show 1 + Real.exp (-2 * κ * T) * (κ - b) / (κ + b) =
    (κ * (1 + Real.exp (-2 * κ * T)) + b * (1 - Real.exp (-2 * κ * T))) / (κ + b) by
      field_simp; ring]
  apply div_pos _ hkb
  nlinarith

theorem cap_algebra (κ b A B E X r : ℝ) (hXE : X * E = 1) (hkb : 0 < κ + b)
    (hr : r = E ^ 2 * (κ - b) / (κ + b)) (h1r : 1 + r ≠ 0)
    (hrobin : κ * (A * X - B * E) = -b * (A * X + B * E)) :
    κ * (1 - r) / (1 + r) * (A + B) = -(κ * (A - B)) := by
  have hA' : A * (κ + b) = B * E ^ 2 * (κ - b) := by
    linear_combination E * hrobin - A * (κ + b) * hXE
  have hA : A = r * B := by
    rw [hr]; field_simp; linear_combination hA'
  rw [hA]
  field_simp
  ring

/-- **Capped-cylinder DtN from the ODE.** Let `u'' = κ²u` on `[0, T]` and let the cap at `t = T`
impose its DtN relation `u' T = -b u T` (continuity of value and normal derivative across the
gluing circle). Then the DtN map at `t = 0` (outward normal `-∂_t`) is `capDtN κ T b`. -/
theorem capDtN_mul_of_ode {κ T b : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (hb : 0 ≤ b) {u u' : ℝ → ℝ}
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc 0 T, HasDerivAt u' (κ ^ 2 * u t) t)
    (hrobin : u' T = -b * u T) :
    capDtN κ T b * u 0 = -u' 0 := by
  have h0 := ode_exp_repr hκ.ne' hu hu' 0 ⟨le_rfl, hT⟩
  have h1 := ode_exp_repr hκ.ne' hu hu' T ⟨hT, le_rfl⟩
  generalize (u' 0 + κ * u 0) / (2 * κ) = A at h0 h1
  generalize (κ * u 0 - u' 0) / (2 * κ) = B at h0 h1
  simp only [mul_zero, Real.exp_zero, neg_zero, mul_one] at h0
  obtain ⟨hu0, hu'0⟩ := h0
  obtain ⟨huT, hu'T⟩ := h1
  have hXE : Real.exp (κ * T) * Real.exp (-(κ * T)) = 1 := by rw [← Real.exp_add]; simp
  have h1r := (one_add_capReflection_pos hκ hT hb).ne'
  have hr : capReflection κ T b = Real.exp (-(κ * T)) ^ 2 * (κ - b) / (κ + b) := by
    rw [capReflection, sq, ← Real.exp_add]; ring_nf
  rw [hrobin, huT] at hu'T
  rw [capDtN, hu0, hu'0]
  exact cap_algebra κ b A B _ _ _ hXE (by linarith) hr h1r hu'T.symm

/-- **Cap bound.** Under the cap positivity `b ≥ 0` (Lichnerowicz, kept as a hypothesis) and
`κ T ≥ ½`, the capped-cylinder DtN differs from the half-cylinder value `κ` by at most
`4 κ e^{-2κT}`. (Some lower bound on `κT` is necessary: at `T = 0`, `capDtN κ 0 b = b`.) -/
theorem abs_capDtN_sub_le {κ T b : ℝ} (hκ : 0 < κ) (hT : 1 / 2 ≤ κ * T) (hb : 0 ≤ b) :
    |capDtN κ T b - κ| ≤ 4 * κ * Real.exp (-2 * κ * T) := by
  have hT0 : 0 ≤ T := by
    by_contra h; push_neg at h; nlinarith
  set r := capReflection κ T b
  set e := Real.exp (-2 * κ * T)
  have hr : |r| ≤ e := abs_capReflection_le hκ hb
  have he : e ≤ 1 / 2 := by
    have := exp_neg_le_half (x := 2 * κ * T) (by linarith)
    simpa [e, neg_mul] using this
  have hr' := abs_le.mp hr
  have h1r : 0 < 1 + r := one_add_capReflection_pos hκ hT0 hb
  have heq : capDtN κ T b - κ = -(2 * κ * r) / (1 + r) := by
    show κ * (1 - r) / (1 + r) - κ = _
    field_simp; ring
  rw [heq, abs_div, abs_of_pos h1r, div_le_iff₀ h1r, abs_neg, abs_mul, abs_mul,
    abs_of_pos hκ, abs_two]
  have h12 : 1 / 2 ≤ 1 + r := by linarith
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_left hr hκ.le, mul_nonneg (mul_nonneg hκ.le he0)
    (show 0 ≤ 1 + r - 1 / 2 by linarith)]

theorem tendsto_capDtN {κ b : ℝ} (hκ : 0 < κ) (hb : 0 ≤ b) :
    Tendsto (fun T => capDtN κ T b) atTop (𝓝 κ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun T => 4 * κ * Real.exp (-2 * κ * T)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show 0 < 2 * κ by linarith))
    simpa [Function.comp_def, neg_mul, mul_assoc] using h.const_mul (4 * κ)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 / (2 * κ))] with T hT
  have : 1 / 2 ≤ κ * T := by
    rw [div_le_iff₀ (by linarith)] at hT; linarith
  simpa [Real.norm_eq_abs] using abs_capDtN_sub_le hκ this hb

/-! ### The annulus bound -/

/-- **Annulus bound.** For `κL ≥ 1`, the ℓ¹ sum of the entries of `annulusDtN κ L - κ • 1` is
`4κE/(1-E)` with `E = e^{-κL}`, hence at most `8 κ e^{-κL}`. This entrywise ℓ¹ norm dominates
the operator, Frobenius and trace norms of the block. -/
theorem norm_annulusDtN_sub_le {κ L : ℝ} (hκ : 0 < κ) (hL : 1 ≤ κ * L) :
    ∑ i, ∑ j, |(annulusDtN κ L - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| ≤
      8 * κ * Real.exp (-κ * L) := by
  set E := Real.exp (-κ * L) with hEdef
  have hE : E ≤ 1 / 2 := by
    have := exp_neg_le_half hL; rwa [hEdef, neg_mul]
  have hE0 : 0 < E := Real.exp_pos _
  have hd : 0 < 1 - E ^ 2 := by nlinarith
  have h2 : Real.exp (-2 * κ * L) = E ^ 2 := exp_neg_two_mul κ L
  have hd0 : κ * (1 + E ^ 2) / (1 - E ^ 2) - κ = 2 * κ * E ^ 2 / (1 - E ^ 2) := by
    field_simp; ring
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), smul_eq_mul, mul_one, mul_zero,
    sub_zero]
  have e00 : annulusDtN κ L 0 0 = κ * (1 + E ^ 2) / (1 - E ^ 2) := by
    show κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)) = _; rw [h2]
  have e11 : annulusDtN κ L 1 1 = κ * (1 + E ^ 2) / (1 - E ^ 2) := by
    show κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)) = _; rw [h2]
  have e01 : annulusDtN κ L 0 1 = -(2 * κ * E) / (1 - E ^ 2) := by
    show -(2 * κ * Real.exp (-κ * L)) / (1 - Real.exp (-2 * κ * L)) = _; rw [h2]
  have e10 : annulusDtN κ L 1 0 = -(2 * κ * E) / (1 - E ^ 2) := by
    show -(2 * κ * Real.exp (-κ * L)) / (1 - Real.exp (-2 * κ * L)) = _; rw [h2]
  rw [e00, e11, e01, e10, hd0, abs_div, abs_div, abs_neg, abs_of_pos hd,
    abs_of_pos (by positivity : 0 < 2 * κ * E ^ 2), abs_of_pos (by positivity : 0 < 2 * κ * E)]
  rw [show 2 * κ * E ^ 2 / (1 - E ^ 2) + 2 * κ * E / (1 - E ^ 2) +
      (2 * κ * E / (1 - E ^ 2) + 2 * κ * E ^ 2 / (1 - E ^ 2)) =
      (4 * κ * E * (1 + E)) / (1 - E ^ 2) by ring, div_le_iff₀ hd]
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hκ.le hE0.le) (show 0 ≤ 1 + E by linarith))
    (show 0 ≤ 1 - 2 * E by linarith)]

theorem abs_entry_le_sum (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    |M i j| ≤ ∑ i, ∑ j, |M i j| :=
  calc |M i j| ≤ ∑ j, |M i j| :=
        Finset.single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, |M i j| :=
        Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- **Half-cylinder limit.** `annulusDtN κ L → κ • 1` (two decoupled half-cylinders). -/
theorem tendsto_annulusDtN {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun L => annulusDtN κ L) atTop (𝓝 (κ • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hlim : Tendsto (fun L => 8 * κ * Real.exp (-κ * L)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
    simpa [Function.comp_def, neg_mul] using h.const_mul (8 * κ)
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 / κ)] with L hL
  have : 1 ≤ κ * L := by rw [div_le_iff₀ hκ] at hL; linarith
  have h := (abs_entry_le_sum (annulusDtN κ L - κ • 1) i j).trans
    (norm_annulusDtN_sub_le hκ this)
  simpa [Real.norm_eq_abs] using h

/-! ### NS modes and the sum over modes -/

/-- `κ_ν = √((ν + ½)² + λ)` for the NS mode indexed by `ν ∈ ℤ` (angular frequency `ν + ½`);
`λ` is the flat-Laplacian spectral parameter (`λ = 4μ` for `S + μ`). -/
def nsKappa (ν : ℤ) (lam : ℝ) : ℝ := Real.sqrt (((ν : ℝ) + 1 / 2) ^ 2 + lam)

theorem half_le_abs_int_add_half (ν : ℤ) : 1 / 2 ≤ |(ν : ℝ) + 1 / 2| := by
  rcases le_or_gt 0 ν with h | h
  · have : (0 : ℝ) ≤ ν := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]; linarith
  · have : (ν : ℝ) ≤ -1 := by exact_mod_cast (show ν ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]; linarith

theorem abs_le_nsKappa (ν : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) :
    |(ν : ℝ) + 1 / 2| ≤ nsKappa ν lam := by
  rw [nsKappa, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

theorem nsKappa_pos (ν : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) : 0 < nsKappa ν lam :=
  lt_of_lt_of_le (by norm_num) ((half_le_abs_int_add_half ν).trans (abs_le_nsKappa ν hlam))

theorem half_le_nsKappa (ν : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) : 1 / 2 ≤ nsKappa ν lam :=
  (half_le_abs_int_add_half ν).trans (abs_le_nsKappa ν hlam)

theorem sqrt_le_nsKappa (ν : ℤ) (lam : ℝ) : Real.sqrt lam ≤ nsKappa ν lam :=
  Real.sqrt_le_sqrt (by nlinarith)

theorem nsKappa_le (ν : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) :
    nsKappa ν lam ≤ |(ν : ℝ) + 1 / 2| + Real.sqrt lam := by
  rw [nsKappa, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_abs ((ν : ℝ) + 1 / 2), Real.sq_sqrt hlam, abs_nonneg ((ν : ℝ) + 1 / 2),
    Real.sqrt_nonneg lam]

theorem nsKappa_neg_succ (n : ℕ) (lam : ℝ) :
    nsKappa (-((n : ℤ) + 1)) lam = nsKappa (n : ℤ) lam := by
  unfold nsKappa; congr 1; push_cast; ring

theorem abs_natCast_add_half (n : ℕ) : |((n : ℤ) : ℝ) + 1 / 2| = (n : ℝ) + 1 / 2 := by
  rw [abs_of_pos (by positivity)]; push_cast; ring

/-- `κ ↦ κ e^{-κL}` is decreasing on `κ ≥ 1/L`. -/
theorem mul_exp_neg_le_of_le {m κ L : ℝ} (hm : 0 < m) (hmL : 1 ≤ m * L) (hmk : m ≤ κ) :
    κ * Real.exp (-κ * L) ≤ m * Real.exp (-m * L) := by
  have hdiv : (κ - m) / m ≤ (κ - m) * L := by
    rw [div_le_iff₀ hm]; nlinarith
  have h1 : κ ≤ m * Real.exp ((κ - m) * L) := by
    calc κ = m * ((κ - m) / m + 1) := by field_simp; ring
      _ ≤ m * Real.exp ((κ - m) * L) := by
        apply mul_le_mul_of_nonneg_left _ hm.le
        exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr hdiv)
  calc κ * Real.exp (-κ * L) ≤ m * Real.exp ((κ - m) * L) * Real.exp (-κ * L) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = m * Real.exp (-m * L) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- Bounding a nonnegative series over `ℤ` by geometric majorants on both halves. -/
theorem int_tsum_le_of_geometric {f : ℤ → ℝ} (h0 : ∀ ν, 0 ≤ f ν) {c : ℝ}
    (hpos : ∀ n : ℕ, f n ≤ c * Real.exp (-1) ^ n)
    (hneg : ∀ n : ℕ, f (-((n : ℤ) + 1)) ≤ c * Real.exp (-1) ^ n) :
    Summable f ∧ ∑' ν, f ν ≤ 4 * c := by
  set q := Real.exp (-1)
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq : q ≤ 1 / 2 := exp_neg_one_le_half
  have hgeo : Summable (fun n : ℕ => c * q ^ n) :=
    (summable_geometric_of_lt_one hq0 (by linarith)).mul_left c
  have hs1 : Summable (fun n : ℕ => f n) :=
    Summable.of_nonneg_of_le (fun n => h0 _) hpos hgeo
  have hs2 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    Summable.of_nonneg_of_le (fun n => h0 _) hneg hgeo
  have hc : 0 ≤ c := by
    have := (h0 0).trans (hpos 0); simpa using this
  have hsum : ∑' n : ℕ, c * q ^ n ≤ 2 * c := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 (by linarith)]
    have : (1 - q)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith
  refine ⟨Summable.of_nat_of_neg_add_one hs1 hs2, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hs1 hs2]
  have t1 := Summable.tsum_le_tsum hpos hs1 hgeo
  have t2 := Summable.tsum_le_tsum hneg hs2 hgeo
  linarith

/-- Per-mode bound, uniform in `λ`: for `L ≥ 2`, `κ_n e^{-κ_n L} ≤ e^{-L/2} e^{-n}`. -/
theorem nsMode_le (n : ℕ) {L lam : ℝ} (hL : 2 ≤ L) (hlam : 0 ≤ lam) :
    nsKappa n lam * Real.exp (-nsKappa n lam * L) ≤
      Real.exp (-(L / 2)) * Real.exp (-1) ^ n := by
  set m : ℝ := (n : ℝ) + 1 / 2 with hmdef
  have hm : m ≤ nsKappa n lam := by
    have := abs_le_nsKappa (n : ℤ) hlam; rwa [abs_natCast_add_half] at this
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm0 : 0 < m := by rw [hmdef]; positivity
  have hm12 : 1 / 2 ≤ m := by rw [hmdef]; linarith
  have h1 := mul_exp_neg_le_of_le (L := L) hm0
    (by nlinarith [mul_le_mul hm12 hL (by norm_num) hm0.le]) hm
  refine h1.trans ?_
  have hme : m ≤ Real.exp n := by rw [hmdef]; linarith [Real.add_one_le_exp (n : ℝ)]
  have hexp : Real.exp (-m * L) ≤ Real.exp (-(L / 2) - 2 * n) :=
    Real.exp_le_exp.mpr (by rw [hmdef]; nlinarith)
  calc m * Real.exp (-m * L) ≤ Real.exp n * Real.exp (-(L / 2) - 2 * n) :=
        mul_le_mul hme hexp (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-(L / 2)) * Real.exp (-1) ^ n := by
        rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

/-- Per-mode bound with decay in `λ`: for `L ≥ 4`,
`κ_n e^{-κ_n L} ≤ (1 + √λ) e^{-L/4} e^{-√λ L/2} e^{-n}`. -/
theorem nsMode_le_decay (n : ℕ) {L lam : ℝ} (hL : 4 ≤ L) (hlam : 0 ≤ lam) :
    nsKappa n lam * Real.exp (-nsKappa n lam * L) ≤
      (1 + Real.sqrt lam) * Real.exp (-(L / 4)) * Real.exp (-(Real.sqrt lam * L / 2)) *
        Real.exp (-1) ^ n := by
  set m : ℝ := (n : ℝ) + 1 / 2 with hmdef
  set s := Real.sqrt lam
  set κ := nsKappa n lam
  have hm : m ≤ κ := by
    have := abs_le_nsKappa (n : ℤ) hlam; rwa [abs_natCast_add_half] at this
  have hs : s ≤ κ := sqrt_le_nsKappa n lam
  have hκle : κ ≤ m + s := by
    have := nsKappa_le (n : ℤ) hlam; rwa [abs_natCast_add_half] at this
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hme : m ≤ Real.exp n := by rw [hmdef]; linarith [Real.add_one_le_exp (n : ℝ)]
  have hexp : Real.exp (-κ * L) ≤ Real.exp (-(L / 4) - 2 * n) * Real.exp (-(s * L / 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h2 : (m + s) / 2 ≤ κ := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ L by linarith)
    have h4 : 0 ≤ (n : ℝ) * (L - 4) := mul_nonneg hn0 (by linarith)
    rw [hmdef] at h3
    nlinarith
  have hgeo : Real.exp (-1) ^ n = Real.exp (-(n : ℝ)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have hkey : (m + s) * Real.exp (-(L / 4) - 2 * n) ≤
      (1 + s) * Real.exp (-(L / 4)) * Real.exp (-(n : ℝ)) := by
    have e : Real.exp (-(L / 4) - 2 * n) = Real.exp (-(L / 4)) * Real.exp (-(n : ℝ)) *
        Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have hen : Real.exp (n : ℝ) * Real.exp (-(n : ℝ)) = 1 := by rw [← Real.exp_add]; simp
    have hen1 : Real.exp (-(n : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hA := Real.exp_pos (-(L / 4))
    have hB := Real.exp_pos (-(n : ℝ))
    rw [e]
    have h1 : m * Real.exp (-(n : ℝ)) ≤ 1 := by nlinarith
    have h2 : s * Real.exp (-(n : ℝ)) ≤ s := mul_le_of_le_one_right hs0 hen1
    have hAB := mul_pos hA hB
    nlinarith [mul_le_mul_of_nonneg_left h1 hAB.le, mul_le_mul_of_nonneg_left h2 hAB.le]
  calc κ * Real.exp (-κ * L)
      ≤ (m + s) * (Real.exp (-(L / 4) - 2 * n) * Real.exp (-(s * L / 2))) :=
        mul_le_mul hκle hexp (Real.exp_pos _).le (by positivity)
    _ = (m + s) * Real.exp (-(L / 4) - 2 * n) * Real.exp (-(s * L / 2)) := by ring
    _ ≤ (1 + s) * Real.exp (-(L / 4)) * Real.exp (-(n : ℝ)) * Real.exp (-(s * L / 2)) :=
        mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
    _ = _ := by rw [hgeo]; ring

/-- The mode function `ν ↦ κ_ν e^{-κ_ν L}`. -/
def nsModeTerm (L lam : ℝ) (ν : ℤ) : ℝ := nsKappa ν lam * Real.exp (-nsKappa ν lam * L)

theorem nsModeTerm_nonneg (L : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (ν : ℤ) :
    0 ≤ nsModeTerm L lam ν :=
  mul_nonneg (nsKappa_pos ν hlam).le (Real.exp_pos _).le

/-- **Sum over NS modes, uniform in `λ ≥ 0`.** For `L ≥ 2`,
`Σ_{ν ∈ ½+ℤ} κ_ν e^{-κ_ν L} ≤ 4 e^{-L/2}`. -/
theorem nsMode_sum_le {L : ℝ} (hL : 2 ≤ L) {lam : ℝ} (hlam : 0 ≤ lam) :
    Summable (nsModeTerm L lam) ∧ ∑' ν, nsModeTerm L lam ν ≤ 4 * Real.exp (-(L / 2)) :=
  int_tsum_le_of_geometric (nsModeTerm_nonneg L hlam) (fun n => nsMode_le n hL hlam)
    (fun n => by
      simp only [nsModeTerm]
      rw [nsKappa_neg_succ]; exact nsMode_le n hL hlam)

/-- **Sum over NS modes with decay in `λ`.** For `L ≥ 4`,
`Σ_ν κ_ν e^{-κ_ν L} ≤ 4 (1 + √λ) e^{-L/4} e^{-√λ L/2}`, which is integrable in `λ ∈ [0, ∞)`. -/
theorem nsMode_sum_le_decay {L : ℝ} (hL : 4 ≤ L) {lam : ℝ} (hlam : 0 ≤ lam) :
    Summable (nsModeTerm L lam) ∧ ∑' ν, nsModeTerm L lam ν ≤
      4 * ((1 + Real.sqrt lam) * Real.exp (-(L / 4)) * Real.exp (-(Real.sqrt lam * L / 2))) :=
  int_tsum_le_of_geometric (nsModeTerm_nonneg L hlam) (fun n => nsMode_le_decay n hL hlam)
    (fun n => by
      simp only [nsModeTerm]
      rw [nsKappa_neg_succ]; exact nsMode_le_decay n hL hlam)

/-- ℓ¹ entry norm of the annulus error in mode `ν`. -/
def nsAnnulusError (L lam : ℝ) (ν : ℤ) : ℝ :=
  ∑ i, ∑ j, |(annulusDtN (nsKappa ν lam) L -
    nsKappa ν lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j|

/-- **Summed annulus error.** For `L ≥ 2` and `λ ≥ 0`,
`Σ_ν ‖N_ann,ν(L) - κ_ν I‖₁ ≤ 32 e^{-L/2}`. -/
theorem nsAnnulus_sum_le {L : ℝ} (hL : 2 ≤ L) {lam : ℝ} (hlam : 0 ≤ lam) :
    Summable (nsAnnulusError L lam) ∧ ∑' ν, nsAnnulusError L lam ν ≤ 32 * Real.exp (-(L / 2)) := by
  obtain ⟨hs, ht⟩ := nsMode_sum_le hL hlam
  have hle : ∀ ν, nsAnnulusError L lam ν ≤ 8 * nsModeTerm L lam ν := by
    intro ν
    have := norm_annulusDtN_sub_le (nsKappa_pos ν hlam)
      (L := L) (by nlinarith [half_le_nsKappa ν hlam])
    simp only [nsAnnulusError, nsModeTerm]; linarith
  have h0 : ∀ ν, 0 ≤ nsAnnulusError L lam ν := fun ν =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs' : Summable (nsAnnulusError L lam) :=
    Summable.of_nonneg_of_le h0 hle (hs.mul_left 8)
  refine ⟨hs', ?_⟩
  calc ∑' ν, nsAnnulusError L lam ν ≤ ∑' ν, 8 * nsModeTerm L lam ν :=
        Summable.tsum_le_tsum hle hs' (hs.mul_left 8)
    _ = 8 * ∑' ν, nsModeTerm L lam ν := tsum_mul_left
    _ ≤ 32 * Real.exp (-(L / 2)) := by linarith

/-- **Summed cap error.** For caps of length `L/2` with nonnegative cap coefficients `b ν`
(Lichnerowicz positivity, as a hypothesis), `L ≥ 2`, `λ ≥ 0`:
`Σ_ν |N_cap,ν(L/2) - κ_ν| ≤ 16 e^{-L/2}`. -/
theorem nsCap_sum_le {L : ℝ} (hL : 2 ≤ L) {lam : ℝ} (hlam : 0 ≤ lam) (b : ℤ → ℝ)
    (hb : ∀ ν, 0 ≤ b ν) :
    Summable (fun ν => |capDtN (nsKappa ν lam) (L / 2) (b ν) - nsKappa ν lam|) ∧
      ∑' ν, |capDtN (nsKappa ν lam) (L / 2) (b ν) - nsKappa ν lam| ≤
        16 * Real.exp (-(L / 2)) := by
  obtain ⟨hs, ht⟩ := nsMode_sum_le hL hlam
  have hle : ∀ ν, |capDtN (nsKappa ν lam) (L / 2) (b ν) - nsKappa ν lam| ≤
      4 * nsModeTerm L lam ν := by
    intro ν
    have := abs_capDtN_sub_le (nsKappa_pos ν hlam) (T := L / 2)
      (by nlinarith [half_le_nsKappa ν hlam]) (hb ν)
    simp only [nsModeTerm]
    rw [show -2 * nsKappa ν lam * (L / 2) = -nsKappa ν lam * L by ring] at this
    linarith
  have hs' : Summable (fun ν => |capDtN (nsKappa ν lam) (L / 2) (b ν) - nsKappa ν lam|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle (hs.mul_left 4)
  refine ⟨hs', ?_⟩
  calc _ ≤ ∑' ν, 4 * nsModeTerm L lam ν := Summable.tsum_le_tsum hle hs' (hs.mul_left 4)
    _ = 4 * ∑' ν, nsModeTerm L lam ν := tsum_mul_left
    _ ≤ 16 * Real.exp (-(L / 2)) := by linarith

/-! ### Scalar modes: the `ν = 0` block -/

/-- The scalar `ν = 0`, `λ = 0` block of the cylinder of length `L`: `(1/L) [[1,-1],[-1,1]]`. -/
def zeroModeDtN (L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / L) • !![1, -1; -1, 1]

/-- It is rank one: `(1/L) v vᵀ` with `v = (1, -1)`. -/
theorem zeroModeDtN_eq_vecMulVec (L : ℝ) :
    zeroModeDtN L = (1 / L) • Matrix.vecMulVec ![1, -1] ![1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zeroModeDtN, Matrix.vecMulVec]

/-- **Scalar zero mode from the ODE.** For `u'' = 0` on `[0, L]`, `zeroModeDtN L` maps
`(u 0, u L)` to the outward normal derivatives `(-u' 0, u' L)`. -/
theorem zeroModeDtN_mulVec_of_ode {L : ℝ} (hL : 0 < L) {u u' : ℝ → ℝ}
    (hu : ∀ t ∈ Icc 0 L, HasDerivAt u (u' t) t)
    (hu' : ∀ t ∈ Icc 0 L, HasDerivAt u' 0 t) :
    zeroModeDtN L *ᵥ ![u 0, u L] = ![-u' 0, u' L] := by
  have hc' := constant_of_has_deriv_right_zero
    (fun t ht => (hu' t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu' t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  have hg : ∀ t ∈ Icc 0 L, HasDerivAt (fun s => u s - u' 0 * s) 0 t := by
    intro t ht
    have := (hu t ht).sub ((hasDerivAt_id t).const_mul (u' 0))
    convert this using 1
    rw [hc' t ht]; simp
  have hgc := constant_of_has_deriv_right_zero
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  have huL : u L = u 0 + u' 0 * L := by
    have := hgc L ⟨hL.le, le_rfl⟩; simp only [mul_zero, sub_zero] at this; linarith
  have hu'L : u' L = u' 0 := hc' L ⟨hL.le, le_rfl⟩
  rw [mulVec_fin_two]
  ext i
  fin_cases i
  · show 1 / L * 1 * u 0 + 1 / L * (-1) * u L = -u' 0
    rw [huL]; field_simp; ring
  · show 1 / L * (-1) * u 0 + 1 / L * 1 * u L = u' L
    rw [huL, hu'L]; field_simp; ring

/-- For `λ > 0` the scalar `ν = 0` mode has `κ = √λ > 0` and is covered by `annulusDtN`; its
`λ → 0` limit is the rank-one block (pointwise in the entries). -/
theorem tendsto_annulusDtN_zeroMode {L : ℝ} (hL : 0 < L) :
    Tendsto (fun κ => annulusDtN κ L) (𝓝[>] 0) (𝓝 (zeroModeDtN L)) := by
  -- slope of `f κ = 1 - e^{-2κL}` at `0` is `2L`
  have hf : HasDerivAt (fun κ : ℝ => 1 - Real.exp (-2 * κ * L)) (2 * L) 0 := by
    have hl : HasDerivAt (fun κ : ℝ => -2 * κ * L) (-2 * L) 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * L))
    have := ((Real.hasDerivAt_exp _).comp 0 hl).const_sub 1
    convert this using 1; simp
  have hg := hf.tendsto_slope_zero_right
  simp only [zero_add, mul_zero, zero_mul, Real.exp_zero, sub_self, sub_zero,
    smul_eq_mul] at hg
  have hc : ∀ c : ℝ, Tendsto (fun κ : ℝ => Real.exp (c * κ)) (𝓝[>] 0) (𝓝 1) := by
    intro c
    have : Continuous (fun κ : ℝ => Real.exp (c * κ)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2L : (2 * L) ≠ 0 := by positivity
  have hdiag : Tendsto (fun κ => κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)))
      (𝓝[>] 0) (𝓝 (1 / L)) := by
    have h := ((hc (-2 * L)).const_add 1).div hg h2L
    have e : (1 + 1) / (2 * L) = 1 / L := by field_simp; ring
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
    simp only [Pi.div_apply]
    rw [show -2 * L * κ = -2 * κ * L by ring]
    field_simp
  have hoff : Tendsto (fun κ => -(2 * κ * Real.exp (-κ * L)) / (1 - Real.exp (-2 * κ * L)))
      (𝓝[>] 0) (𝓝 (-1 / L)) := by
    have h := ((hc (-L)).const_mul (-2)).div hg h2L
    have e : -2 * 1 / (2 * L) = -1 / L := by field_simp
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
    simp only [Pi.div_apply]
    rw [show -L * κ = -κ * L by ring]
    field_simp
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  fin_cases i <;> fin_cases j
  · convert hdiag using 2; simp [zeroModeDtN]
  · convert hoff using 2; simp [zeroModeDtN, neg_div]
  · convert hoff using 2; simp [zeroModeDtN, neg_div]
  · convert hdiag using 2; simp [zeroModeDtN]

end ArithCoh.Jorgenson.Gluing
