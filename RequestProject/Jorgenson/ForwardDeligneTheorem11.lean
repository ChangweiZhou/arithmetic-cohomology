module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import RequestProject.Jorgenson.ForwardJorgensonGenusLaw

/-!
# Deligne, *Le déterminant de la cohomologie*, §11, with Jorgenson's constant

For a smooth projective curve X over ℂ and a metrized vector bundle E, Deligne
compares the analytic-torsion metric on (det RΓ(X,E))^{12} with the metrics of
6.3 and 10.2 on ⟨ω,ω⟩^{rk E} ⊗ ⟨det E, det E ⊗ ω⁻¹⟩^6 ⊗ IC²(E)^{-12}, through
the Riemann–Roch isomorphism 9.9 (11.1.1). Write Φ(X,E) = log(‖x‖/‖y‖).

§11.2. Φ is independent of the metrics, additive in extensions, and hence a
function on K⁰(X) = Pic(X) × ℤ; additivity forces Φ = a(X) rk + b(X) deg, and
Serre duality (11.1.4) forces b = 0 (`deligne_11_2`).

Theorem 11.4 leaves exp(a(X) rk E). In Jorgenson's normalization (9.1),
12 h_E = -2 r a_J + r h_L + 6 h_M - 12 h_{IC₂}, with h = log of the squared norm:
2Φ = -2 r a_J, i.e. a(X) = -a_J(g) (`deligne_a_eq_neg_jorgenson`). Jorgenson's
Theorem 3.13 gives a_J(g) = (1 - g) a_J(0), so

  a(X) = (g - 1) a_J(0)   (`theorem_11_4_constant`),

i.e. a(X) = c χ(X) with χ = 2 - 2g and c = -a_J(0)/2, confirming Remark 11.5.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Deligne11

/-- §11.2: an additive function on K⁰(X) = Pic(X) × ℤ that is compatible with
Serre duality for line bundles is a multiple of the rank. `Φ d r` is the value on
classes of degree d and rank r (it factors through (deg, rk) by additivity and
metric independence). -/
theorem deligne_11_2 (g : ℕ) (Φ : ℤ → ℤ → ℝ)
    (additive : ∀ d r d' r', Φ (d + d') (r + r') = Φ d r + Φ d' r')
    (serre : ∀ d, Φ d 1 = Φ (2 * g - 2 - d) 1) :
    ∃ a : ℝ, ∀ d r, Φ d r = a * r := by
  -- additivity makes Φ ℤ-bilinear in (d, r): Φ d r = Φ 1 0 * d + Φ 0 1 * r
  have h0 : Φ 0 0 = 0 := by have := additive 0 0 0 0; simp at this; linarith
  have hlin : ∀ d r, Φ d r = Φ 1 0 * d + Φ 0 1 * r := by
    have hd : ∀ n : ℕ, Φ n 0 = Φ 1 0 * n := by
      intro n; induction n with
      | zero => simp [h0]
      | succ n ih =>
        have := additive n 0 1 0
        simp only [add_zero] at this
        push_cast; rw [this, ih]; ring
    have hr : ∀ n : ℕ, Φ 0 n = Φ 0 1 * n := by
      intro n; induction n with
      | zero => simp [h0]
      | succ n ih =>
        have := additive 0 n 0 1
        simp only [add_zero] at this
        push_cast; rw [this, ih]; ring
    have hneg : ∀ d r, Φ (-d) (-r) = -Φ d r := by
      intro d r; have := additive d r (-d) (-r); simp [h0] at this; linarith
    have hd' : ∀ d : ℤ, Φ d 0 = Φ 1 0 * d := by
      intro d; rcases Int.eq_nat_or_neg d with ⟨n, rfl | rfl⟩
      · exact hd n
      · have := hneg n 0; simp only [neg_zero] at this; rw [this, hd]; push_cast; ring
    have hr' : ∀ r : ℤ, Φ 0 r = Φ 0 1 * r := by
      intro r; rcases Int.eq_nat_or_neg r with ⟨n, rfl | rfl⟩
      · exact hr n
      · have := hneg 0 n; simp only [neg_zero] at this; rw [this, hr]; push_cast; ring
    intro d r
    have := additive d 0 0 r
    simp only [add_zero, zero_add] at this
    rw [this, hd', hr']
  refine ⟨Φ 0 1, fun d r => ?_⟩
  -- Serre duality at d = g kills the degree coefficient
  have hs := serre ((g : ℤ))
  rw [hlin (g : ℤ) 1, hlin (2 * (g : ℤ) - 2 - g) 1] at hs
  have hb : Φ 1 0 = 0 := by
    push_cast at hs
    nlinarith [hs]
  rw [hlin, hb]; ring

/-- Normalization: with Deligne's Φ = log(‖x‖/‖y‖) on the 12th powers and
Jorgenson's log-squared-norm form of (9.1), 2Φ = -2 r a_J; so a(X) = -a_J. -/
theorem deligne_a_eq_neg_jorgenson (r : ℕ) (aJ hE rhs Φ : ℝ)
    (jorgenson_9_1 : 12 * hE = -2 * r * aJ + rhs)
    (phi_def : 2 * Φ = 12 * hE - rhs) :
    Φ = -aJ * r := by
  linarith

/-- **Theorem 11.4 with the constant determined.** If Deligne's factor is
exp(a(X) rk E) with a(X) = -a_J(g), and Jorgenson's genus law (Theorem 3.13)
holds, then a(X) = (g - 1) a_J(0) = c·χ(X) with c = -a_J(0)/2. -/
theorem theorem_11_4_constant (aJ : ℕ → ℝ)
    (hdeg : ∀ g, 2 ≤ g → Nonempty (GenusLaw.OneNodeDegeneration aJ g (g - 1)))
    (ha1 : aJ 1 = 0) (g : ℕ) :
    -aJ g = (g - 1 : ℝ) * aJ 0 ∧ -aJ g = -(aJ 0 / 2) * (2 - 2 * g) := by
  have h := GenusLaw.theorem_3_13 aJ hdeg ha1 g
  constructor <;> rw [h] <;> ring

end ArithCoh.Jorgenson.Deligne11
