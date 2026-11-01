import RequestProject.Faltings.Theorem5Positivity

/-!
# Faltings 1984, Theorem 5: the effectivity and bigness inputs

This module supplies the two geometric inputs that the deduction skeleton in
`Theorem5Positivity.lean` needs, factoring each into a *proved* formal part
and an explicit *named* geometric/analytic input.

1. **`hRREff`** (the Corollary to Theorem 3, p. 407): from the Riemann–Roch
   identity, `χ(n•L) = (n²/2)(L,L) − (n/2)(L,ω) + χ(𝒪)` grows without bound
   when `(L,L) > 0`. The quadratic formula (`chi_nsmul_formula`) is derived
   from the branch's proved expansion `rrQuadratic_translate_nsmul`
   (`RRToHodgeNsmul.lean`); the unboundedness (`chi_eventually_large`, via
   `quad_growth`) is proved here. The RR identity itself is Theorem 3,
   whose `hreach` is discharged on the branch by `reachable_of_inputs`
   (`Calculus/ArithmeticRiemannRoch_Reachability.lean`, giving
   `arithmetic_riemann_roch_of_inputs`).

   The step from "χ large" to "some positive multiple carries an effective
   Arakelov divisor with the same intersection numbers" is the Minkowski
   lattice-point argument, packaged as the named input `MinkowskiStep`:
   Theorem 1's metric on `det RΓ` turns χ-growth into covolume decay of the
   lattice `H⁰(X, nL)`; Theorem 2's volume bound (`FaltingsTheorem2`,
   `Calculus/VolumeBound.lean`) controls the unit ball; Minkowski's theorem
   produces a section of small norm whose divisor is Arakelov-effective and
   linearly equivalent to `nL`. Linear-equivalence invariance of the
   Arakelov pairing gives the intersection-number form used here. The
   lattice geometry, the metric identification, and the volume bound are
   not on the branch, so this step stays named.

2. **`CanonicalBigness`**: factored into Kodaira's lemma for big divisors
   (`m • ω = A + E'` with `A` relatively ample and `E'` effective), the
   uniform slope bound for relatively ample divisors
   (`(A,E) ≥ c'·(E,F)` for effective `E`), and nonnegativity of effective
   intersections — packaged as the named input `BignessGeometricInput`
   (no Kodaira-type lemma is on the branch). `canonicalBigness_of_input`
   (the Kodaira computation) is proved.

3. `theorem5a_strict_of_geometric_inputs`: strict positivity `(ω,ω) > 0`
   from exactly these named inputs (plus the 5b bound `hEffBound`, whose
   own inputs — Hodge negativity, adjunction, fibre nonnegativity — belong
   to the other lanes).
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

/-! ## 1. The Riemann–Roch side: quadratic growth of χ -/

/-- Abstract Riemann–Roch data over an `AdditiveIntersection`: an Euler
    characteristic satisfying the RR identity
    `χ(d) = rrQuadratic I ω χ(𝒪) d` (the exact quadratic expression on the
    right-hand side of Faltings's arithmetic Riemann–Roch, Theorem 3,
    `RRVariation.lean`). On the branch the identity is Theorem 3:
    `arithmetic_riemann_roch_of_inputs` proves it for every divisor, with
    `hreach` discharged by `reachable_of_inputs`. -/
structure RRChiData (I : AdditiveIntersection D) (omega : D) where
  chi : D → ℝ
  chiO : ℝ
  rr : ∀ d : D, chi d = rrQuadratic I omega chiO d

/-- Quadratic growth of χ along multiples, from the branch's proved
    expansion `rrQuadratic_translate_nsmul`:
    `χ(n•d) = (n²/2)(d,d) − (n/2)(d,ω) + χ(𝒪)`. -/
theorem chi_nsmul_formula (I : AdditiveIntersection D) (omega : D)
    (C : RRChiData I omega) (d : D) (n : ℕ) :
    C.chi (n • d)
      = ((n : ℝ) ^ 2 / 2) * I.pair d d - ((n : ℝ) / 2) * I.pair d omega
        + C.chiO := by
  have h := rrQuadratic_translate_nsmul I omega 0 d C.chiO n
  rw [zero_add, I.zero_left, rrQuadratic_zero] at h
  rw [C.rr, h]
  ring

/-- Real-analysis core: a quadratic `(Bnd²/2)c − (Bnd/2)e + chiO` with
    `c > 0` is unbounded above in `Bnd`. -/
theorem quad_growth (c e chiO B Bnd : ℝ) (hc : 0 < c)
    (h1 : |e| / c + 1 < Bnd)
    (h2 : 2 * (|chiO| + |B| + 1) / c < Bnd) :
    B < (Bnd ^ 2 / 2) * c - (Bnd / 2) * e + chiO := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hBnd : (0 : ℝ) < Bnd := by
    have hnn : (0 : ℝ) ≤ |e| / c := by positivity
    linarith
  have hA : |chiO| + |B| + 1 < Bnd * c / 2 := by
    have h' : 2 * (|chiO| + |B| + 1) / c * (c / 2) < Bnd * (c / 2) :=
      mul_lt_mul_of_pos_right h2 (by linarith)
    have h'' : 2 * (|chiO| + |B| + 1) / c * (c / 2)
        = |chiO| + |B| + 1 := by
      field_simp
    rw [h''] at h'
    linarith
  have hdecomp : (Bnd ^ 2 / 2) * c - (Bnd / 2) * e
      = Bnd * c / 2 * (Bnd - e / c) := by
    field_simp
  have hmono : Bnd * c / 2 * (Bnd - |e| / c)
      ≤ Bnd * c / 2 * (Bnd - e / c) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hle : e / c ≤ |e| / c := by
      rw [div_le_div_iff₀ hc hc]
      exact mul_le_mul_of_nonneg_right (le_abs_self e) hc.le
    linarith
  have hprod : |chiO| + |B| + 1
      < Bnd * c / 2 * (Bnd - |e| / c) := by
    have hP : (0 : ℝ) < Bnd * c / 2 := by positivity
    have h1lt : (1 : ℝ) < Bnd - |e| / c := by linarith
    calc |chiO| + |B| + 1 < Bnd * c / 2 * 1 := by linarith [hA]
      _ ≤ Bnd * c / 2 * (Bnd - |e| / c) :=
          mul_le_mul_of_nonneg_left (by linarith) hP.le
  linarith [hprod, hmono, hdecomp, neg_le_abs chiO, le_abs_self B]

/-- If `(d,d) > 0`, then `χ(n•d)` is unbounded above in `n`.
    This is the proved Riemann–Roch half of the effectivity corollary. -/
theorem chi_eventually_large (I : AdditiveIntersection D) (omega : D)
    (C : RRChiData I omega) (d : D) (hpos : 0 < I.pair d d) (B : ℝ) :
    ∃ n : ℕ, B < C.chi (n • d) := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|I.pair d omega| / I.pair d d + 1)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (|C.chiO| + |B| + 1) / I.pair d d)
  refine ⟨max N₁ N₂ + 1, ?_⟩
  have hN₁' : |I.pair d omega| / I.pair d d + 1
      < ((max N₁ N₂ + 1 : ℕ) : ℝ) := by
    have h1 : |I.pair d omega| / I.pair d d + 1 < (N₁ : ℝ) := by
      exact_mod_cast hN₁
    have h2 : (N₁ : ℝ) ≤ ((max N₁ N₂ + 1 : ℕ) : ℝ) := by
      have hle : N₁ ≤ max N₁ N₂ + 1 :=
        le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
      exact_mod_cast hle
    linarith
  have hN₂' : 2 * (|C.chiO| + |B| + 1) / I.pair d d
      < ((max N₁ N₂ + 1 : ℕ) : ℝ) := by
    have h1 : 2 * (|C.chiO| + |B| + 1) / I.pair d d < (N₂ : ℝ) := by
      exact_mod_cast hN₂
    have h2 : (N₂ : ℝ) ≤ ((max N₁ N₂ + 1 : ℕ) : ℝ) := by
      have hle : N₂ ≤ max N₁ N₂ + 1 :=
        le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
      exact_mod_cast hle
    linarith
  rw [chi_nsmul_formula]
  exact quad_growth _ _ _ _ _ hpos hN₁' hN₂'

/-! ## 2. The Minkowski step (named analytic input) -/

/-- The Minkowski/Theorem-2 step of the effectivity corollary to Theorem 3
    (Faltings 1984, p. 407).

    **Named geometric/analytic input.** What is proved above
    (`chi_eventually_large`, from the RR identity) is that `(L,L) > 0`
    forces `χ(n•L) → +∞`. The remaining step — from large χ to an actual
    effective Arakelov divisor on a positive multiple — is the
    lattice-point argument, which is not on the branch:
    - Theorem 1's metric on `det RΓ` identifies χ-growth with covolume
      decay of the lattice `H⁰(X, nL)`;
    - Theorem 2's volume bound (`FaltingsTheorem2`,
      `Calculus/VolumeBound.lean`) controls the unit ball;
    - Minkowski's lattice-point theorem then produces a section of small
      norm, whose divisor is Arakelov-effective and linearly equivalent to
      `nL`;
    - linear-equivalence invariance of the Arakelov pairing turns linear
      equivalence into the intersection-number identities stated here
      (the form consumed by `theorem5a`).

    The conclusion is stated with a natural-number multiple and matching
    intersection numbers against `omega` and `F`, exactly what the
    Theorem 5(a) argument needs. -/
structure MinkowskiStep (I : AdditiveIntersection D) (chi : D → ℝ)
    (omega F : D) (Effective : D → Prop) where
  step : ∀ L : D, 0 < I.pair L L → 0 < I.pair L F →
    (∀ B : ℝ, ∃ n : ℕ, B < chi (n • L)) →
    ∃ n : ℕ, 0 < n ∧ ∃ E : D, Effective E ∧
      I.pair omega E = (n : ℝ) * I.pair omega L ∧
      I.pair E F = (n : ℝ) * I.pair L F

/-- The `hRREff` hypothesis of `theorem5a`, derived from the RR identity
    plus the Minkowski step. -/
theorem rreff_of_minkowski
    (I : AdditiveIntersection D) (omega F : D) (Effective : D → Prop)
    (C : RRChiData I omega)
    (M : MinkowskiStep I C.chi omega F Effective)
    (L : D) (hLL : 0 < I.pair L L) (hLF : 0 < I.pair L F) :
    ∃ k : ℝ, 0 < k ∧ ∃ E : D, Effective E ∧
      I.pair omega E = k * I.pair omega L ∧
      I.pair E F = k * I.pair L F := by
  have hgrow : ∀ B : ℝ, ∃ n : ℕ, B < C.chi (n • L) :=
    fun B => chi_eventually_large I omega C L hLL B
  obtain ⟨n, hn, E, hE, h1, h2⟩ := M.step L hLL hLF hgrow
  exact ⟨(n : ℝ), by exact_mod_cast hn, E, hE, h1, h2⟩

/-! ## 3. The bigness input (named geometric input) -/

/-- Geometric input for bigness of `ω` (Faltings 1984, Theorem 5(a),
    strict form).

    **Named geometric input**, packaging three facts, none of which is on
    the branch:
    - **Kodaira's lemma for big divisors**: `m • ω = A + E'` with `A`
      relatively ample and `E'` effective. For a semi-stable family of
      genus `g > 1`, `ω_{X/B}` is big (relatively ample over the stable
      locus; this is the projectivity of `M̄_g`, Mumford).
    - **Relative ampleness gives a uniform slope bound**:
      `(A, E) ≥ c'·(E, F)` for every effective `E`
      (Nakai–Moishezon / relative ampleness).
    - **Nonnegativity of effective intersections**:
      `(E₁, E₂) ≥ 0` for effective `E₁, E₂`.

    From these, `canonicalBigness_of_input` (proved below) derives
    `CanonicalBigness` with the uniform constant `c := c'/m`,
    independent of `(ω,ω)` — the independence the strict-positivity
    argument needs (see the `CanonicalBigness` docstring for why the
    numerical 5b constant cannot serve). -/
structure BignessGeometricInput (I : AdditiveIntersection D) (omega F : D)
    (Effective : D → Prop) where
  m : ℕ
  mpos : 0 < m
  A : D
  E' : D
  hE'eff : Effective E'
  hdecomp : m • omega = A + E'
  c' : ℝ
  hc'pos : 0 < c'
  hample : ∀ E : D, Effective E → c' * I.pair E F ≤ I.pair A E
  hpair_nonneg : ∀ E₁ E₂ : D, Effective E₁ → Effective E₂ →
    0 ≤ I.pair E₁ E₂

/-- Kodaira's computation: the geometric bigness input yields
    `CanonicalBigness` with constant `c'/m`. -/
def canonicalBigness_of_input
    (I : AdditiveIntersection D) (omega F : D) (Effective : D → Prop)
    (In : BignessGeometricInput I omega F Effective) :
    CanonicalBigness I omega F Effective := by
  obtain ⟨m, mpos, A, E', hE'eff, hdecomp, c', hc'pos, hample,
    hpair_nonneg⟩ := In
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast mpos
  refine ⟨c' / (m : ℝ), by positivity, fun E hE => ?_⟩
  have hAE : I.pair A E + I.pair E' E = (m : ℝ) * I.pair omega E := by
    have h1 : I.pair (m • omega) E = (m : ℝ) * I.pair omega E :=
      pair_nsmul_left I omega E m
    rw [hdecomp, I.add_left] at h1
    exact h1
  have h1 := hample E hE
  have h2 := hpair_nonneg E' E hE'eff hE
  have h3 : c' * I.pair E F ≤ (m : ℝ) * I.pair omega E := by linarith
  have h4 : c' / (m : ℝ) * I.pair E F ≤ I.pair omega E := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hmR, mul_comm (I.pair omega E)]
    exact h3
  exact h4

/-! ## 4. Strict positivity from the geometric inputs -/

/-- Theorem 5(a), strict form: for `g > 1`, `(ω,ω) > 0`, from exactly the
    named geometric inputs of this module (plus the 5b bound `hEffBound`,
    whose own inputs — Hodge negativity, adjunction, fibre nonnegativity —
    belong to the other lanes).

    This drives `theorem5a_strict` to completion modulo:
    - `RRChiData.rr`: the Theorem 3 RR identity (branch: reachability);
    - `MinkowskiStep`: the Minkowski/Theorem-2 lattice-point step;
    - `BignessGeometricInput`: Kodaira's lemma + relative ampleness. -/
theorem theorem5a_strict_of_geometric_inputs
    (I : AdditiveIntersection D) (omega F : D) (m : ℕ) (hm : 0 < m)
    [SMul ℝ D]
    (hbilin : ∀ (r : ℝ) (x y : D), I.pair x (r • y) = r * I.pair x y)
    (hFF : I.pair F F = 0)
    (homegaF : I.pair omega F = 2 * (m : ℝ))
    (Effective : D → Prop)
    (hEffBound : ∀ E : D, Effective E →
      I.pair omega omega / (4 * (m : ℝ) * ((m : ℝ) + 1)) * I.pair E F
        ≤ I.pair omega E)
    (C : RRChiData I omega)
    (hMink : MinkowskiStep I C.chi omega F Effective)
    (hBigIn : BignessGeometricInput I omega F Effective) :
    0 < I.pair omega omega := by
  have hRREff : ∀ L : D, 0 < I.pair L L → 0 < I.pair L F →
      ∃ k : ℝ, 0 < k ∧ ∃ E : D, Effective E ∧
        I.pair omega E = k * I.pair omega L ∧
        I.pair E F = k * I.pair L F :=
    fun L hLL hLF => rreff_of_minkowski I omega F Effective C hMink L hLL hLF
  have hBig := canonicalBigness_of_input I omega F Effective hBigIn
  exact theorem5a_strict_of_big I omega F m hm hbilin hFF homegaF
    Effective hEffBound hRREff hBig

end ArithCoh.Faltings
