import RequestProject.Parshin.PrymOneNodeBosonization.EvaluationMetric
import RequestProject.Parshin.PrymGramMetricAdapter.DeterminantNorm

/-! The limiting insertion argument in Wentworth's addendum, Proposition
3.1 (printed pages 3--4). The spectral determinant of the twisted canonical
bundle and the squared insertion evaluation vanish simultaneously. Dividing
both by the same quadratic parameter before taking limits retains the H¹
zero-mode contribution and cancels the nonzero residue square.

The parameter below is real: a real slice, or a radial parameter |s|, with
the corresponding simultaneous limits supplied. The printed s² formula is
not asserted for arbitrary complex s. The construction of the character
family, Fay's spectral asymptotic, admissible insertion identity, actual
Gram convergence, and spectral Serre duality remain explicit foundations.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ComplexOrder

namespace ArithCoh.Parshin.PrymOneNodeBosonization

open PrymGramMetricAdapter

/-- The cubic remainders displayed in the addendum produce the quadratic
limits. This is a real or radial parameter statement, rather than a claim
about a holomorphic complex square. -/
theorem quadratic_limit_of_cubic_error {X : Type*} {l : Filter X}
    (s f : X → ℝ) (c C : ℝ) (hs : Tendsto s l (𝓝 0))
    (hsne : ∀ᶠ x in l, s x ≠ 0)
    (herror : ∀ᶠ x in l, ‖f x - c * (s x)^2‖ ≤ C * ‖s x‖^3) :
    Tendsto (fun x => f x / (s x)^2) l (𝓝 c) := by
  have he : Tendsto (fun x => f x / (s x)^2 - c) l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun x => C * ‖s x‖)
    · filter_upwards [hsne, herror] with x hn hx
      have hn' : ‖s x‖ ≠ 0 := norm_ne_zero_iff.mpr hn
      have hrewrite : f x / (s x)^2 - c = (f x - c * (s x)^2) / (s x)^2 := by
        field_simp
      rw [hrewrite, norm_div, norm_pow]
      calc
        _ ≤ (C * ‖s x‖^3) / ‖s x‖^2 :=
          div_le_div_of_nonneg_right hx (sq_nonneg _)
        _ = C * ‖s x‖ := by field_simp
    · simpa only [norm_zero, mul_zero] using
        (tendsto_const_nhds (x := C)).mul hs.norm
  simpa only [sub_add_cancel, zero_add] using he.add_const c

/-- Dividing the actual insertion equality by the same quadratic parameter
on both sides. This algebraic equality is valid even at a zero denominator
under Lean's field division convention; the nonzero limiting residue below
provides the cancellation needed for the limiting conclusion. -/
theorem insertion_quadratic_normalization
    (s evaluation twisted twistedInserted gram gramInserted : ℝ)
    (h : 2 * Real.pi * evaluation * (twistedInserted / gramInserted) = twisted / gram) :
    2 * Real.pi * (evaluation / s^2) * (twistedInserted / gramInserted) =
      (twisted / s^2) / gram := by
  calc
    _ = (2 * Real.pi * evaluation * (twistedInserted / gramInserted)) / s^2 := by ring
    _ = (twisted / gram) / s^2 := by rw [h]
    _ = (twisted / s^2) / gram := by ring

/-- The H¹ zero-mode cancellation in Proposition 3.1 is a conclusion of
the off-origin insertion identity and the simultaneous quadratic limits.
The limiting insertion ratio is not an input. No curve, Laplace operator,
or spectral asymptotic is constructed by this conditional limit theorem. -/
theorem zero_mode_insertion_limit {X : Type*} {l : Filter X} [NeBot l]
    (s evaluation twisted twistedInserted gram gramInserted : X → ℝ)
    (residue area canonicalDet insertedDet gram₀ gramInserted₀ : ℝ)
    (hresidue : residue ≠ 0) (hgram : gram₀ ≠ 0) (hgramInserted : gramInserted₀ ≠ 0)
    (hevaluation : Tendsto (fun x => evaluation x / (s x)^2) l (𝓝 (residue^2)))
    (htwisted : Tendsto (fun x => twisted x / (s x)^2) l
      (𝓝 ((4 * Real.pi^2 / area) * residue^2 * canonicalDet)))
    (hinserted : Tendsto twistedInserted l (𝓝 insertedDet))
    (hGram : Tendsto gram l (𝓝 gram₀))
    (hGramInserted : Tendsto gramInserted l (𝓝 gramInserted₀))
    (hinsertion : ∀ᶠ x in l,
      2 * Real.pi * evaluation x * (twistedInserted x / gramInserted x) =
        twisted x / gram x) :
    insertedDet / gramInserted₀ = (2 * Real.pi / area) * canonicalDet / gram₀ := by
  have hleft := ((tendsto_const_nhds (x := 2 * Real.pi)).mul hevaluation).mul
    (hinserted.div hGramInserted hgramInserted)
  have hright := htwisted.div hGram hgram
  have heq : (fun x => (twisted x / (s x)^2) / gram x) =ᶠ[l]
      (fun x => 2 * Real.pi * (evaluation x / (s x)^2) *
        (twistedInserted x / gramInserted x)) := by
    filter_upwards [hinsertion] with x hx
    exact (insertion_quadratic_normalization _ _ _ _ _ _ hx).symm
  have hlimit := tendsto_nhds_unique hleft (hright.congr' heq)
  have hnonzero : (2 * Real.pi) * residue^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (pow_ne_zero _ hresidue)
  apply mul_left_cancel₀ hnonzero
  calc
    _ = ((4 * Real.pi^2 / area) * residue^2 * canonicalDet) / gram₀ := hlimit
    _ = _ := by ring

/-- The printed cubic remainders are sufficient primitive inputs for the
complete limiting insertion ratio. Both quadratic limits are produced by
the real/radial error estimate theorem, before cancellation. -/
theorem zero_mode_insertion_from_cubic_errors {X : Type*} {l : Filter X} [NeBot l]
    (s evaluation twisted twistedInserted gram gramInserted : X → ℝ)
    (residue area canonicalDet insertedDet gram₀ gramInserted₀ Ce Ct : ℝ)
    (hs : Tendsto s l (𝓝 0)) (hsne : ∀ᶠ x in l, s x ≠ 0)
    (hresidue : residue ≠ 0) (hgram : gram₀ ≠ 0) (hgramInserted : gramInserted₀ ≠ 0)
    (hevaluation : ∀ᶠ x in l,
      ‖evaluation x - residue^2 * (s x)^2‖ ≤ Ce * ‖s x‖^3)
    (htwisted : ∀ᶠ x in l,
      ‖twisted x - ((4 * Real.pi^2 / area) * residue^2 * canonicalDet) * (s x)^2‖
        ≤ Ct * ‖s x‖^3)
    (hinserted : Tendsto twistedInserted l (𝓝 insertedDet))
    (hGram : Tendsto gram l (𝓝 gram₀))
    (hGramInserted : Tendsto gramInserted l (𝓝 gramInserted₀))
    (hinsertion : ∀ᶠ x in l,
      2 * Real.pi * evaluation x * (twistedInserted x / gramInserted x) =
        twisted x / gram x) :
    insertedDet / gramInserted₀ = (2 * Real.pi / area) * canonicalDet / gram₀ := by
  exact zero_mode_insertion_limit s evaluation twisted twistedInserted gram gramInserted
    residue area canonicalDet insertedDet gram₀ gramInserted₀ hresidue hgram hgramInserted
    (quadratic_limit_of_cubic_error s evaluation (residue^2) Ce hs hsne hevaluation)
    (quadratic_limit_of_cubic_error s twisted
      ((4 * Real.pi^2 / area) * residue^2 * canonicalDet) Ct hs hsne htwisted)
    hinserted hGram hGramInserted hinsertion

/-- Matrix version: both limiting Gram determinants are obtained from
actual finite Gram matrices and their convergence to positive definite
matrices. Their determinant convergence and nonvanishing are outputs. -/
theorem zero_mode_insertion_matrix_limit {X ι : Type*} {l : Filter X} [NeBot l]
    [Fintype ι] [DecidableEq ι]
    (s evaluation twisted twistedInserted : X → ℝ)
    (G Gq : X → Matrix ι ι ℂ) (G₀ Gq₀ : Matrix ι ι ℂ)
    (residue area canonicalDet insertedDet : ℝ) (hresidue : residue ≠ 0)
    (hG₀ : G₀.PosDef) (hGq₀ : Gq₀.PosDef)
    (hevaluation : Tendsto (fun x => evaluation x / (s x)^2) l (𝓝 (residue^2)))
    (htwisted : Tendsto (fun x => twisted x / (s x)^2) l
      (𝓝 ((4 * Real.pi^2 / area) * residue^2 * canonicalDet)))
    (hinserted : Tendsto twistedInserted l (𝓝 insertedDet))
    (hG : Tendsto G l (𝓝 G₀)) (hGq : Tendsto Gq l (𝓝 Gq₀))
    (hinsertion : ∀ᶠ x in l,
      2 * Real.pi * evaluation x * (twistedInserted x / (Gq x).det.re) =
        twisted x / (G x).det.re) :
    insertedDet / Gq₀.det.re = (2 * Real.pi / area) * canonicalDet / G₀.det.re := by
  apply zero_mode_insertion_limit s evaluation twisted twistedInserted
    (fun x => (G x).det.re) (fun x => (Gq x).det.re)
    residue area canonicalDet insertedDet G₀.det.re Gq₀.det.re hresidue
    (determinantReal_pos hG₀).ne' (determinantReal_pos hGq₀).ne'
    hevaluation htwisted hinserted
  · exact (Complex.continuous_re.tendsto _).comp
      ((continuous_id.matrix_det.tendsto G₀).comp hG)
  · exact (Complex.continuous_re.tendsto _).comp
      ((continuous_id.matrix_det.tendsto Gq₀).comp hGq)
  · exact hinsertion

/-- The common actual basis change multiplies both Gram determinants by
|det U|². Consequently it preserves the limiting insertion identity; the
factor cannot be counted as an additional saving. -/
theorem insertion_ratio_basis_change {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G Gq U : Matrix ι ι ℂ) (area canonicalDet insertedDet : ℝ)
    (h : insertedDet / Gq.det.re = (2 * Real.pi / area) * canonicalDet / G.det.re) :
    insertedDet / (basisCongruence Gq U).det.re =
      (2 * Real.pi / area) * canonicalDet / (basisCongruence G U).det.re := by
  rw [determinantReal_congruence, determinantReal_congruence]
  calc
    _ = (insertedDet / Gq.det.re) / ‖U.det‖^2 := by
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = ((2 * Real.pi / area) * canonicalDet / G.det.re) / ‖U.det‖^2 := by rw [h]
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

/-- A supplied actual basis identification with the normalized period
Gram gives the normalized-period form of Proposition 3.1. Identifying
`canonicalDet` with the scalar Laplace determinant still requires spectral
Serre duality; the expression here does not assert that identification. -/
theorem normalized_period_insertion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G Gq U Y : Matrix ι ι ℂ) (area canonicalDet insertedDet : ℝ)
    (h : insertedDet / Gq.det.re = (2 * Real.pi / area) * canonicalDet / G.det.re)
    (hperiod : basisCongruence G U = Y) :
    insertedDet / (basisCongruence Gq U).det.re =
      2 * Real.pi * (canonicalDet / (area * Y.det.re)) := by
  have hi := insertion_ratio_basis_change G Gq U area canonicalDet insertedDet h
  rw [hperiod] at hi
  rw [hi]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end ArithCoh.Parshin.PrymOneNodeBosonization
