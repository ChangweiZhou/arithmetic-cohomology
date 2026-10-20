import ActualOriginalThetaDivisionChartMultiple
import ActualOriginalThetaDivisionChartOpenCriterion
import EllipticCurves.Torsion.NsmulLadder

/-! The explicit multiplication-map coordinate for the literal division point.

For the ORIGINAL Weierstrass curve `E/k` (characteristic `0`, arbitrary coefficients, no
short-model hypothesis) and `N = effLevel n`, the original generic `x`-coordinate is

  `xG = Φ_N(x(Qpt)) / ΨSq_N(x(Qpt))`,  with `ΨSq_N(x(Qpt)) ≠ 0`,

where `Φ_N, ΨSq_N ∈ k[X]` are the division polynomials of the original curve.  This is the
coordinate form of step 3 of NORMALIZATION_CHART_CONSTRUCTION.txt: the original x-line enters
the marked division field through the multiplication map, not through `x(Q)`.

Ingredients: the ladder formula `x(n • P) = Φₙ(x)/ΨSqₙ(x)` of `elliptic-curves`
(`nsmul_eq_some_Φ_div_ΨSq`, whose hypothesis is nonvanishing of `ψ₁(P), …, ψₙ(P)`), the identity
`ψₙ(x, y)² = ΨSqₙ(x)` on the curve, and the original-model torsion criterion
`ΨSqₖ(x) = 0 ↔ k • P = 0` (`ActualOriginalThetaDivisionChartOpenCriterion`).  The generic point is
non-torsion because `xG` is transcendental over `k`.  No normality, integrality or chart is
asserted here. -/
noncomputable section
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaDivisionChartXFormula
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open ActualOriginalThetaDivisionChartOpenCriterion
attribute [local instance low] Classical.propDecidable

section General

variable {F : Type*} [Field F] {W : WeierstrassCurve F}

/-- On the curve, `ψₙ(x, y)² = ΨSqₙ(x)`. -/
theorem ψ_evalEval_sq {x y : F} (h : W.toAffine.Equation x y) (n : ℤ) :
    (W.ψ n).evalEval x y ^ 2 = (W.ΨSq n).eval x := by
  have hmk : CoordinateRing.mk W (W.ψ n ^ 2 - C (W.ΨSq n)) = 0 := by
    rw [map_sub, map_pow, CoordinateRing.mk_ψ, CoordinateRing.mk_Ψ_sq, sub_self]
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp hmk
  have he : W.toAffine.polynomial.evalEval x y = 0 := h
  have := congrArg (evalEval x y) hq
  rw [evalEval_mul, he, zero_mul, evalEval_sub, evalEval_pow, evalEval_C, sub_eq_zero] at this
  exact this

/-- **Multiplication-map `x`-coordinate for a point of exact order `> n`** (characteristic `0`,
arbitrary Weierstrass model). -/
theorem nsmul_eq_some_Φ_div_ΨSq_of_charZero [CharZero F] {x y : F}
    (h : W.toAffine.Nonsingular x y) {n : ℕ} (hn : 1 ≤ n)
    (hP : ∀ k : ℕ, 1 ≤ k → k ≤ n → k • (Point.some x y h : W.toAffine.Point) ≠ 0) :
    ∃ (y' : F) (h' : W.toAffine.Nonsingular ((W.Φ n).eval x / (W.ΨSq n).eval x) y'),
      n • (Point.some x y h : W.toAffine.Point) = Point.some _ y' h' := by
  refine nsmul_eq_some_Φ_div_ΨSq (W := W.toAffine) two_ne_zero h hn ?_
  intro k hk hkn
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ k)
  intro h0
  have hsq := ψ_evalEval_sq h.1 (m : ℤ)
  rw [h0, zero_pow two_ne_zero, eq_comm, ← nsmul_eq_zero_iff_ΨSq m h] at hsq
  exact hP m (by omega) (by omega) hsq

/-- The denominator of the multiplication map does not vanish at a point of exact order `> n`. -/
theorem ΨSq_eval_ne_zero_of_charZero [CharZero F] {x y : F}
    (h : W.toAffine.Nonsingular x y) {n : ℕ}
    (hP : n • (Point.some x y h : W.toAffine.Point) ≠ 0) :
    (W.ΨSq n).eval x ≠ 0 :=
  fun h0 => hP ((nsmul_eq_zero_iff_ΨSq n h).mpr h0)

end General

variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

instance charZero_Ω : CharZero (Ω E) :=
  charZero_of_injective_algebraMap (algebraMap k (Ω E)).injective

/-- The original generic point `G ∈ E(Ω)` is not torsion: `xG` is transcendental over `k`. -/
theorem genericPoint_nsmul_ne_zero {m : ℕ} (hm : 1 ≤ m) : m • genericPoint E ≠ 0 := by
  intro h0
  have hΨ := (nsmul_eq_zero_iff_ΨSq m (nonsingular_generic E)).mp h0
  have hmap : ((E⁄(Ω E)).ΨSq (m : ℤ)).eval (xG E) =
      aeval (xG E) (E.ΨSq (m : ℤ)) := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact congrArg (eval (xG E)) (map_ΨSq E (algebraMap k (Ω E)) (m : ℤ))
  rw [hmap] at hΨ
  have hne : E.ΨSq (m : ℤ) ≠ 0 := E.ΨSq_ne_zero (by exact_mod_cast (by omega : m ≠ 0))
  exact transcendental_xG E ⟨_, hne, hΨ⟩

/-- The literal division point is not torsion. -/
theorem Qpt_nsmul_ne_zero {m : ℕ} (hm : 1 ≤ m) : m • Qpt E n ≠ 0 := by
  intro h0
  apply genericPoint_nsmul_ne_zero E hm
  rw [← effLevel_smul_Qpt E (compatible_divSys_of_charZero E) n, smul_comm, h0, nsmul_zero]

/-- Both coordinates of the literal division point, packaged with nonsingularity. -/
theorem Qpt_eq_some : ∃ h : (E⁄(Ω E)).toAffine.Nonsingular (ptX (Qpt E n)) (ptY (Qpt E n)),
    Qpt E n = Affine.Point.some _ _ h :=
  ActualOriginalThetaDivisionChartField.divisionPoint_some E n

/-- **The multiplication-map denominator is nonzero at `x(Qpt)`.** -/
theorem ΨSq_eval_divisionX_ne_zero :
    aeval (ptX (Qpt E n)) (E.ΨSq (effLevel n : ℤ)) ≠ 0 := by
  obtain ⟨h, hQ⟩ := Qpt_eq_some E n
  have hne := ΨSq_eval_ne_zero_of_charZero h (n := effLevel n)
    (by rw [← hQ]; exact Qpt_nsmul_ne_zero E n (Genuine.effLevel_pos n))
  rwa [show (E⁄(Ω E)).ΨSq (effLevel n : ℤ) = (E.ΨSq (effLevel n : ℤ)).map (algebraMap k (Ω E))
    from map_ΨSq E _ _, eval_map, ← aeval_def] at hne

/-- **The original generic `x`-coordinate is `Φ_N(x(Qpt)) / ΨSq_N(x(Qpt))`**, `N = effLevel n`,
with the division polynomials of the ORIGINAL Weierstrass curve. -/
theorem xG_eq_Φ_div_ΨSq :
    xG E = aeval (ptX (Qpt E n)) (E.Φ (effLevel n : ℤ)) /
      aeval (ptX (Qpt E n)) (E.ΨSq (effLevel n : ℤ)) := by
  obtain ⟨h, hQ⟩ := Qpt_eq_some E n
  obtain ⟨y', h', hN⟩ := nsmul_eq_some_Φ_div_ΨSq_of_charZero h (Genuine.effLevel_pos n)
    (fun m hm _ => by rw [← hQ]; exact Qpt_nsmul_ne_zero E n hm)
  rw [← hQ, effLevel_smul_Qpt E (compatible_divSys_of_charZero E)] at hN
  have hx := (Affine.Point.some.inj hN).1
  rw [show (E⁄(Ω E)).ΨSq (effLevel n : ℤ) = (E.ΨSq (effLevel n : ℤ)).map (algebraMap k (Ω E))
      from map_ΨSq E _ _,
    show (E⁄(Ω E)).Φ (effLevel n : ℤ) = (E.Φ (effLevel n : ℤ)).map (algebraMap k (Ω E))
      from map_Φ E _ _, eval_map, eval_map, ← aeval_def, ← aeval_def] at hx
  exact hx

end Iut.SourceFaithful.ActualOriginalThetaDivisionChartXFormula
