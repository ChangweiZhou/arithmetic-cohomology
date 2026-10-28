import RequestProject.Deligne.GeneralVar2
import RequestProject.Deligne.P1Var2
import RequestProject.Deligne.LineScale

/-!
# (7.5.1) with normalized divisor steps (D3d-4)

D4e-1's `var2OfSerreData` (hence `var2OfP1Transfer`, `wVar2General`), D4c-4's `wVar2` and D4c-1's
`p1Var2Gen` are assembled by `var2Lines` from two divisor steps. D3d-3b shows that a divisor
step built on a model of `M(−D)` with `n` columns is canonical only after the normalization
`(−1)^{n·deg D}` (`divisorDetOfModels_canon`). Here:

* `var2OfSerreDataN`: (7.5.1) built from the two normalized steps;
  **`var2OfSerreDataN_eq`**: it is `(−1)^{(a+b)·deg D} · var2OfSerreData`, where `a`, `b` are the
  window sizes of the models of `𝒪` and `ω ⊗ L^{-1}`;
* **`wVar2N_eq`**: on the Weierstrass family the sign is trivial: `wVar2N = wVar2` (windows `1`
  and `3m`, or `1` and `1` for `m = 0`, with `deg D = 3m`);
* **`p1Var2GenN_eq`**: on `ℙ¹_R`, for `𝒪(d·[0])`, the sign is trivial too (windows `0` and `d + 1`).
-/

noncomputable section

open TensorProduct Module Polynomial

universe u

namespace ArithCoh.Deligne

open ArithCoh.UniversalWeierstrass ArithCoh.P1Cech ArithCoh.P1

section General

variable {R : Type u} [CommRing R] [Nontrivial R]
  (SL SO : SerreData R) {A0 : Type u} [CommRing A0] [Algebra R A0] (D : EffDiv R A0)
  [Module A0 SL.M0] [IsScalarTower R A0 SL.M0] [Module A0 SO.N0] [IsScalarTower R A0 SO.N0]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SL.M0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SL.M0)]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0)]

/-- **(7.5.1) for a general two-chart curve, with normalized divisor steps**: D4e-1's
`var2OfSerreData` with each step `divisorDetOfModels` multiplied by `(−1)^{n·deg D}`, `n` the
window of the sub-bundle's model (D3d-3b's canonical normalization). -/
def var2OfSerreDataN
    (τ0 : (SO.M0 × SO.M1) ≃ₗ[R] (twist0 (R := R) D (M0 := SL.M0) × SL.M1))
    (τ1 : SO.M01 ≃ₗ[R] SL.M01)
    (hτ : τ1.toLinearMap ∘ₗ cech2 SO.r0 SO.r1 =
      cechTw (R := R) D SL.r0 SL.r1 ∘ₗ τ0.toLinearMap)
    (σ0 : (SL.N0 × SL.N1) ≃ₗ[R] (twist0 (R := R) D (M0 := SO.N0) × SO.N1))
    (σ1 : SL.N01 ≃ₗ[R] SO.N01)
    (hσ : σ1.toLinearMap ∘ₗ cech2 SL.s0 SL.s1 =
      cechTw (R := R) D SO.s0 SO.s1 ∘ₗ σ0.toLinearMap)
    {a b : ℕ} (bO : Basis (Fin a) R SO.P1) (bL : Basis (Fin b) R SL.Q1)
    (hL : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SL.M0) D.deg)
    (hω : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0) D.deg) :
    (detCx (R := R) SO.P0 SO.P1 SO.p0 SO.p1 →ₗ[R] detCx (R := R) SL.P0 SL.P1 SL.p0 SL.p1) ⊗[R]
        (detCx (R := R) SO.P0 SO.P1 SO.p0 SO.p1 →ₗ[R] detCx (R := R) SL.P0 SL.P1 SL.p0 SL.p1)
      ≃ₗ[R] (D.pairing SO.N0 →ₗ[R] D.pairing SL.M0) :=
  haveI := invertible_of_hasRank_one (hasRank_det _ SO.hP0)
  haveI := invertible_of_hasRank_one (hasRank_det _ SO.hP1)
  haveI := invertible_of_hasRank_one (hasRank_det _ SL.hQ0)
  haveI := invertible_of_hasRank_one (hasRank_det _ SL.hQ1)
  haveI : Module.Invertible R (detCx (R := R) SO.P0 SO.P1 SO.p0 SO.p1) := invertible_hom _ _
  haveI : Module.Invertible R (detCx (R := R) SL.Q0 SL.Q1 SL.q0 SL.q1) := invertible_hom _ _
  haveI : Module.Invertible R (D.pairing SO.N0) := normLine_invertible D.rank hω
  var2LinesN (LO := detCx (R := R) SO.P0 SO.P1 SO.p0 SO.p1)
    (LL := detCx (R := R) SL.P0 SL.P1 SL.p0 SL.p1)
    (Lw := detCx (R := R) SO.Q0 SO.Q1 SO.q0 SO.q1)
    (LwL := detCx (R := R) SL.Q0 SL.Q1 SL.q0 SL.q1)
    (X := ⋀[R]^D.deg (A0 ⧸ Ideal.span {D.f}))
    (NL := D.pairing SL.M0) (Nω := D.pairing SO.N0)
    (divisorDetOfModels D SL.r0 SL.r1 bO (SO.model.comp (isQIso_of_iso τ0 τ1 hτ)) SL.model
      SL.hP0 SL.hP1 SO.hP0 SO.hP1 hL)
    (divisorDetOfModels D SO.s0 SO.s1 bL (SL.modelQ.comp (isQIso_of_iso σ0 σ1 hσ)) SO.modelQ
      SO.hQ0 SO.hQ1 SL.hQ0 SL.hQ1 hω)
    SL.det SO.det ((-1 : Rˣ) ^ (a * D.deg)) ((-1 : Rˣ) ^ (b * D.deg))

/-- **The sign of D4e-1's (7.5.1)**: `var2OfSerreDataN = (−1)^{(a+b)·deg D} · var2OfSerreData`
(as equivalences). -/
theorem var2OfSerreDataN_eq
    (τ0 : (SO.M0 × SO.M1) ≃ₗ[R] (twist0 (R := R) D (M0 := SL.M0) × SL.M1))
    (τ1 : SO.M01 ≃ₗ[R] SL.M01)
    (hτ : τ1.toLinearMap ∘ₗ cech2 SO.r0 SO.r1 =
      cechTw (R := R) D SL.r0 SL.r1 ∘ₗ τ0.toLinearMap)
    (σ0 : (SL.N0 × SL.N1) ≃ₗ[R] (twist0 (R := R) D (M0 := SO.N0) × SO.N1))
    (σ1 : SL.N01 ≃ₗ[R] SO.N01)
    (hσ : σ1.toLinearMap ∘ₗ cech2 SL.s0 SL.s1 =
      cechTw (R := R) D SO.s0 SO.s1 ∘ₗ σ0.toLinearMap)
    {a b : ℕ} (bO : Basis (Fin a) R SO.P1) (bL : Basis (Fin b) R SL.Q1)
    (hL : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SL.M0) D.deg)
    (hω : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] SO.N0) D.deg) :
    var2OfSerreDataN SL SO D τ0 τ1 hτ σ0 σ1 hσ bO bL hL hω =
      (var2OfSerreData SL SO D τ0 τ1 hτ σ0 σ1 hσ bO bL hL hω).trans
        (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ ((a + b) * D.deg))) := by
  haveI := invertible_of_hasRank_one (hasRank_det _ SO.hP0)
  haveI := invertible_of_hasRank_one (hasRank_det _ SO.hP1)
  haveI := invertible_of_hasRank_one (hasRank_det _ SL.hQ0)
  haveI := invertible_of_hasRank_one (hasRank_det _ SL.hQ1)
  haveI : Module.Invertible R (detCx (R := R) SO.P0 SO.P1 SO.p0 SO.p1) := invertible_hom _ _
  haveI : Module.Invertible R (detCx (R := R) SL.Q0 SL.Q1 SL.q0 SL.q1) := invertible_hom _ _
  haveI : Module.Invertible R (D.pairing SO.N0) := normLine_invertible D.rank hω
  unfold var2OfSerreDataN var2OfSerreData
  exact var2LinesN_eq_trans _ _ _ _ _ _ _ (neg_one_units_ratio' a b D.deg)

end General

/-! ### Weierstrass: the sign is trivial -/

section Weierstrass

variable {k : Type} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (m : ℕ)

/-- The number of columns of `q1B W m`. -/
lemma q1B_card : h1rank (-(m : ℤ) - 2) + (h1rank (-((m : ℤ) - 1) - 2) + h1rank (-((m : ℤ) - 2) - 2)) =
    if m = 0 then 1 else 3 * m := by
  unfold h1rank; split_ifs <;> omega

/-- **D4c-4's Weierstrass (7.5.1) with normalized steps.** -/
def wVar2N :
    (lamO W →ₗ[k] lamL W m) ⊗[k] (lamO W →ₗ[k] lamL W m) ≃ₗ[k]
      ((zDiv W m).pairing (YRing W) →ₗ[k] (zDiv W m).pairing (YRing W)) :=
  var2LinesN (LO := lamO W) (LL := lamL W m) (Lw := lamO W) (LwL := lamωL W m)
    (X := ⋀[k]^(zDiv W m).deg (YRing W ⧸ Ideal.span {(zDiv W m).f}))
    (NL := (zDiv W m).pairing (YRing W)) (Nω := (zDiv W m).pairing (YRing W))
    (wDivL W m) (wDivω W m) (wTwistSerreDet W (m : ℤ)) (SerreData.weierstrassData W).det
    ((-1 : kˣ) ^ (1 * (3 * m)))
    ((-1 : kˣ) ^ ((h1rank (-(m : ℤ) - 2) + (h1rank (-((m : ℤ) - 1) - 2) +
      h1rank (-((m : ℤ) - 2) - 2))) * (3 * m)))

/-- **On the Weierstrass family the normalization is trivial**: `wVar2N = wVar2`. -/
theorem wVar2N_eq : wVar2N W m = wVar2 W m := by
  have he : Even ((1 + (h1rank (-(m : ℤ) - 2) + (h1rank (-((m : ℤ) - 1) - 2) +
      h1rank (-((m : ℤ) - 2) - 2)))) * (3 * m)) := by
    rw [q1B_card]
    split_ifs with hm
    · simp [hm]
    · rw [show 1 + 3 * m = 3 * m + 1 by omega, mul_comm]
      exact Nat.even_mul_succ_self _
  unfold wVar2N wVar2
  exact var2LinesN_eq_self _ _ _ _ _ _ (neg_one_units_ratio_one _ _ _ he)

end Weierstrass

/-! ### `ℙ¹_R`: the sign is trivial -/

section P1

variable {R : Type u} [CommRing R] [Nontrivial R]

/-- **D4c-1's (7.5.1) on `ℙ¹_R` with normalized steps** (the window of `p1DivisorDet n m d` is
`h1rank m`). -/
def p1Var2GenN (d : ℕ) (o w m : ℤ) (ho : o = 0) (hw : w = -2) (hm : m = w - d) :
    (p1Det R o →ₗ[R] p1Det R d) ⊗[R] (p1Det R o →ₗ[R] p1Det R d) ≃ₗ[R]
      ((divX R d).pairing R[X] →ₗ[R] (divX R d).pairing R[X]) :=
  var2LinesN (LO := p1Det R o) (LL := p1Det R d) (Lw := p1Det R w) (LwL := p1Det R m)
    (X := ⋀[R]^(divX R d).deg (OD R d)) (NL := (divX R d).pairing R[X])
    (Nω := (divX R d).pairing R[X])
    (p1DivisorDet (R := R) d o d (by omega)) (p1DivisorDet (R := R) w m d hm)
    (p1SerreDetAt (R := R) d m (by omega)) (p1SerreDetAt (R := R) o w (by omega))
    ((-1 : Rˣ) ^ (h1rank o * d)) ((-1 : Rˣ) ^ (h1rank m * d))

/-- **On `ℙ¹_R` the normalization is trivial**: `p1Var2GenN = p1Var2Gen` (windows `0` and
`d + 1`, `deg D = d`). -/
theorem p1Var2GenN_eq (d : ℕ) (o w m : ℤ) (ho : o = 0) (hw : w = -2) (hm : m = w - d) :
    p1Var2GenN (R := R) d o w m ho hw hm = p1Var2Gen (R := R) d o w m ho hw hm := by
  have he : Even ((h1rank o + h1rank m) * d) := by
    have h0 : h1rank o = 0 := by unfold h1rank; omega
    have h1 : h1rank m = d + 1 := by unfold h1rank; omega
    rw [h0, h1, zero_add, mul_comm]
    exact Nat.even_mul_succ_self _
  unfold p1Var2GenN p1Var2Gen
  exact var2LinesN_eq_self _ _ _ _ _ _ (neg_one_units_ratio_one _ _ _ he)

end P1

end ArithCoh.Deligne
