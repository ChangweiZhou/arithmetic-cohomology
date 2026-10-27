import GateAFiniteThetaGeneralPowerCoordinates

/-! SOURCE ONLY. Actual mu_m quotient-coordinate candidates, from the SAME
Tate series. All mu_m elements are retained. This does not assume their image
field is the original native invariant field or claim a model comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaNativeQuotientCoordinates
open TateCurvesTheta
open GateAFiniteThetaCoordinateEvaluation GateAFiniteThetaGeneralPowerCoordinates
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- Quotient parameter for the ACTUAL graphLine=mu_m, not q-root translations. -/
def quotientParameter (T : TateParameter K) (m : ℕ) (hm : 0 < m) : TateParameter K where
  q := T.q^m
  norm_lt_one := by
    simpa only [Units.val_pow_eq_pow_val,norm_pow] using
      pow_lt_one₀ (norm_nonneg (T.q : K)) T.norm_lt_one (Nat.ne_of_gt hm)

/-- Exact preimage of the quotient cusp; no arbitrary extra open is removed. -/
def quotientCarrier (T : TateParameter K) (m : ℕ) (hm : 0 < m) :=
  {u : Kˣ // ∀ k : ℤ,
    ((quotientParameter T m hm).q : K)^k * ((u^m : Kˣ) : K) ≠ 1}

lemma sourceOffOrbit (T C : TateParameter K) (m : ℕ)
    (hroot : C.q^m=T.q) (u : Kˣ)
    (hu : ∀ k : ℤ, (T.q : K)^k * ((u^m : Kˣ) : K) ≠ 1) :
    ∀ k : ℤ, (C.q : K)^k * (u : K) ≠ 1 := by
  intro k hk
  have hp : ((C.q : K)^k)^m = ((C.q : K)^m)^k := by
    rw [← zpow_natCast,← zpow_mul,mul_comm k,zpow_mul,zpow_natCast]
  have hr : (T.q : K)=(C.q : K)^m := by
    simpa only [Units.val_pow_eq_pow_val] using
      (congrArg (fun x : Kˣ => (x : K)) hroot).symm
  apply hu k
  rw [Units.val_pow_eq_pow_val,hr,← hp]
  simpa only [mul_pow,one_pow] using congrArg (fun x : K => x^m) hk

/-- Roots of unity act within the SAME exact quotient cusp complement. -/
def muAction (T : TateParameter K) (m : ℕ) (hm : 0 < m)
    (ζ : Kˣ) (hζ : ζ^m=1) (u : quotientCarrier T m hm) : quotientCarrier T m hm :=
  ⟨ζ*u.1,by simpa only [mul_pow,hζ,one_mul] using u.2⟩

/-- Actual quotient coordinate polynomials and their mu_m-invariance, including
both X/Y cross-multiplied fractions. This supplies candidate invariant
functions, not an assumed generation/equality of invariant fields. -/
theorem exists_muInvariant_coordinateFractions (T : TateParameter K) (m : ℕ)
    (hm : 0 < m) (h12 : (12 : K) ≠ 0) :
    ∃ A B D : WeierstrassCurve.Affine.CoordinateRing (Curve T),
      ∀ u : quotientCarrier T m hm, ∀ ζ : Kˣ, ∀ hζ : ζ^m=1,
        let u0 : OffOrbit T := ⟨u.1,sourceOffOrbit (quotientParameter T m hm) T m rfl u.1 u.2⟩
        let v := muAction T m hm ζ hζ u
        let v0 : OffOrbit T := ⟨v.1,sourceOffOrbit (quotientParameter T m hm) T m rfl v.1 v.2⟩
        evaluationAlg T h12 D u0 ≠ 0 ∧ evaluationAlg T h12 D v0 ≠ 0 ∧
        evaluationAlg T h12 A v0 * evaluationAlg T h12 D u0 =
          evaluationAlg T h12 A u0 * evaluationAlg T h12 D v0 ∧
        evaluationAlg T h12 B v0 * evaluationAlg T h12 D u0^2 =
          evaluationAlg T h12 B u0 * evaluationAlg T h12 D v0^2 := by
  obtain ⟨A,B,D,hd,hvals⟩ := exists_generalPowerPolynomials
    (quotientParameter T m hm) T m hm rfl h12
  refine ⟨A,B,D,fun u ζ hζ => ?_⟩
  dsimp only
  let u0 : OffOrbit T := ⟨u.1,sourceOffOrbit (quotientParameter T m hm) T m rfl u.1 u.2⟩
  let v := muAction T m hm ζ hζ u
  let v0 : OffOrbit T := ⟨v.1,sourceOffOrbit (quotientParameter T m hm) T m rfl v.1 v.2⟩
  have hvpow : v.1^m=u.1^m := by simp only [v,muAction,mul_pow,hζ,one_mul]
  have hU := hvals u0 u.2
  have hV := hvals v0 v.2
  refine ⟨hU.1,hV.1,?_,?_⟩
  · rw [hU.2.1,hV.2.1]
    change (quotientParameter T m hm).X (v.1^m) * evaluationAlg T h12 D v0 * evaluationAlg T h12 D u0 = _
    rw [hvpow]
    ring
  · rw [hU.2.2,hV.2.2]
    change (quotientParameter T m hm).Y (v.1^m) * evaluationAlg T h12 D v0^2 * evaluationAlg T h12 D u0^2 = _
    rw [hvpow]
    ring

end Iut.SourceFaithful.GateAFiniteThetaNativeQuotientCoordinates
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeQuotientCoordinates.sourceOffOrbit
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeQuotientCoordinates.exists_muInvariant_coordinateFractions
