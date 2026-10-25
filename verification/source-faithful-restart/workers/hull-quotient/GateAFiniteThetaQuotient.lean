import Iut.SourceFaithful.Algebra.ThetaLibraryBridge
import TateCurvesTheta.TateCurve.TateUniformization

/-!
# The normalized theta quotient on the finite Tate quotient

This is a descent of the literal theta-series ratio as a SET FUNCTION. It supplies
an actual map on the library's Tate quotient, and then on its Weierstrass points.
It does not assert rationality, regularity, an algebraic isogeny, or a tempered object.
In particular zero denominators still have Lean's totalized division value.

Keep the period distinct from the theta-series parameter: `F p N` has period
`p^N`, whereas its denominator theta has parameter `p^(2*N)`. The Tate curve
carrying the descended map must therefore have parameter `p^N`.
-/

noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaQuotient
open TateCurvesTheta Iut.SourceFaithful.Algebra.ThetaAutomorphy
variable {K : Type*} [NormedField K]

/-- The checked unit-shift identity gives invariance under the entire period lattice. -/
theorem F_lattice (p : Kˣ) (N : ℕ) (n : ℤ) (u : Kˣ) :
    F p N ((p ^ N) ^ n * u) = F p N u := by
  have h : ∀ a : Kˣ, F p N (a * u) = F p N u →
      F p N ((p ^ N)⁻¹ * a * u) = F p N u := by
    intro a ha
    have hi := F_periodic p N ((p ^ N)⁻¹ * (a * u))
    have hi' : F p N ((p ^ N)⁻¹ * (a * u)) = F p N (a * u) := by
      simpa only [mul_inv_cancel_left] using hi.symm
    simpa only [mul_assoc] using hi'.trans ha
  exact zpow_induction_left (P := fun a : Kˣ => F p N (a * u) = F p N u)
    (by simp) (fun a ha => by rw [mul_assoc, F_periodic, ha]) h n

/-- Literal quotient descends through the actual library Tate quotient at the specified period. -/
def onQuotient (T : TateParameter K) (p : Kˣ) (N : ℕ) (hp : T.q = p ^ N) :
    T.AnalyticQuotient → K :=
  Quotient.lift (F p N) (by
    intro a b hab
    change QuotientGroup.leftRel T.qpowers a b at hab
    rw [QuotientGroup.leftRel_apply] at hab
    change a⁻¹ * b ∈ Subgroup.zpowers T.q at hab
    obtain ⟨n, hn⟩ := hab
    have hb : b = (p ^ N) ^ n * a := by
      rw [hp] at hn
      calc b = (a⁻¹ * b) * a := by simp [mul_comm]
           _ = (p ^ N) ^ n * a := congrArg (fun c : Kˣ => c * a) hn.symm
    rw [hb, F_lattice])

@[simp] theorem onQuotient_mk (T : TateParameter K) (p : Kˣ) (N : ℕ)
    (hp : T.q = p ^ N) (u : Kˣ) :
    onQuotient T p N hp (T.toAnalyticQuotient u) = F p N u := rfl

section Points
variable [CompleteSpace K] [IsUltrametricDist K] [DecidableEq K]
variable (T : TateParameter K)
    (hmem : ∀ u : Kˣ, (∀ n : ℤ, (T.q : K) ^ n * (u : K) ≠ 1) →
      T.tateCurve.toAffine.Equation (T.X u) (T.Y u)) (h12 : TameResidueChar K)

/-- Set-function on the actual Weierstrass Tate curve, using the checked uniformization. -/
def onTatePoints (p : Kˣ) (N : ℕ) (hp : T.q = p ^ N) :
    T.tateCurve.toAffine.Point → K := fun P =>
  onQuotient T p N hp ((T.tateUniformization hmem h12).symm (Multiplicative.ofAdd P))

/-- The descended function recovers precisely the original series quotient at every representative. -/
theorem onTatePoints_tatePoint (p : Kˣ) (N : ℕ) (hp : T.q = p ^ N) (u : Kˣ) :
    onTatePoints T hmem h12 p N hp (T.tatePoint hmem h12 u) = F p N u := by
  unfold onTatePoints
  rw [← T.tateUniformization_apply_mk hmem h12 u, MulEquiv.symm_apply_apply]
  rfl
/-- The genuine pinned equation theorem discharges the library's `hmem` argument.
Only the explicit tame-residue-characteristic hypothesis remains. -/
def onTateCurve (p : Kˣ) (N : ℕ) (hp : T.q = p ^ N) :
    T.tateCurve.toAffine.Point → K :=
  onTatePoints T (fun _ hu => T.tatePoint_mem' h12.2 hu) h12 p N hp

theorem onTateCurve_parameter (p : Kˣ) (N : ℕ) (hp : T.q = p ^ N) (u : Kˣ) :
    onTateCurve T h12 p N hp (T.tatePoint (fun _ hu => T.tatePoint_mem' h12.2 hu) h12 u) = F p N u :=
  onTatePoints_tatePoint T (fun _ hu => T.tatePoint_mem' h12.2 hu) h12 p N hp u
end Points
end Iut.SourceFaithful.GateAFiniteThetaQuotient
#print axioms Iut.SourceFaithful.GateAFiniteThetaQuotient.onQuotient
#print axioms Iut.SourceFaithful.GateAFiniteThetaQuotient.onTatePoints_tatePoint
