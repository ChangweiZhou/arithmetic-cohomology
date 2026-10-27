import GateAFiniteThetaNativeSourceOpen

/-! Exact marked evaluation transport across the original multiplication divisor.
No original model, geometric covering or residue comparison is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaMarkedPsiTransport
open WeierstrassCurve Polynomial Iut.Anabelian.Genuine
open ActualOriginalThetaDivisionChartIso GateAFiniteThetaNativeSourceOpen
variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

/-- Definitionally the literal two-coordinate evaluation on the exact Psi open. -/
def MarkedEvaluation (g : E.toAffine.CoordinateRing →ₐ[k] R) (mx my : k) : Prop :=
  ∃ e : SourcePuncturedRing E n g →ₐ[k] k,
    e (algebraMap R _ (g (GateAKernels.TateFraction.xGen E))) = mx ∧
    e (algebraMap R _ (g (GateAKernels.TateFraction.yGen E))) = my

/-- The puncture condition is derived from the actual marked x-value. -/
theorem liftMarkedEvaluation (g : E.toAffine.CoordinateRing →ₐ[k] R)
    (e : R →ₐ[k] k) (mx my : k)
    (hx : e (g (GateAKernels.TateFraction.xGen E)) = mx)
    (hy : e (g (GateAKernels.TateFraction.yGen E)) = my)
    (hPsi : (E.ΨSq (effLevel n : ℤ)).eval mx ≠ 0) :
    MarkedEvaluation E n g mx my := by
  have hpoly := coordinate_polynomial_value E (e.comp g) (E.ΨSq (effLevel n : ℤ))
  change e (g (sElem E n)) =
    Polynomial.aeval (e (g (GateAKernels.TateFraction.xGen E))) (E.ΨSq (effLevel n : ℤ)) at hpoly
  rw [hx] at hpoly
  have he : e (g (sElem E n)) ≠ 0 := by
    rw [hpoly]
    simpa only [Polynomial.coe_aeval_eq_eval] using hPsi
  refine ⟨sourcePunctureEvaluation E n g e he,?_,?_⟩
  · exact (sourcePunctureEvaluation_value E n g e he _).trans hx
  · exact (sourcePunctureEvaluation_value E n g e he _).trans hy

end Iut.SourceFaithful.GateAFiniteThetaMarkedPsiTransport
#print axioms Iut.SourceFaithful.GateAFiniteThetaMarkedPsiTransport.MarkedEvaluation
#print axioms Iut.SourceFaithful.GateAFiniteThetaMarkedPsiTransport.liftMarkedEvaluation
