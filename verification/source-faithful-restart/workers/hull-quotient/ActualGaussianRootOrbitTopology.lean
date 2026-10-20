import ActualInitialThetaGaussianPilot

/-!
# Finiteness of the ORIGINAL Gaussian root ambiguity

The whole actual 2ell-th root fiber in the original completion is finite,
by the actual polynomial X^(2ell)-TateParameter. Therefore the original
Gaussian root orbit is compact. This concerns roots, not the full Ism/log
output orbit, and it does not assume any disputed compatibility/bound.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualGaussianRootOrbitTopology

open NumberField Iut.LocalConstruct
open ActualInitialThetaGaussianPilot

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (htwo : Iut.TwoTorsionRational D)

/-- All choices of the genuine normalized Tate root form a finite set. -/
theorem rootFiber_finite (w : FinitePlace D.Kt) : (rootFiber D htwo w).Finite := by
  have hn : 0 < 2 * D.ℓ := by
    have h := D.prime.five_le
    change 0 < 2 * D.prime.ℓ
    omega
  have hf : Set.Finite {x : completionAt D.Kt w |
      x ^ (2 * D.ℓ) = (qrootUnit D htwo w : completionAt D.Kt w) ^ (2 * D.ℓ)} := by
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using
      (Polynomial.finite_setOf_isRoot (Polynomial.X_pow_sub_C_ne_zero hn
        ((qrootUnit D htwo w : completionAt D.Kt w) ^ (2 * D.ℓ))))
  apply Set.Finite.of_injOn (f := fun z : (completionAt D.Kt w)ˣ => (z : completionAt D.Kt w))
    (t := {x | x ^ (2 * D.ℓ) = (qrootUnit D htwo w : completionAt D.Kt w) ^ (2 * D.ℓ)})
  · intro z hz
    exact congrArg (fun z : (completionAt D.Kt w)ˣ => (z : completionAt D.Kt w)) hz
  · intro z _ z' _ h
    exact Units.ext h
  · exact hf

variable (p : Nat.Primes) (i : GaussianLabel D) (c : ActualInitialThetaGaussianPilot.Capsule D i → Place D.Kt)
variable [hc : ∀ a, Fact (IsOver D.Kt p (c a))]

/-- Finiteness keeps ALL original root choices, without selecting/cancelling a poly-map. -/
theorem gaussianRootOrbit_finite : (gaussianRootOrbit D htwo p i c).Finite :=
  (rootFiber_finite D htwo _).image (gaussianValue D p i c)

/-- The actual Gaussian root orbit is compact before the other source transitions. -/
theorem gaussianRootOrbit_isCompact : IsCompact (gaussianRootOrbit D htwo p i c) :=
  (gaussianRootOrbit_finite D htwo p i c).isCompact

end Iut.SourceFaithful.ActualGaussianRootOrbitTopology

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualGaussianRootOrbitTopology.rootFiber_finite
#print axioms Iut.SourceFaithful.ActualGaussianRootOrbitTopology.gaussianRootOrbit_finite
#print axioms Iut.SourceFaithful.ActualGaussianRootOrbitTopology.gaussianRootOrbit_isCompact
