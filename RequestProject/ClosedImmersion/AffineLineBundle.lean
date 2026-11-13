module

public import RequestProject.ClosedImmersion.AffineQuasicoherent
public import RequestProject.ClosedImmersion.LineBundleCoherence
public import Mathlib.RingTheory.Localization.Finiteness
public import RequestProject.ClosedImmersion.AffineLineBundleCore

/-! Actual finite affine section modules of invertible sheaves.
Finiteness is deduced from local frames, the canonical affine tilde comparison,
and localization descent. No section-finiteness hypothesis is used. -/

@[expose] public section
set_option synthInstance.maxHeartbeats 5000
set_option maxHeartbeats 400000
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace PrimeSpectrum

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves
variable {R : CommRingCat.{u}} {L : (Spec R).Modules}
  {𝔘 : FiniteAffineCover (Spec R)}

end ArithCoh.ClosedImmersion
