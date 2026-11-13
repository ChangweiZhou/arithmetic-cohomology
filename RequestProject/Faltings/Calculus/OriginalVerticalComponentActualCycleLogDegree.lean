module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentActualCycleH0Degree
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentCartierPointLogEuler

/-!
# Actual original vertical Cartier zero-cycle: finite-place logarithmic degree

Earlier DRR-based source proved that the logarithmic cohomological
Euler increment under an ACTUAL affine Cartier 0-cycle Z on
Faltings' original proper C_v equals

 dim_{κ(v)} H⁰(Z,a^*L) * log(absNorm(v)).

The new geometric source compares that genuine derived H⁰ module,
through the existing closed-immersion/Ext H⁰-to-sections isos,
with the ACTUAL invertible section module Γ(Z,a^*L).

That section module is k-linearly isomorphic to Γ(Z,O_Z) because
the literal finite zero-cycle algebra is finite Artinian, hence
semilocal with trivial Picard group. Consequently the logarithmic
increment equals the independently defined scheme-theoretic
degree of the *same* Z multiplied by the true number-field
absolute norm log(absNorm v).

This is not full finite-field RR: only cycles with actual
invertible ideal sheaf are handled; no divisor-generation theorem,
singular point regularity or vertical adjunction is assumed.
There is NO assumption that H¹ of the whole C_v vanishes.

SOURCE ONLY, no Lean/Lake/kernel/CI acceptance.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The original finite-place logarithmic Euler increment is the
INDEPENDENT finite k-scheme degree of the ACTUAL affine Cartier
zero-cycle, multiplied by log(absNorm v) with the original
number-ring normalization. In particular H¹ of C_v is not lost. -/
theorem originalVerticalComponent_cartierAffineInsertion_logEuler_eq_degree
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z]
    (hI : LocallyRankOne (immersionIdealSheaf a))
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    let p := originalVerticalComponentToResidueField C x v hx
    let B := twistDown a L
    (Real.log (Nat.card (HR (baseHom p) L 0)) -
        Real.log (Nat.card (HR (baseHom p) L 1))) -
      (Real.log (Nat.card (HR (baseHom p) B 0)) -
        Real.log (Nat.card (HR (baseHom p) B 1))) =
      (originalVerticalComponent_affineCycle_degree C x v hx Z a : ℝ) *
        Real.log (Ideal.absNorm v.asIdeal) := by
  have h := originalVerticalComponent_cartierAffineInsertion_logEuler
    C x v hx Z a hI L hL
  rw [originalVerticalComponent_affineCycle_supportedH0_finrank_eq_degree
    C x v hx Z a L hL] at h
  exact h

end ArithCoh.Faltings.Calculus
