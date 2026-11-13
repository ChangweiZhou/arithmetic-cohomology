
import FaltingsRRActualVerticalCardinalityDonorPrefix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# The literal original vertical C_v: finite-place Euler normalization for EVERY line

Earlier Faltings source defined log-Euler only for L=i^*N(C_v).
The previous producer supplies finite H^0,H^1 for EVERY genuine
locally rank-one L on the actual original reduced proper component C_v.

This module specializes the actual finite-vector-space cardinal
power theorem for both degrees and the PINNED Mathlib
Ideal.absNorm_apply / Submodule.cardQuot_apply to give

  log|H⁰(C_v,L)| − log|H¹(C_v,L)| =
    [dim_{κ(v)} H⁰(C_v,L) − dim_{κ(v)} H¹(C_v,L)]
       * log(absNorm v).

The residue field is the literal κ(v) from the actual number-ring
base, not a chosen q. The possibly nonzero H¹ is retained for
singular or positive-genus components.

Unlike Riemann--Roch, no equivalence between the Euler dimension
and a geometric divisor degree is asserted. The missing step is
to identify degree change under actual Cartier point insertions
and show enough such cycles generate the line bundle classes.

Source candidate; no Lean/kernel receipt.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The ORIGINAL possibly singular vertical component, with EVERY
actual line sheaf, satisfies the exact absolute-norm logarithmic
Euler cardinality identity. This is a numerical FINITE-PLACE
identity, not a metrized arithmetic RR theorem. -/
theorem originalVerticalComponent_anyLine_logEuler_absNorm
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    let p := originalVerticalComponentToResidueField C x v hx
    let H0 := HR (baseHom p) L 0
    let H1 := HR (baseHom p) L 1
    Real.log (Nat.card H0) - Real.log (Nat.card H1) =
      ((Module.finrank k H0 : ℝ) - (Module.finrank k H1 : ℝ)) *
        Real.log (Ideal.absNorm v.asIdeal) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let p := originalVerticalComponentToResidueField C x v hx
  let H0 := HR (baseHom p) L 0
  let H1 := HR (baseHom p) L 1
  letI : Module.Finite k H0 :=
    originalVerticalComponent_anyLine_Hq_finiteResidue C x v hx L hL 0
  letI : Module.Finite k H1 :=
    originalVerticalComponent_anyLine_Hq_finiteResidue C x v hx L hL 1
  have h0 : Nat.card H0 = Nat.card k ^ Module.finrank k H0 :=
    originalVerticalComponent_anyLine_Hq_card_pow C x v hx L hL 0
  have h1 : Nat.card H1 = Nat.card k ^ Module.finrank k H1 :=
    originalVerticalComponent_anyLine_Hq_card_pow C x v hx L hL 1
  have hn : Ideal.absNorm v.asIdeal = Nat.card k := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact (originalFinitePrime_schemeResidueCard v).symm
  change Real.log (Nat.card H0) - Real.log (Nat.card H1) =
    ((Module.finrank k H0 : ℝ) - (Module.finrank k H1 : ℝ)) *
      Real.log (Ideal.absNorm v.asIdeal)
  rw [h0, h1, hn]
  simp only [Nat.cast_pow, Real.log_pow]
  ring

end ArithCoh.Faltings.Calculus
