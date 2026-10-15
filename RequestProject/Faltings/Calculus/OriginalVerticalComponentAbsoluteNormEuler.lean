module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentFiniteResidueEuler
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# ORIGINAL finite vertical Euler increment, with the actual ideal ABSOLUTE NORM

The preceding producer constructs true finite-field H^0/H^1 of the
literal original vertical component C_v and derives

  log|H^0| - log|H^1|
    = (dim H^0 - dim H^1) * log #(O_K/v).

Mathlib's pinned Ideal.absNorm is *definitionally* the cardinality
of the quotient O_K/v. We use it instead of inventing a place
normalization, generic q or independent residue degree.

This gives the correct log(Nv) coefficient in the original
finite-place arithmetic Euler contribution. The Euler dimension
still requires the component's actual finite-field RR theorem,
and its identification with a vertical intersection number
requires adjunction. This module makes neither claim.

SOURCE ONLY: no Lean/Lake/kernel acceptance receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Finite O_K-cohomology of the literal original component
becomes a FINITE SET in every degree under the actual
k(v) scalar action. This includes H^1 with no vanishing. -/
theorem originalRegularModel_verticalComponent_Hq_finiteSet
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) (q : ℕ) :
    let i := originalVerticalComponentImmersion C x v hx
    let p := originalVerticalComponentToResidueField C x v hx
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    Finite (HR (baseHom p) ((Scheme.Modules.pullback i).obj M) q) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let i := originalVerticalComponentImmersion C x v hx
  let p := originalVerticalComponentToResidueField C x v hx
  let M := originalRegularModel_verticalPositiveTwist
    C hregular hdim x v hx N hN
  letI : Finite k := originalFinitePrime_schemeResidueFinite v
  letI : Module.Finite k
      (HR (baseHom p) ((Scheme.Modules.pullback i).obj M) q) :=
    originalRegularModel_verticalComponent_Hq_finiteOverResidue
      C hregular hdim x v hx N hN q
  exact Module.finite_of_finite k

/-- Correct absolute-ideal-norm form of the original finite-place
logarithmic Euler count, preserving the actual H¹ contribution.
This is not a metrized/arithmetic-degree RR theorem. -/
theorem originalRegularModel_verticalComponent_logEuler_absNorm
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    let i := originalVerticalComponentImmersion C x v hx
    let p := originalVerticalComponentToResidueField C x v hx
    let M := originalRegularModel_verticalPositiveTwist
      C hregular hdim x v hx N hN
    let H0 := HR (baseHom p) ((Scheme.Modules.pullback i).obj M) 0
    let H1 := HR (baseHom p) ((Scheme.Modules.pullback i).obj M) 1
    Real.log (Nat.card H0) - Real.log (Nat.card H1) =
      ((Module.finrank k H0 : ℝ) - (Module.finrank k H1 : ℝ)) *
        Real.log (Ideal.absNorm v.asIdeal) := by
  have h :=
    originalRegularModel_verticalComponent_logEuler
      C hregular hdim x v hx N hN
  simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using h

end ArithCoh.Faltings.Calculus
