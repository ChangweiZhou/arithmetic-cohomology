module

public import RequestProject.Mumford.OriginalS6DivisorHeightOnePositiveNorm
public import Mathlib.RingTheory.DedekindDomain.Instances
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Algebra.Tower

/-!
# The ORIGINAL generic K after height-one localization of the S6 divisor norm

The preceding original Cartier-divisor construction produces a true
positive norm on determinant-ideal modules over the DVR
  R_v := Localization.AtPrime(v.asIdeal)
with reference field
  F_v := FractionRing R_v.

The original arithmetic S6 determinant data, on the other hand,
are defined over the ORIGINAL number field K = Frac(O_K).
It is essential to identify these fields compatibly with the
original O_K-action, not to choose a noncanonical field equivalence.

Mathlib already proves:
  * the generic fraction field Frac(O_K) is a fraction field of R_v;
  * `FractionRing.algEquiv R_v (FractionRing (O_K))` is an algebra
    equivalence over R_v;
  * `FractionRing.algEquiv (O_K) K` is the canonical original
    algebra equivalence over O_K.

We construct their composite, first restricting the former
equivalence to the ORIGINAL O_K-algebra structures. The resulting
equivalence is a genuine O_K-ALGEBRA equivalence

  Frac(R_v) ≃ₐ[O_K] K,

with its exact value on every original coefficient r : O_K.
This removes the field-choice ambiguity in the local generic
determinant coordinates, but does NOT yet prove the equality
of the native global S6 determinant ideal's localization with
the local positive norm comparison.

Remaining: transport the tensor-basis determinant coordinate under
this fixed equivalence and the true associativity map
Frac(R_v) ⊗_(R_v) (R_v ⊗_(O_K) P) ≃ K ⊗_(O_K) P,
and then compare the SAME original global Q1/Q2 fractional
determinant ideals. Neither Mumford-13 nor its orders are claimed.

UNCOMPILED SOURCE CANDIDATE; no Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open NumberField
open ArithCoh.Mumford.OriginalS6Divisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance : v.asIdeal.IsPrime := v.isPrime

/-- The actual localization of the original number ring at v. -/
private abbrev Rv := Localization.AtPrime v.asIdeal

/-- The canonical algebraic generic field identification, *over
the original arithmetic base O_K*. This uses only the known
fraction-ring universality, with no chosen uniformizer or
generic-scaling constant. -/
noncomputable def originalHeightOneFractionEquiv :
    FractionRing (Rv v) ≃ₐ[𝓞 K] K :=
  (AlgEquiv.restrictScalars (𝓞 K)
    (FractionRing.algEquiv (Rv v) (FractionRing (𝓞 K)))).trans
      (FractionRing.algEquiv (𝓞 K) K)

/-- Exact normalization on every coefficient of the ORIGINAL
arithmetic base. This is what makes the generic reference
determinant comparison canonical, rather than a field isomorphism
up to an unspecified scalar. -/
@[simp] theorem originalHeightOneFractionEquiv_base (r : 𝓞 K) :
    originalHeightOneFractionEquiv v
      ((algebraMap (𝓞 K) (FractionRing (Rv v))) r) =
      (algebraMap (𝓞 K) K) r :=
  (originalHeightOneFractionEquiv v).commutes r

/-- In particular the generic-field identification is injective,
including on the coefficient field of each original S6 divisor
H0 determinant; no new generic section is killed. -/
theorem originalHeightOneFractionEquiv_injective :
    Function.Injective (originalHeightOneFractionEquiv v) :=
  (originalHeightOneFractionEquiv v).injective

/-- The same actual fraction-field identification is surjective.
The later determinant comparison can therefore transport every
original S6 chosen generic basis in both directions. -/
theorem originalHeightOneFractionEquiv_surjective :
    Function.Surjective (originalHeightOneFractionEquiv v) :=
  (originalHeightOneFractionEquiv v).surjective

end ArithCoh.Mumford.OriginalS6Divisor
