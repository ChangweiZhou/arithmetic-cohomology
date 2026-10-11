import RequestProject.DRR.Divisor.NormMultiplicative
import RequestProject.Faltings.Calculus.ForwardHorizontalVerticalLocalLength

/-!
# Faltings §2: vertical fibres of genuine finite arithmetic algebras

The new H×V local quotient still needs a proof of finite module length
from the ACTUAL fibre-stalk geometry. Rather than reproduce the
Artinian algebra argument, reuse the already formalized DRR/CUBE-H6
theorem `ArithCoh.DRR.Divisor.isArtinianRing_quotient`.

Let R = O_K and B be a FINITE R-algebra, e.g. the affine coordinate
algebra of the existing DRR relative effective Cartier divisor E.
For a true nonzero prime v of R set J=v B = Ideal.map(R→B)(v).
Because v ≠ 0, choose nonzero a∈v; its image lies in J. The
existing DRR theorem PROVES B/J Artinian from finite algebra,
Dedekind base and this nonzero scalar. No extra zero-dimensionality,
primaryness or local length assumption is made.

This also gives FINITE B-module length of the vertical quotient,
using the previously available Noetherian-algebra theorem plus
surjective quotient map. This is concrete progress on the vertical
multiplicity producer for §2, not an abstract intersection pairing.

The remaining geometric work is to identify the stalk of the ACTUAL
horizontal/vertical meeting with the corresponding localization
of B/vB, then relate its local module length to the original
surface quotient `O_{X,x}/(I_E+I_v)`. The current source does NOT
pretend that global B-length and local surface-stalk length are
automatically equal, and does not assert Faltings RR/Noether.

Lean SOURCE draft; focused typecheck/kernel receipt still pending.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {B : Type} [CommRing B]
  [Algebra (𝓞 K) B] [Module.Finite (𝓞 K) B]

/-- Extend a TRUE nonzero base prime to an arbitrary finite
O_K-algebra. This is its actual base-changed ideal, not a chosen
Cartier defining element. -/
noncomputable def numberFieldVerticalExtendedIdeal
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Ideal B :=
  v.asIdeal.map (algebraMap (𝓞 K) B)

/-- The extended ideal contains an original base scalar which
is NONZERO in O_K. This property is derived from `v.ne_bot`;
it is not an extra hypothesis on the vertical quotient. -/
theorem numberFieldVerticalExtendedIdeal_contains_nonzero
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ a : 𝓞 K, a ≠ 0 ∧
      algebraMap (𝓞 K) B a ∈
        numberFieldVerticalExtendedIdeal (B := B) v := by
  obtain ⟨a, ha, hne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  exact ⟨a, hne, Ideal.mem_map_of_mem _ ha⟩

/-- REUSE the already available DRR finite-algebra quotient theorem:
B/vB is Artinian. Not even its Krull dimension zero is a premise. -/
theorem numberFieldVerticalExtendedQuotient_isArtinian
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsArtinianRing
      (B ⧸ numberFieldVerticalExtendedIdeal (B := B) v) := by
  obtain ⟨a, ha, hJ⟩ :=
    numberFieldVerticalExtendedIdeal_contains_nonzero (B := B) v
  exact ArithCoh.DRR.Divisor.isArtinianRing_quotient
    (R := 𝓞 K) (B := B)
    (numberFieldVerticalExtendedIdeal (B := B) v) ha hJ

/-- The genuine vertical quotient B/vB has FINITE MODULE LENGTH
over B, again derived rather than assumed. The proof is the
original quotient's Artinianity plus Noetherianity of the finite
O_K-algebra B, using its surjective quotient map. -/
theorem numberFieldVerticalExtendedQuotient_length_ne_top
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Module.length B
      (B ⧸ numberFieldVerticalExtendedIdeal (B := B) v) ≠ ⊤ := by
  let J : Ideal B := numberFieldVerticalExtendedIdeal (B := B) v
  letI : IsArtinianRing (B ⧸ J) :=
    numberFieldVerticalExtendedQuotient_isArtinian (B := B) v
  letI : IsNoetherianRing B :=
    ArithCoh.DRR.Divisor.isNoetherianRing_of_finite (𝓞 K) B
  have hSurj : Function.Surjective (algebraMap B (B ⧸ J)) := by
    intro q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨b, rfl⟩
  haveI : IsArtinian B (B ⧸ J) :=
    isArtinian_of_surjective_algebraMap hSurj
  haveI : IsNoetherian B (B ⧸ J) := inferInstance
  exact Module.length_ne_top

end ArithCoh.Faltings.Calculus
