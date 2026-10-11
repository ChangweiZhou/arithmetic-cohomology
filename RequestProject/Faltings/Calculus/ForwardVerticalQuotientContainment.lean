import RequestProject.Faltings.Calculus.ForwardFiniteFlatVerticalQuotient
import RequestProject.Faltings.Calculus.ForwardVerticalTensorFibreFinite
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalAffineIdeal
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Length

/-!
# Faltings 1984 forward §2: finite length needs base-prime CONTAINMENT, not kernel equality

For a finite O_K-algebra B and a genuine nonzero base prime v,
the previous original vertical result proves B/(v B) is a FINITE
SET. For ANY ideal J of B containing v B, there is a canonical
surjective ring map

  B/(v B) -> B/J.

Consequently B/J is finite and has finite composition length over B,
because B is Noetherian. This is strictly weaker algebraic input
than an equality J = ker(B -> B tensor kappa(v)).

For the source horizontal/vertical surface intersection, J will be
the image in O_(E,e) of the ORIGINAL vertical-fibre stalk ideal
I_v(x). Showing it contains the base prime acting on O_(E,e) is
enough for finite local length. The stronger full stalk-kernel
equation can remain an independent geometric/canonical-identification
goal for exact multiplicities and ideal-sheaf gluing.

No equality of local intersection numbers or arithmetic RR terms
is asserted here, and no E-specific stalk containment is assumed
to have been proved. Source WIP pending focused Lean/kernel checks.
-/

set_option autoImplicit false
noncomputable section

open NumberField ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {B : Type*} [CommRing B] [Algebra (𝓞 K) B]
  [Module.Finite (𝓞 K) B]

/-- Any quotient of the actual finite special-fibre algebra B/vB
is FINITE. Only the inclusion of the geometric base-prime ideal
vB into J is needed; equality is unnecessarily strong here. -/
theorem numberFieldVertical_quotient_finite_of_containsBasePrime
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (J : Ideal B)
    (hJ : numberFieldVerticalExtendedIdeal (B := B) v ≤ J) :
    Finite (B ⧸ J) := by
  letI : Finite
      (B ⧸ numberFieldVerticalExtendedIdeal (B := B) v) :=
    numberFieldVerticalExtendedQuotient_finite (B := B) v
  exact Finite.of_surjective
    (Ideal.Quotient.factor hJ)
    (Ideal.Quotient.factor_surjective hJ)

/-- This actual number-field finite-algebra quotient has finite
B-module LENGTH for every ideal J containing vB. The only source
requirement is containment; no Artinian target hypothesis and
no intersection-length conclusion is an input. -/
theorem numberFieldVertical_quotient_length_ne_top_of_containsBasePrime
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (J : Ideal B)
    (hJ : numberFieldVerticalExtendedIdeal (B := B) v ≤ J) :
    Module.length B (B ⧸ J) ≠ ⊤ := by
  letI : Finite (B ⧸ J) :=
    numberFieldVertical_quotient_finite_of_containsBasePrime
      (B := B) v J hJ
  letI : IsArtinian B (B ⧸ J) :=
    isArtinian_of_finite
  letI : IsNoetherianRing B :=
    ArithCoh.DRR.Divisor.isNoetherianRing_of_finite (𝓞 K) B
  letI : IsNoetherian B (B ⧸ J) := inferInstance
  exact Module.length_ne_top

variable {K : Type} [Field K] [NumberField K]

/-- Source-specific version on the TRUE affine DRR horizontal Cartier
divisor. The input J need only CONTAIN the original pulled-back
vertical ideal sheaf at the global affine chart. Because this genuine
ideal was previously identified with v·Γ(E), finite composition
length follows for every such J without any equality of fibre stalk
kernels or intersection numbers. -/
theorem originalHorizontal_globalQuotient_length_ne_top_of_containsVerticalIdeal
    (C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K)
    (E : ArithCoh.DRR.Divisor.RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (J : Ideal (Γ(E.D, ⊤)))
    (hJ :
      ((originalVerticalFibreIdealSheaf C v).comap E.ι).ideal
        ⟨⊤, isAffineOpen_top E.D⟩ ≤ J) :
    Module.length (Γ(E.D, ⊤)) (Γ(E.D, ⊤) ⧸ J) ≠ ⊤ := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Module.Finite (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSections_moduleFinite C E
  have hv : numberFieldVerticalExtendedIdeal (B := Γ(E.D, ⊤)) v ≤ J := by
    change v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E) ≤ J
    rw [← originalHorizontal_verticalCartierIdeal_top_eq_basePrime C E v]
    exact hJ
  exact numberFieldVertical_quotient_length_ne_top_of_containsBasePrime
    (B := Γ(E.D, ⊤)) v J hv

end ArithCoh.Faltings.Calculus
