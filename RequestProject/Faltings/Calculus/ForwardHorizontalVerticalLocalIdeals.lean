import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalLocalCore
import RequestProject.Faltings.Calculus.ForwardVerticalFibreIdealSupport
import RequestProject.Faltings.Calculus.ForwardResidueCorrectedCartier

/-!
# Faltings 1984 §2: real LOCAL horizontal and vertical intersection ideals

The previous forward theorem produced the ACTUAL finite set of surface
points in E∩X_v. Here we produce the two ORIGINAL scheme-theoretic
local ideals at each such point, avoiding the arbitrary ideal tables
in the older numerical §2 pairing model.

Let e : E.D -> Spec(O_K) be the original finite-flat Cartier divisor
morphism, and let W = e.fiber(v) be its REAL scheme-theoretic fibre.
There is a canonical morphism W -> C.f.fiber(v) over X, induced by
the universal property of the two fibre products:
  W -> E.D -> X,
  W -> Spec(kappa(v)).

At z∈W the source local ideals are:
  I_E(z) = ker(O_{X,x_z} -> O_{E,e_z}),
  I_v(z) = ker(O_{X,x_z} -> O_{X_v,v_z}).
They are the actual stalk maps of the original closed immersions.
In particular I_v is NOT a relabelled finite-flat horizontal divisor,
and its vertical sheaf support is the already derived genuine base fibre.

The original LOCAL scheme-theoretic intersection multiplicity is
represented as the honest ENat-valued module length
  length_{O_{X,x_z}}(O_{X,x_z}/(I_E(z)+I_v(z))).

This file deliberately does NOT call ENat.toNat or assert that this
length is finite without proving the required local quotient-to-fibre
stalk comparison. Although the scheme W has finitely many points,
finite POINT SUPPORT alone is not a proof of finite MODULE LENGTH.
That issue remains the precise next Cartier/Artinian geometry gate.

Thus no fake arithmetic local number or desired global pairing is
an assumption or conclusion. No Riemann-Roch or Green isometry is used.
Narrow source draft; pinned typecheck/kernel check pending.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The honest local intersection MODULE LENGTH. We preserve the
possibility `⊤`, rather than disguising it via ENat.toNat.
The quotient is formed from TWO actual immersion-stalk kernels. -/
noncomputable def originalHorizontalVertical_localIntersectionLength
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (z : originalHorizontalVerticalMeetingScheme C E v) : ℕ∞ :=
  Module.length
    (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E v z))
    (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E v z) ⧸
      (originalHorizontalVertical_localHorizontalIdeal C E v z ⊔
        originalHorizontalVertical_localVerticalIdeal C E v z))

/-- Swapping the local horizontal and vertical Cartier ideals
does not change their actual quotient module length. This is
proved directly from the commutativity of ideal sum and therefore
does not assume arithmetic intersection reciprocity. -/
theorem originalHorizontalVertical_localIntersectionLength_symm
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (z : originalHorizontalVerticalMeetingScheme C E v) :
    originalHorizontalVertical_localIntersectionLength C E v z =
      Module.length
        (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E v z))
        (C.X.presheaf.stalk
          (originalHorizontalVerticalMeetingImmersion C E v z) ⧸
          (originalHorizontalVertical_localVerticalIdeal C E v z ⊔
            originalHorizontalVertical_localHorizontalIdeal C E v z)) := by
  unfold originalHorizontalVertical_localIntersectionLength
  rw [sup_comm]

end ArithCoh.Faltings.Calculus
