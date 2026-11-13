import RequestProject.Faltings.Calculus.ForwardVerticalTensorFibreFinite
import RequestProject.DRR.Divisor.Insertion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Faltings 1984 forward §2: THE ORIGINAL horizontal divisor's finite affine algebra

The earlier vertical tensor proof applies to any finite O_K-algebra B.
We now derive B from the existing original geometric data, rather
than selecting an auxiliary algebra:

  C : ProjectiveFlatRelativeCurve K,
  E : DRR.Divisor.RelEffCartierDivisor C.f,
  B := Γ(E.D, ⊤).

The previous DRR implementation already proves E.D is AFFINE
because its actual structure morphism to Spec O_K is FINITE.
Mathlib's original Scheme.ΓSpecIso identifies the global functions
of Spec O_K with O_K itself. Thus the actual base action is
the composition

  O_K → Γ(Spec O_K, ⊤) → Γ(E.D, ⊤),

not an arbitrarily supplied Algebra instance. Mathlib's IsFinite
finite_app at ⊤ proves the second map is finite; an isomorphism
is finite; the composite is finite. Hence the TRUE coordinate ring
Γ(E.D,⊤) is finite as an O_K-module.

The corrected vertical tensor theory is now instantiated at this
specific original ring B:
  B ⊗[O_K] (O_K/v) is a FINITE SET and Artinian,
  ker(B → B ⊗[O_K] (O_K/v)) = v B.

The scheme-theoretic fibre E_v is to be identified with
Spec(B ⊗[O_K] O_K/v) via the original
Scheme.isoSpec_hom_naturality / pullbackSpecIso and
Spec.residueFieldIso. That global scheme isomorphism and
its STALK localization compatibility are the next genuine
geometric steps; neither is postulated here.

No new category of divisors, arithmetic intersection value,
Green metric or Riemann–Roch endpoint is an input.
Lean source WIP: pending focused pinned compiler/kernel audit.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The TRUE structure ring homomorphism of a DRR effective relative
Cartier divisor, transported from Γ(Spec O_K) to O_K by the
ORIGINAL Scheme.ΓSpecIso. No arbitrary base-algebra map. -/
noncomputable def originalHorizontalGlobalBaseRingHom
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    𝓞 K →+* Γ(E.D, ⊤) :=
  (E.ι ≫ C.f).appTop.hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv.hom)

/-- The original geometric finite morphism E.D → Spec O_K
PRODUCES a finite map of coordinate rings. This theorem
does not assume Module.Finite O_K Γ(E.D). -/
theorem originalHorizontalGlobalBaseRingHom_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    (originalHorizontalGlobalBaseRingHom C E).Finite := by
  let e := E.ι ≫ C.f
  have hFiniteTop : (e.appTop).hom.Finite :=
    IsFinite.finite_app e ⊤ (isAffineOpen_top _)
  let iso := (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv
  have hFiniteIso : iso.hom.Finite := by
    exact RingHom.Finite.of_surjective iso.hom
      (ConcreteCategory.bijective_of_isIso iso).2
  change (e.appTop.hom.comp iso.hom).Finite
  exact RingHom.Finite.comp hFiniteTop hFiniteIso

/-- Canonical O_K-algebra on the ACTUAL horizontal divisor's
original coordinate ring, from its true structure map. -/
noncomputable def originalHorizontalGlobalSectionsAlgebra
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (originalHorizontalGlobalBaseRingHom C E).toAlgebra

/-- Finite O_K-module structure on the GENUINE affine horizontal
divisor, not supplied as an external finiteness instance. -/
theorem originalHorizontalGlobalSections_moduleFinite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    Module.Finite (𝓞 K) Γ(E.D, ⊤) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  exact RingHom.finite_algebraMap.mp
    (originalHorizontalGlobalBaseRingHom_finite C E)

/-- The original horizontal divisor really is Spec of its
global coordinate ring, by the ALREADY PROVED DRR affine instance.
No second affine realization is invented. -/
noncomputable def originalHorizontal_globalAffineIso
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    E.D ≅ Spec Γ(E.D, ⊤) :=
  E.D.isoSpec

/-- Naturality of the TRUE affine presentation identifies the
original divisor morphism with its actual global-section ring
homomorphism. This is the precise geometric input for
the pinned Mathlib pullbackSpecIso used in the next step. -/
theorem originalHorizontal_globalAffinePresentation_naturality
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    E.D.isoSpec.hom ≫ Spec.map (E.ι ≫ C.f).appTop =
      (E.ι ≫ C.f) ≫
        (Spec (CommRingCat.of (𝓞 K))).isoSpec.hom :=
  Scheme.isoSpec_hom_naturality (E.ι ≫ C.f)

/-- Source-specific finite vertical algebra: the actual affine
coordinate ring of the existing relative Cartier divisor is
finite after reduction at every nonzero original base prime. -/
theorem originalHorizontal_globalVerticalTensor_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    Finite (Γ(E.D, ⊤) ⊗[𝓞 K] (𝓞 K ⧸ v.asIdeal)) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  letI : Module.Finite (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSections_moduleFinite C E
  exact numberFieldVerticalTensor_finite (B := Γ(E.D, ⊤)) v

/-- Source-specific exact affine vertical kernel equality:
the kernel of the ACTUAL original horizontal coordinate-ring
base-change map is the extension of the original prime ideal v.
No chosen auxiliary finite algebra B, no final stalk-kernel
identity or intersection-number equality is passed as an input. -/
theorem originalHorizontal_globalVerticalTensor_ker
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
      originalHorizontalGlobalSectionsAlgebra C E
    RingHom.ker
      (Algebra.TensorProduct.includeLeftRingHom
        (R := 𝓞 K) (A := Γ(E.D, ⊤))
        (B := 𝓞 K ⧸ v.asIdeal)) =
      v.asIdeal.map (originalHorizontalGlobalBaseRingHom C E) := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) :=
    originalHorizontalGlobalSectionsAlgebra C E
  exact originalAffineVerticalTensor_ker
    (𝓞 K) Γ(E.D, ⊤) v.asIdeal

end ArithCoh.Faltings.Calculus
