import RequestProject.Faltings.Calculus.ForwardOriginalWeilGlobalMultiplicityCanonical
import RequestProject.Faltings.Calculus.ForwardOriginalGlobalWeilPointBridge
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Faltings §2 — genuine gluing of local Weil multiplicities across surface points

The previous candidate source theorem identifies the
multiplicity of an irreducible factor t in the CANONICAL
UFD factorization of the ORIGINAL vertical surface
equation at a crossing point x with the INTRINSIC
global DVR order m_y(X_v), where the geometric height-one
point y is the image of (t) under the actual
Spec(O_(X,x))→X morphism.

We can now prove the needed CHART-OVERLAP statement:
if two different original surface points x₁ and x₂
contain the SAME vertical codimension-one SCHEME POINT
y, their canonical UFD factor multiplicities agree.

This is not postulated as a new "multiplicity gluing"
axiom. The equality follows directly by comparing
both local counts to the SAME source-defined global
valuation in O_(X,y). The equality of geometric
labels is expressed in the EXACT EXISTING
`section1HeightOnePoint C.X` type, not by an
invented component index.

The honest regular/integral model prerequisites at
the two local rings and at the global height-one
DVR point remain visible. The theorem does not
assume an arithmetic pairing value or numerical
local intersection compatibility.

Thus, modulo pinned compilation of the upstream
candidate localization-naturalness square, the
local Weil coefficients are now mathematically
GLUED across intersection stalk charts.

No compilation/kernel checking per user request.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- If two LOCAL irreducible factors of the ACTUAL
number-field vertical uniformizer correspond to the SAME
global Weil height-one point in the preexisting reverse
Faltings §1 index, then their UFD multiplicities
agree EXACTLY.

The proof uses only the two independently derived
global DVR-order identities and the identity of
the true global component, not a supplied gluing
multiplicity equation. -/
theorem originalVerticalWeil_localFactorMultiplicity_glues
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (x₁ x₂ : C.X)
    (hx₁ : C.f x₁ = originalFiniteBasePrime v)
    (hx₂ : C.f x₂ = originalFiniteBasePrime v)
    [IsDomain (C.X.presheaf.stalk x₁)]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk x₁)]
    [IsDomain (C.X.presheaf.stalk x₂)]
    [UniqueFactorizationMonoid (C.X.presheaf.stalk x₂)]
    (t₁ : C.X.presheaf.stalk x₁) (ht₁ : Irreducible t₁)
    (hf₁ : t₁ ∈ UniqueFactorizationMonoid.factors
      (originalSurface_canonicalVerticalEquationAt C v x₁ hx₁))
    (t₂ : C.X.presheaf.stalk x₂) (ht₂ : Irreducible t₂)
    (hf₂ : t₂ ∈ UniqueFactorizationMonoid.factors
      (originalSurface_canonicalVerticalEquationAt C v x₂ hx₂))
    [IsDomain (C.X.presheaf.stalk
      (originalSurface_irreducibleFactorGlobalPoint C x₁ t₁ ht₁))]
    [IsDiscreteValuationRing (C.X.presheaf.stalk
      (originalSurface_irreducibleFactorGlobalPoint C x₁ t₁ ht₁))]
    [IsDomain (C.X.presheaf.stalk
      (originalSurface_irreducibleFactorGlobalPoint C x₂ t₂ ht₂))]
    [IsDiscreteValuationRing (C.X.presheaf.stalk
      (originalSurface_irreducibleFactorGlobalPoint C x₂ t₂ ht₂))]
    (hSameWeilPoint :
      originalSurface_irreducibleFactor_toSection1HeightOne
        C x₁ t₁ ht₁ =
      originalSurface_irreducibleFactor_toSection1HeightOne
        C x₂ t₂ ht₂) :
    (UniqueFactorizationMonoid.factors
      (originalSurface_canonicalVerticalEquationAt C v x₁ hx₁))
        .countP (fun s => Associated s t₁) =
    (UniqueFactorizationMonoid.factors
      (originalSurface_canonicalVerticalEquationAt C v x₂ hx₂))
        .countP (fun s => Associated s t₂) := by
  let y₁ : C.X :=
    originalSurface_irreducibleFactorGlobalPoint C x₁ t₁ ht₁
  let y₂ : C.X :=
    originalSurface_irreducibleFactorGlobalPoint C x₂ t₂ ht₂
  have hyEq : y₁ = y₂ := by
    have hv := congrArg Subtype.val hSameWeilPoint
    simpa only [
      originalSurface_irreducibleFactor_toSection1HeightOne_val]
      using hv
  obtain ⟨hy₁, hcount₁⟩ :=
    originalVerticalWeil_globalOrder_eq_canonicalFactorMultiplicity
      C v x₁ hx₁ t₁ ht₁ hf₁
  obtain ⟨hy₂, hcount₂⟩ :=
    originalVerticalWeil_globalOrder_eq_canonicalFactorMultiplicity
      C v x₂ hx₂ t₂ ht₂ hf₂
  have hOrder :
      originalVerticalWeil_globalOrder C v y₁ hy₁ =
      originalVerticalWeil_globalOrder C v y₂ hy₂ := by
    subst y₂
    have hProof : hy₁ = hy₂ := Subsingleton.elim _ _
    subst hy₂
    rfl
  have hCounts :
      ((UniqueFactorizationMonoid.factors
          (originalSurface_canonicalVerticalEquationAt C v x₁ hx₁))
          .countP (fun s => Associated s t₁) : ℕ∞) =
      ((UniqueFactorizationMonoid.factors
          (originalSurface_canonicalVerticalEquationAt C v x₂ hx₂))
          .countP (fun s => Associated s t₂) : ℕ∞) :=
    hcount₁.symm.trans (hOrder.trans hcount₂)
  exact_mod_cast hCounts

end ArithCoh.Faltings.Calculus
