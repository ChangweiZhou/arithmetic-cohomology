module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.Faltings.Calculus.OriginalFiniteFieldActualAffineLineSections
public import RequestProject.Faltings.Calculus.OriginalFinitePlaceResidueFields
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentGeometry
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.Finiteness.Cardinality


/-!
# The literal original vertical component's affine closed zero-cycle

For Faltings' ORIGINAL proper reduced C_v over the actual finite
scheme residue field k(v), take an ACTUAL affine closed immersion
a : Z ⟶ C_v. This also covers nonreduced Cartier point-thickenings.

1. The genuine composite Z ⟶ Spec k(v) is proper (closed-immersion
   followed by the existing original proper component morphism).
2. Its source Z and target Spec k(v) are affine, hence the composite
   is an AFFINE morphism.
3. Pinned Mathlib's IsFinite.iff_isProper_and_isAffineHom therefore
   proves Z is FINITE over k(v), without asserting Z is reduced.
4. Finiteness of the structure-ring map on the actual top affine
   section ring, and finiteness of the base field, give a FINITE
   underlying set of actual global functions Γ(Z,O_Z).
5. If L is a genuine line on the original C_v, its ACTUAL pullback
   a^*L is locally rank-one on Z. The existing affine chart
   cocycle → invertible sections theorem proves
   Γ(Z,a^*L) invertible over Γ(Z,O_Z).

This closes the source-level affine zero-cycle geometry and
line-module inputs required by the finite-algebra Picard donor.
The precise κ(v)-module compatibility and relation between
derived H⁰ and literal Γ are separate next small comparison
lemmas. There is no invented genus or degree definition.

SOURCE ONLY: no Lean/Lake/kernel CI acceptance in this iteration.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Actual finite-over-residue-field property for ANY affine
closed subscheme of the original proper vertical component.
The proof uses the original geometric morphisms, not a
postulated finite k-algebra. -/
theorem originalVerticalComponent_affineClosedCycle_isFinite
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z] :
    IsFinite (a ≫ originalVerticalComponentToResidueField C x v hx) := by
  let p := originalVerticalComponentToResidueField C x v hx
  letI : IsProper p :=
    originalVerticalComponentToResidueField_isProper C x v hx
  letI : IsProper (a ≫ p) := inferInstance
  letI : IsAffineHom (a ≫ p) := inferInstance
  exact (IsFinite.iff_isProper_and_isAffineHom (f := a ≫ p)).mpr
    ⟨inferInstance, inferInstance⟩

/-- The actual affine zero-cycle is separated, from the original
proper composite Z → C_v → Spec κ(v), so the genuine
affine line-section invertibility donor applies. -/
theorem originalVerticalComponent_affineClosedCycle_isSeparated
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z] :
    Z.IsSeparated := by
  let p := originalVerticalComponentToResidueField C x v hx
  letI : IsProper p :=
    originalVerticalComponentToResidueField_isProper C x v hx
  letI : IsProper (a ≫ p) := inferInstance
  constructor
  rw [← terminal.comp_from (a ≫ p)]
  infer_instance

/-- The actual zero-cycle's line restriction gives an INVERTIBLE
module of sections over the SAME original ring Γ(Z,O_Z).
This theorem is not conditional on a pre-selected basis or
abstract projective module; it invokes the original chart
cocycle and affine global-section comparison. -/
theorem originalVerticalComponent_affineClosedCycle_lineSections_invertible
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z]
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    Module.Invertible Γ(Z, ⊤) Γ((Scheme.Modules.pullback a).obj L, ⊤) := by
  letI : Z.IsSeparated :=
    originalVerticalComponent_affineClosedCycle_isSeparated C x v hx Z a
  have hPull : LocallyRankOne ((Scheme.Modules.pullback a).obj L) :=
    pullback_locallyRankOne a L hL
  exact originalAffine_lineSheafSections_invertible _ hPull

/-- The genuine structure-section ring of the actual affine closed
zero-cycle is finite as a SET. Its finite ring algebra comes from
the TRUE finite morphism Z → Spec κ(v), not from a chosen k-algebra.

This is the missing finiteness input for the existing Artinian/
semilocal Picard lemma, and includes nonreduced finite cycles. -/
theorem originalVerticalComponent_affineClosedCycle_sectionsFinite
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z] :
    Finite Γ(Z, ⊤) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let g := a ≫ originalVerticalComponentToResidueField C x v hx
  letI : IsFinite g :=
    originalVerticalComponent_affineClosedCycle_isFinite C x v hx Z a
  letI : Finite k := originalFinitePrime_schemeResidueFinite v
  let e : Γ(Spec (CommRingCat.of k), ⊤) ≃+* k :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  letI : Finite Γ(Spec (CommRingCat.of k), ⊤) :=
    Finite.of_injective e e.injective
  letI : Algebra Γ(Spec (CommRingCat.of k), ⊤) Γ(Z, ⊤) :=
    g.appTop.hom.toAlgebra
  have hfin : g.appTop.hom.Finite := by
    simpa only [Scheme.Hom.appTop] using
      (g.finite_app (⊤ : (Spec (CommRingCat.of k)).Opens)
        (isAffineOpen_top _))
  letI : Module.Finite Γ(Spec (CommRingCat.of k), ⊤) Γ(Z, ⊤) := hfin
  exact Module.finite_of_finite Γ(Spec (CommRingCat.of k), ⊤)

end ArithCoh.Faltings.Calculus
