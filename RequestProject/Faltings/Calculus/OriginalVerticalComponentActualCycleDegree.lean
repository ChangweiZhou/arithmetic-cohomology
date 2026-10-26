module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentActualAffineCycle
public import RequestProject.Faltings.Calculus.OriginalFiniteFieldSemilocalLineDegree
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentResidueFactorization

/-!
# Actual original Cartier zero-cycle: line restriction has geometric degree

For an ACTUAL affine closed subscheme a : Z ⟶ C_v of the literal
original proper vertical component, we have already constructed:

* g := Z ⟶ Spec κ(v), an ACTUAL finite morphism (proper and affine);
* A := Γ(Z, O_Z), a finite underlying ring, including nonreduced Z;
* P := Γ(Z, a^* L), an ACTUAL invertible A-module for every line
  L on the original component C_v (via existing chart cocycles).

This module puts the genuine κ(v)-action on BOTH A and P using the
same actual ring map baseHom g : κ(v) → Γ(Z,O_Z). The algebra action on
P is its given A-module action restricted along that ring hom; the
IsScalarTower compatibility is DEFINITIONAL, not an assumed
isomorphism or unproved normalization.

The pinned Mathlib finite-field Artinian and semilocal Picard donor
therefore gives a genuine κ(v)-linear equivalence
  Γ(Z,a^*L) ≃ₗ[κ(v)] Γ(Z,O_Z),
hence equal finrank. Thus the finite Cartier cycle's section-degree
is INDEPENDENT of the particular line L, without imposing
reducedness or supplied semilocality.

This is the actual sheaf SECTIONS degree comparison. Identifying
the same sections with the derived Ext-based H^0 used in the DRR
six-term exact sequence (an H^0-vs-Gamma normalization),
and proving divisor-class generation for arbitrary line L on a
possibly singular C_v, remain separate geometric steps.

SOURCE ONLY: no Lean/Lake/kernel/CI receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- ACTUAL κ(v)-linear comparison between line-bundle global
sections on the given affine closed zero-cycle Z and the
global functions of THAT VERY SAME finite k-scheme Z.
The result is derived from the genuine original geometry and
Picard-triviality of a finite k-algebra; no invertible module,
finite algebra, or unrelated scalar action is supplied as an
extra hypothesis. -/
noncomputable def originalVerticalComponent_affineCycle_lineSectionsEquivRing
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z]
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    let P := Γ((Scheme.Modules.pullback a).obj L, ⊤)
    let rho := baseHom (a ≫ originalVerticalComponentToResidueField C x v hx)
    letI : Algebra k Γ(Z, ⊤) := rho.toAlgebra
    letI : Module k P := Module.compHom P rho
    P ≃ₗ[k] Γ(Z, ⊤) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let g := a ≫ originalVerticalComponentToResidueField C x v hx
  let A := Γ(Z, ⊤)
  let P := Γ((Scheme.Modules.pullback a).obj L, ⊤)
  let rho := baseHom g
  letI : Algebra k A := rho.toAlgebra
  letI : Module k P := Module.compHom P rho
  letI : IsScalarTower k A P := by
    apply IsScalarTower.of_algebraMap_smul
    intro r s
    rfl
  letI : Finite k := originalFinitePrime_schemeResidueFinite v
  letI : Finite A :=
    originalVerticalComponent_affineClosedCycle_sectionsFinite C x v hx Z a
  letI : Module.Finite k A := Module.Finite.of_finite
  letI : Module.Invertible A P :=
    originalVerticalComponent_affineClosedCycle_lineSections_invertible
      C x v hx Z a L hL
  exact originalFiniteField_finiteAlgebraInvertibleLinearEquiv
    (k := k) (A := A) (P := P)

/-- The actual finite Cartier zero-cycle's κ(v)-dimension is
the same for EVERY restricted genuine line sheaf as for its
structure sheaf; this is the native algebraic DEGREE
independence, including nilpotent thickenings of points. -/
theorem originalVerticalComponent_affineCycle_lineSections_finrank_eq
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z]
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    let rho := baseHom (a ≫ originalVerticalComponentToResidueField C x v hx)
    letI : Algebra k Γ(Z, ⊤) := rho.toAlgebra
    letI : Module k Γ((Scheme.Modules.pullback a).obj L, ⊤) :=
      Module.compHom Γ((Scheme.Modules.pullback a).obj L, ⊤) rho
    Module.finrank k Γ((Scheme.Modules.pullback a).obj L, ⊤) =
      Module.finrank k Γ(Z, ⊤) := by
  letI : Algebra ((Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v))
      Γ(Z, ⊤) :=
    (baseHom (a ≫ originalVerticalComponentToResidueField C x v hx)).toAlgebra
  letI : Module ((Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v))
      Γ((Scheme.Modules.pullback a).obj L, ⊤) :=
    Module.compHom _ (baseHom (a ≫ originalVerticalComponentToResidueField C x v hx))
  exact (originalVerticalComponent_affineCycle_lineSectionsEquivRing
    C x v hx Z a L hL).finrank_eq

end ArithCoh.Faltings.Calculus
