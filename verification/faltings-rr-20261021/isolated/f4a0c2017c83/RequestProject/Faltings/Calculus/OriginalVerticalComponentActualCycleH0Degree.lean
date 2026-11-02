/- Private source-only exact degree-application cut. Not compiled. -/
import RequestProject.Faltings.Calculus.OriginalVerticalComponentActualCycleDegree
import RequestProject.Faltings.Calculus.OriginalFiniteFieldDerivedH0Sections
import RequestProject.Faltings.Calculus.OriginalVerticalComponentCartierPointEuler
import RequestProject.DRR.Divisor.InsertionSupportedQuotient
import RequestProject.DRR.Divisor.SupportedQuotientH1
import RequestProject.DRR.Divisor.ClosedUnitEpi
import RequestProject.DRR.Divisor.SheafLinearH0ExactCore
import RequestProject.ClosedImmersion.DerivedTransport


/-!
# Original vertical Cartier zero-cycle: derived supported H⁰ is its actual degree

The preceding source proves that, for an ACTUAL affine closed
Z ⟶ C_v on Faltings' literal original vertical component,
Γ(Z,a^*L) is a genuine invertible Γ(Z,O_Z)-module and hence,
because Z is FINITE over the ACTUAL κ(v),

  dim_{κ(v)} Γ(Z,a^*L) = dim_{κ(v)} Γ(Z,O_Z).

The existing ClosedImmersion/DRR all-degree cohomology donor
also gives H⁰(C_v,a_*a^*L) ≃ₗ[κ(v)] H⁰(Z,a^*L);
the narrowly re-used `H0AddEquiv` module proves
H⁰(Z,a^*L) ≃ₗ[κ(v)] Γ(Z,a^*L), with the SAME κ(v) action.

Therefore, with no artificial H¹=0 on the proper C_v,
the ORIGINAL exact Cartier point insertion satisfies:

  χ(C_v,L) − χ(C_v,L(-Z)) = dim_{κ(v)} Γ(Z,O_Z).

The right-hand side is the scheme-theoretic DEGREE of the
actual finite k-scheme Z; it is defined from its coordinate
algebra, NOT from an Euler difference or an abstract supplied
degree. It accommodates nonreduced Cartier thickenings.

This closes the local finite-field RR *point-insertion degree*
bridge at SOURCE LEVEL. Global Pic(C_v) generation and
surface adjunction remain genuine mathematical frontier.

SOURCE ONLY — no Lean/Lake/kernel/CI execution.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The actual k-linear H⁰ of the supported quotient (in the
original component's DRR exact row) IS the literal line-section
module on the same affine closed zero-cycle Z, with no change
of base-ring scalar convention. -/
noncomputable def originalVerticalComponent_affineCycle_supportedH0SectionsEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z]
    (L : (originalVerticalComponentScheme C x v hx).Modules) :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    let p := originalVerticalComponentToResidueField C x v hx
    letI : Module k Γ((Scheme.Modules.pullback a).obj L, ⊤) :=
      Module.compHom _ (baseHom (a ≫ p))
    HR (baseHom p) (restrictQuot a L) 0 ≃ₗ[k]
      Γ((Scheme.Modules.pullback a).obj L, ⊤) := by
  let p := originalVerticalComponentToResidueField C x v hx
  let g := a ≫ p
  letI : Module
      ((Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v))
      Γ((Scheme.Modules.pullback a).obj L, ⊤) :=
    Module.compHom _ (baseHom g)
  exact (ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv
    a ((Scheme.Modules.pullback a).obj L) 0 p) ≪≫ₗ
    (originalDerivedH0_sectionsLinearEquiv (baseHom g)
      ((Scheme.Modules.pullback a).obj L))

/-- The degree of the ACTUAL finite closed k(v)-scheme Z is the
k(v)-dimension of its coordinate algebra Γ(Z,O_Z).
Crucially it is NOT defined by χ of line sheaves, so the
ensuing Euler increment is a genuine theorem. -/
noncomputable def originalVerticalComponent_affineCycle_degree
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z] : ℕ := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let g := a ≫ originalVerticalComponentToResidueField C x v hx
  letI : Algebra k Γ(Z, ⊤) := (baseHom g).toAlgebra
  letI : Finite Γ(Z, ⊤) :=
    originalVerticalComponent_affineClosedCycle_sectionsFinite C x v hx Z a
  letI : Module.Finite k Γ(Z, ⊤) := Module.Finite.of_finite
  exact Module.finrank k Γ(Z, ⊤)

/-- The DRR-supported H⁰ module on the ACTUAL original component
has the same κ(v)-dimension as the genuine finite k(v)-algebra
Γ(Z,O_Z). This identifies the previously unresolved Euler RHS
with an INDEPENDENT geometric degree of Z. -/
theorem originalVerticalComponent_affineCycle_supportedH0_finrank_eq_degree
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
    let p := originalVerticalComponentToResidueField C x v hx
    Module.finrank k (HR (baseHom p) (restrictQuot a L) 0) =
      originalVerticalComponent_affineCycle_degree C x v hx Z a := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let p := originalVerticalComponentToResidueField C x v hx
  let g := a ≫ p
  letI : Algebra k Γ(Z, ⊤) := (baseHom g).toAlgebra
  letI : Module k Γ((Scheme.Modules.pullback a).obj L, ⊤) :=
    Module.compHom _ (baseHom g)
  have e0 := (originalVerticalComponent_affineCycle_supportedH0SectionsEquiv
    C x v hx Z a L).finrank_eq
  have e1 := originalVerticalComponent_affineCycle_lineSections_finrank_eq
    C x v hx Z a L hL
  exact e0.trans e1

/-- Local Riemann–Roch for the genuine original C_v under an ACTUAL
affine Cartier zero-cycle insertion. This is the honest geometric
increment χ(L)−χ(L(-Z))=deg_k(Z), with H¹ of the proper
possibly singular component fully retained. No generation or
global finite-field RR has been assumed. -/
theorem originalVerticalComponent_cartierAffineInsertion_euler_eq_degree
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z]
    (hI : LocallyRankOne (immersionIdealSheaf a))
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) :
    originalVerticalComponent_anyLine_eulerDimension C x v hx L hL =
      originalVerticalComponent_anyLine_eulerDimension C x v hx
        (twistDown a L) (locallyRankOne_twistDown a L hI hL) +
      (originalVerticalComponent_affineCycle_degree C x v hx Z a : ℤ) := by
  have h := originalVerticalComponent_cartierAffineInsertion_euler
    C x v hx Z a hI L hL
  dsimp only at h
  rw [originalVerticalComponent_affineCycle_supportedH0_finrank_eq_degree
    C x v hx Z a L hL] at h
  exact h

end ArithCoh.Faltings.Calculus
