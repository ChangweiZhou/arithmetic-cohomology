module

public import RequestProject.Mumford.OriginalS6HeightOneActualSectionLattice
public import RequestProject.Mumford.OriginalS6DeterminantScalarExtension

/-!
# LOCAL determinant ideals of ACTUAL Cartier P'_v,T'_v = localized ORIGINAL Q1,Q2

This completes the exact determinant-ideal *lattice identification*
portion of Mumford Gate G1.8 at the level of uncompiled Lean sources.

Previous concrete geometric modules constructed for EACH height-one
prime v of the ORIGINAL arithmetic base R = O_K:
  * the actual localized divisor algebra B_v;
  * its true invertible omega coefficient module P'_v;
  * the true product omega² coefficient module T'_v;
  * the genuine B_v-linear geometric multiplication;
  * the direct S_v-linear equivalences
       F_v tensor_Sv P'_v ~= K tensor_R H0(E,omega|E),
       F_v tensor_Sv T'_v ~= K tensor_R H0(E,omega²|E);
  * equality of the images of their ENTIRE canonical local
    lattices with the scalar extensions of the original S6
    H0 lattices, proven from actual geometric section maps.

Now use the repository's original signed S6 determinant data
`originalQuotientH0Data C E ...`, with its LITERAL p.basis
and p.lattice (not an auxiliary K-basis), together with
`detIdeal_scalarExtension`.

The resulting equalities are

  detIdeal_(S_v) (originalQ1.basis)
    (eP_v(canLattice_(S_v) P'_v))
       = span_(S_v)(original Q1),

  detIdeal_(S_v) (originalQ2.basis)
    (eT_v(canLattice_(S_v) T'_v))
       = span_(S_v)(original Q2).

These are **equalities of actual S_v-submodules of the SAME
original K**, not statements only in Pic(R) or after forgetting
a determinant normalization.

This does not *yet* assert that the earlier locally constructed
positive norm isomorphism (whose reference bases live in F_v)
equals the ratio of these K-reference determinant coordinates.
That comparison requires semilinear determinant/basis transport
and the exact cancellation of its scalar factors. The resulting
local maps must then glue independently of v, the omega atlas,
and the canonical divisor presentation to give a global norm
line equivalence. Mumford-13 and Quillen metrics remain open.

SOURCE CANDIDATE ONLY. No Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

private abbrev S := Localization.AtPrime v.asIdeal
private abbrev F := FractionRing (S v)

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- EXACT determinant-ideal identity for the ACTUAL localized
original Cartier omega|E coefficient module P'_v, in the
original S6 Q1 reference basis. No generic scaling or Picard
identification is used. -/
theorem originalOmegaActualQ1DetIdeal_heightOne :
    let M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0
    let p := originalQuotientH0Data C E
      (omegaLine C).sheaf (omegaLine C).rankOne
    letI := originalGenericLocalModule v M
    detIdeal p.basis
      ((canLattice (S v) (F v)
        (originalPOverLocalB C E a v)).map
        (originalOmegaActualLocalCoeffGeneric v C E a).toLinearMap) =
    Submodule.span (S v)
      ((omegaDivisorQuotient C E : Submodule (𝓞 K) K) : Set K) := by
  let M := HR (baseHom (E.ι ≫ C.f))
    ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0
  let p := originalQuotientH0Data C E
    (omegaLine C).sheaf (omegaLine C).rankOne
  letI := originalGenericLocalModule v M
  letI : IsScalarTower (S v) K (K ⊗[𝓞 K] M) :=
    originalGenericLocal_tower v M
  letI : IsScalarTower (𝓞 K) (S v) (K ⊗[𝓞 K] M) :=
    originalGenericArithmeticLocal_tower v M
  calc
    detIdeal p.basis
      ((canLattice (S v) (F v)
        (originalPOverLocalB C E a v)).map
        (originalOmegaActualLocalCoeffGeneric v C E a).toLinearMap) =
      detIdeal p.basis
        (Submodule.span (S v)
          (canLattice (𝓞 K) K M : Set (K ⊗[𝓞 K] M))) := by
            rw [originalOmegaActualLocalCoeff_canLattice]
    _ = Submodule.span (S v)
       ((p.lattice : Submodule (𝓞 K) K) : Set K) :=
        originalS6DetIdeal_scalarExtended (S := S v) p
    _ = Submodule.span (S v)
      ((omegaDivisorQuotient C E : Submodule (𝓞 K) K) : Set K) := by
        rw [omegaQuotient_eq_originalS6H0Data]

/-- The EXACT original S6 Q2 analog for the ACTUAL
localized omega²|E coefficient module T'_v and its SAME
original global p.basis. This is equality of local
determinant ideals *including* the original coordinate. -/
theorem originalOmegaSquaredActualQ2DetIdeal_heightOne :
    let M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0
    let p := originalQuotientH0Data C E
      (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C)
    letI := originalGenericLocalModule v M
    detIdeal p.basis
      ((canLattice (S v) (F v)
        (originalTOverLocalB C E a v)).map
        (originalOmegaSquaredActualLocalCoeffGeneric v C E a).toLinearMap) =
    Submodule.span (S v)
      ((omegaSquaredDivisorQuotient C E : Submodule (𝓞 K) K) : Set K) := by
  let M := HR (baseHom (E.ι ≫ C.f))
    ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0
  let p := originalQuotientH0Data C E
    (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C)
  letI := originalGenericLocalModule v M
  letI : IsScalarTower (S v) K (K ⊗[𝓞 K] M) :=
    originalGenericLocal_tower v M
  letI : IsScalarTower (𝓞 K) (S v) (K ⊗[𝓞 K] M) :=
    originalGenericArithmeticLocal_tower v M
  calc
    detIdeal p.basis
      ((canLattice (S v) (F v)
        (originalTOverLocalB C E a v)).map
        (originalOmegaSquaredActualLocalCoeffGeneric v C E a).toLinearMap) =
      detIdeal p.basis
        (Submodule.span (S v)
          (canLattice (𝓞 K) K M : Set (K ⊗[𝓞 K] M))) := by
            rw [originalOmegaSquaredActualLocalCoeff_canLattice]
    _ = Submodule.span (S v)
       ((p.lattice : Submodule (𝓞 K) K) : Set K) :=
        originalS6DetIdeal_scalarExtended (S := S v) p
    _ = Submodule.span (S v)
      ((omegaSquaredDivisorQuotient C E : Submodule (𝓞 K) K) : Set K) := by
        rw [omegaSquaredQuotient_eq_originalS6H0Data]

end ArithCoh.Mumford.OriginalS6Divisor
