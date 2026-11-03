module

public import RequestProject.Mumford.OriginalS6NativeLocalBasisScalarTransport
public import RequestProject.Mumford.OriginalS6FixedFinDeterminantTransition
public import RequestProject.Mumford.OriginalS6HeightOneGeometricFrameTransitionSquare
public import RequestProject.Mumford.OriginalS6HeightOneAtlasReferenceScalarBisection

/-!
# H13: genuine original Cartier Q1/Q2/B K-reference transition from exterior frames

The H11 genuine normalized finite-flat norm square gave
  cT_geom*cB_geom = cP_geom²
in the actual arithmetic local ring R_v. Independently,
the original S6 fixed global K-reference basis computations
defined nonzero atlas-change scalars cT_S6,cP_S6,cB_S6.

H12 found and repaired a previously untracked finite-index
permutation issue in those scalars. H13 then proved the
NATIVE S6 H0-to-Cartier chart maps commute with arbitrary
original omega/omega² atlas changes and lifted that fact
to a genuine original K-linear generic basis diagram.

The immediately preceding new module now proves the EXACT
determinant scalar identity for such a diagram:

  detScalar(b_a^K,b_b^K,id_K)
     = algebraMap(R_v,K)(geometric exterior transition).

Here it is specialized to the ACTUAL original Cartier:
* P_v = the real omega|E coefficient sections, with
  original S6 Q1 H0 K-reference basis;
* T_v = the real omega²|E coefficient sections, with
  original S6 Q2 H0 K-reference basis;
* B_v = the SAME original Cartier finite algebra at
  the SAME height-one prime, with original B reference.

These are the original H11 scalars cP,cT,cB, not new
invented normalization factors. All rank/order signs
are fixed by the repaired `canonicalReferenceIndexEquiv`.

The result transfers the TRUE R_v geometric quadratic
identity via the canonical algebra map R_v→K:

                     cP_S6² = cT_S6*cB_S6.

Then H11's exact iff criterion yields literal equality
of the original S6 rho_v reference-coordinate factor
between arbitrary original omega atlases, rather than
only equivalence of the fractional ideals modulo units.

This closes the scalar part of G1.9 only at SOURCE level.
The independent H4 geometric-to-original-S6 positive
source/target determinant-ideal transports still need
map-level naturality before equality of the COMPLETE
localized original S6 positive norm maps follows.
G1.10 GLOBAL Dedekind patching remains a separate gate.

NO Lean/Lake compilation, Actions/CI, or axiom audit.
All declarations remain uncompiled proof candidates.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

private abbrev S := Localization.AtPrime v.asIdeal

/-- The ACTUAL original Q1 K-determinant atlas transition is
precisely the S→K image of the original localized P_v
exterior frame-change scalar. No untracked finite-index
permutation or arbitrary H0 map. -/
theorem originalOmegaQ1AtlasChangeScalar_eq_geom :
    originalOmegaQ1AtlasChangeScalar v C E a b =
    algebraMap (S v) K
      (frameTransitionScalar
        (detCoordinate (originalPOverLocalB_basis C E a v))
        (detCoordinate (originalPOverLocalB_basis C E b v))
        (exteriorMapEquiv
          (Module.finrank (S v) (originalBAtPrime C E a v))
          ((originalOmegaHeightOneAtlasChange C E a b v)
            .restrictScalars (S v)))) := by
  let Ha := originalOmegaH0ToLocalAlgebraSections C E a v
  let Hb := originalOmegaH0ToLocalAlgebraSections C E b v
  let u := originalOmegaHeightOneAtlasChange C E a b v
  have hn := originalOmegaNativeH0Local_natural v C E a b
  have he : Ha.symm = u.trans Hb.symm := by
    apply LinearEquiv.ext
    intro z
    apply Hb.injective
    have hh := LinearEquiv.congr_fun hn (Ha.symm z)
    simpa only [LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply] using hh.symm
  rw [originalOmegaQ1AtlasChangeScalar_eq_det]
  exact originalS6LocalIntegralBasisK_transition v
    (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)
    (originalPOverLocalB C E a v)
    (originalPOverLocalB C E b v)
    Ha.symm Hb.symm (u.restrictScalars (S v)) he
    (originalPOverLocalB_basis C E a v)
    (originalPOverLocalB_basis C E b v)

/-- The SAME original S6 Q2 K-reference basis transition
is exactly the S→K image of the geometric omega²
local coefficient exterior frame transition. -/
theorem originalOmegaSquaredQ2AtlasChangeScalar_eq_geom :
    originalOmegaSquaredQ2AtlasChangeScalar v C E a b =
    algebraMap (S v) K
      (frameTransitionScalar
        (detCoordinate (originalTOverLocalB_basis C E a v))
        (detCoordinate (originalTOverLocalB_basis C E b v))
        (exteriorMapEquiv
          (Module.finrank (S v) (originalBAtPrime C E a v))
          ((originalOmegaSquaredHeightOneAtlasChange C E a b v)
            .restrictScalars (S v)))) := by
  let Ha := originalOmegaSquaredH0ToLocalAlgebraSections C E a v
  let Hb := originalOmegaSquaredH0ToLocalAlgebraSections C E b v
  let u := originalOmegaSquaredHeightOneAtlasChange C E a b v
  have hn := originalOmegaSquaredNativeH0Local_natural v C E a b
  have he : Ha.symm = u.trans Hb.symm := by
    apply LinearEquiv.ext
    intro z
    apply Hb.injective
    have hh := LinearEquiv.congr_fun hn (Ha.symm z)
    simpa only [LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply] using hh.symm
  rw [originalOmegaSquaredQ2AtlasChangeScalar_eq_det]
  exact originalS6LocalIntegralBasisK_transition v
    (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)
    (originalTOverLocalB C E a v)
    (originalTOverLocalB C E b v)
    Ha.symm Hb.symm (u.restrictScalars (S v)) he
    (originalTOverLocalB_basis C E a v)
    (originalTOverLocalB_basis C E b v)

/-- The finite Cartier algebra B is unchanged by original
omega atlas changes. Its original S6 K-reference transition
is the actual B_v basis transition under the IDENTITY
algebra map, again without a separately chosen scalar. -/
theorem originalCartierBAtlasChangeScalar_eq_geom :
    originalCartierBAtlasChangeScalar v C E a b =
    algebraMap (S v) K
      (frameTransitionScalar
        (detCoordinate (originalBAtPrime_basis C E a v))
        (detCoordinate (originalBAtPrime_basis C E b v))
        (LinearEquiv.refl (S v)
          (⋀[S v]^(Module.finrank (S v)
            (originalBAtPrime C E a v))
              (originalBAtPrime C E a v)))) := by
  rw [originalCartierBAtlasChangeScalar_eq_det]
  exact originalS6LocalIntegralBasisK_transition v
    Γ(E.D, ⊤)
    (originalBAtPrime C E a v)
    (originalBAtPrime C E b v)
    (LinearEquiv.refl (S v) _)
    (LinearEquiv.refl (S v) _)
    (LinearEquiv.refl (S v) _) rfl
    (originalBAtPrime_basis C E a v)
    (originalBAtPrime_basis C E b v)

/-- **FIXED ORIGINAL S6 quadratic normalization at ALL atlases.**
The actual original height-one local finite-flat norm square
enforces cP²=cT*cB in the UNCHANGED original K-reference bases.
Its geometric proof and semilinear basis transport are
independent of any assumed equality of norm maps. -/
theorem originalS6AtlasReferenceScalar_square :
    (originalOmegaQ1AtlasChangeScalar v C E a b)^2 =
      originalOmegaSquaredQ2AtlasChangeScalar v C E a b *
        originalCartierBAtlasChangeScalar v C E a b := by
  have hGeom := originalOmegaHeightOneGeometricFrameTransition_square
    C E a b v
  have h := congrArg (algebraMap (S v) K) hGeom
  rw [originalOmegaQ1AtlasChangeScalar_eq_geom v C E a b,
    originalOmegaSquaredQ2AtlasChangeScalar_eq_geom v C E a b,
    originalCartierBAtlasChangeScalar_eq_geom v C E a b]
  simpa only [map_mul, map_pow] using h.symm

/-- Consequently the SAME original local positive norm
coordinate factor rho_v, measured in the FIXED original
S6 quotient reference bases, is independent of ANY choice
of affine omega atlas a,b at source level. -/
theorem originalOmegaLocalPositiveNormScalar_allAtlases :
    originalOmegaLocalPositiveNormScalar v C E a =
      originalOmegaLocalPositiveNormScalar v C E b :=
  originalOmegaLocalPositiveNormScalar_atlasIndependent_of_square
    v C E a b (originalS6AtlasReferenceScalar_square v C E a b)

end ArithCoh.Mumford.OriginalS6Divisor
