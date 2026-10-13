module

public import RequestProject.Mumford.OriginalS6HeightOneAtlasReferenceScalarBisection
public import RequestProject.Mumford.OriginalS6HeightOneActualNormConjugacy

/-!
# G1.9 H11 — descend ACTUAL atlas-natural geometric norm to fixed S6 ideal lines

The new H10 theorem
 `originalOmegaHeightOnePositiveNorm_allAtlases`
proves that the TRUE original Cartier local exterior/dual
positive norm is natural under ANY two genuine omega atlases
a,b at the SAME height-one prime v.

The original S6 project needs a stronger endpoint:
the ACTUAL map on the IDENTICAL ORIGINAL localized Q2/Q1
and Q1/det(B) fractional IDEAL modules must not depend
on a chosen omega atlas. H4 constructed independent
geometric-to-ideal coordinate maps
  Source_a : exteriorPositive(a) ~= originalQ2Q1Ideal,
  Target_a : exteriorNorm(a)   ~= originalQ1OverBIdeal,
and the actual original S6 norm is DEFINED by conjugation
  N_original,a := Source_a.symm ; N_geometric,a ; Target_a.

We give the exact final algebraic descent argument, from
the two STILL-MISSING structural transport naturality
equations:

  Source_a = (source atlas change a→b) ; Source_b,
  Target_a = (target atlas change a→b) ; Target_b.

These are concrete equalities of the independent H4 maps,
NOT the desired norm map equality. Under them, the already
proved H10 geometric square forces
  N_original,a = N_original,b
as an equality of ALL R_v-linear maps on the SAME original
S6 integral ideals. The proof is by cancellation of the
actual original equivalences and maintains both inverse-duals.

The preceding `OriginalS6HeightOneAtlasReferenceScalarBisection`
has independently computed the residual determinant-coordinate
factor
    rho_v(a)/rho_v(b) = cP²/(cT*cB)
in the SAME original reference bases. The precise geometric
ingredient now needed to prove the transport premises is
    cP² = cT*cB
together with the native `detIdeal_map_basis` equality for
the ORIGINAL canonical H0 maps. Equality of the ideal
SPANS without this map-level scalar is insufficient.

This file does NOT pretend those missing premises are already
proved, and does not manufacture a global norm equivalence.
It formally isolates the last G1.9 fixed-S6-local-map gate;
the subsequent G1.10 arithmetic global descent is separate.

UNCOMPILED SOURCE CANDIDATE. No Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The ORIGINAL S6 local Q2/Q1 norm is INDEPENDENT of atlas
provided the two independently constructed H4 geometric-to-S6
integral determinant-ideal transports are natural under the REAL
H10 original chart equivalences.

In particular the hypothesis does NOT identify the desired
original norm map or supply an external Mumford isomorphism.
The entire positive norm square follows from H10 by actual
equivalence cancellation, preserving the contravariant
inverse dual on both source/target geometric determinant lines. -/
theorem originalS6HeightOnePositiveNorm_atlasIndependent_of_transports
    (hSource :
      originalPositiveNormS6SourceTransport C E a v =
        (originalHeightOnePositiveSourceAtlasTransport C E a b v).trans
          (originalPositiveNormS6SourceTransport C E b v))
    (hTarget :
      originalPositiveNormS6TargetTransport C E a v =
        (originalHeightOnePositiveTargetAtlasTransport C E a b v).trans
          (originalPositiveNormS6TargetTransport C E b v)) :
    originalS6HeightOnePositiveNormOnQuotients C E a v =
      originalS6HeightOnePositiveNormOnQuotients C E b v := by
  let Sa := originalPositiveNormS6SourceTransport C E a v
  let Sb := originalPositiveNormS6SourceTransport C E b v
  let Ta := originalPositiveNormS6TargetTransport C E a v
  let Tb := originalPositiveNormS6TargetTransport C E b v
  let U := originalHeightOnePositiveSourceAtlasTransport C E a b v
  let W := originalHeightOnePositiveTargetAtlasTransport C E a b v
  let Na := originalOmegaLocalPositiveNormExterior C E a v
  let Nb := originalOmegaLocalPositiveNormExterior C E b v
  have hs : Sa = U.trans Sb := hSource
  have ht : Ta = W.trans Tb := hTarget
  have hn : Na.trans W = U.trans Nb :=
    originalOmegaHeightOnePositiveNorm_allAtlases C E a b v
  have hSa (z : originalQ2Q1PositiveLineAtPrime v C E a) :
      Sa.symm z = U.symm (Sb.symm z) := by
    have h := LinearEquiv.congr_fun hs (Sa.symm z)
    have hh : U (Sa.symm z) = Sb.symm z := by
      apply Sb.injective
      simpa only [LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply] using h.symm
    apply U.injective
    simpa only [LinearEquiv.apply_symm_apply] using hh
  apply LinearEquiv.ext
  intro z
  change Ta (Na (Sa.symm z)) = Tb (Nb (Sb.symm z))
  calc
    Ta (Na (Sa.symm z)) =
        Tb (W (Na (U.symm (Sb.symm z)))) := by
          rw [ht, hSa]
          rfl
    _ = Tb (Nb (Sb.symm z)) := by
      congr 1
      have h := LinearEquiv.congr_fun hn
        (U.symm (Sb.symm z))
      simpa only [LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply] using h

end ArithCoh.Mumford.OriginalS6Divisor
