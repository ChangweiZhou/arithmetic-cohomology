module

public import RequestProject.Mumford.OriginalS6CartierOmegaOuterCanonicalArrow
public import RequestProject.Mumford.OriginalS6CartierOmegaSquaredOuterCanonicalArrow
public import RequestProject.Mumford.OriginalS6OuterChartMultiplication

/-!
# G1.9 — the H7 actual Cartier multiplication outer squares are CANONICAL

The previous new sheaf-level work proved, separately for the
original omega and its ACTUAL tensor square, that all FOUR
componentwise original Cartier E refinement morphisms
(a→left,b→right, omega and omega²) coincide exactly with
the ORIGINAL canonical sheaf atlas-change morphisms.

The original S6 determinant/norm consumer does not operate
directly on the sheaf hom, but on the actual
`RestrictScalars(O_K,B,Gamma(Chart,top))` B-modules.
This file specializes the four sheaf-arrow identities to
their ACTUAL B-linear global section maps, not a chosen
map between isomorphic quotient determinant lines.

It then reuses the H7 WHOLE B-linear tensor multiplication
identities, whose proofs reduce to
`res(s*t)=res(s)*res(t)` on true original Cartier
chart sections, and substitutes the four now-identified
canonical atlas arrows.

Both outcomes are complete ORIGINAL B-linear
multiplication NATURALITY squares:

   m_a ; omegaSquaredAtlasSectionChange(a,left)
     = tensor(omegaAtlasSectionChange(a,left),
              omegaAtlasSectionChange(a,left)) ; m_left,

and identically for independently chosen
   b→right(a,b).

There is no hypothesis that the desired naturality square
commutes: it is derived by combining true original sheaf
tensor/pullback refinement, native H0 sections and
actual chart-section multiplication.

These squares are the precise B-linear hypotheses consumed
by the already proved `extendedInsertion_multiplication_square`
to obtain original height-one B_v-positive norm maps, with
correct square/inverse-dual factor orientation.

The middle same-cover original framed gauge/canonical sheaf
arrow comparison is still separate. So are fixed original S6
δ-coordinate atlas gluing, global finite-flat norm descent,
Mumford-13 and metrics.

SOURCE CANDIDATES ONLY; no Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance curveSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

local instance coeffAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

/-- The FIRST original Cartier omega H7 section restriction
is literally the original S6 CANONICAL B-linear omega
atlas-change equivalence. No abstract line map. -/
theorem originalOmegaLeftChartRestriction_eq_atlasSections :
    (originalOmegaLeftChartRestriction C E a b) =
      (originalOmegaAtlasSectionChange C E a
        (twoAtlasLeftAffineFrames C a b)).toLinearMap := by
  apply LinearMap.ext
  intro s
  have h := congrArg
    (fun φ : chartModule (originalDivisorOpens C E a)
      (originalOmegaCocycle C E a) ⟶
      chartModule (originalDivisorOpens C E
        (twoAtlasLeftAffineFrames C a b))
        (originalOmegaCocycle C E
          (twoAtlasLeftAffineFrames C a b)) => φ.app ⊤ s)
    (originalOmegaLeftCartierRestriction_eq_atlasSheaf C E a b)
  change
    originalOmegaLeftChartRestriction C E a b s =
      originalOmegaAtlasSectionChange C E a
        (twoAtlasLeftAffineFrames C a b) s at h
  exact h

/-- The independent original Cartier omega b→right
restriction is also its canonical sheaf-induced B-linear
atlas change in the original S6 convention. -/
theorem originalOmegaRightChartRestriction_eq_atlasSections :
    (originalOmegaRightChartRestriction C E a b) =
      (originalOmegaAtlasSectionChange C E b
        (twoAtlasRightAffineFrames C a b)).toLinearMap := by
  apply LinearMap.ext
  intro s
  have h := congrArg
    (fun φ : chartModule (originalDivisorOpens C E b)
      (originalOmegaCocycle C E b) ⟶
      chartModule (originalDivisorOpens C E
        (twoAtlasRightAffineFrames C a b))
        (originalOmegaCocycle C E
          (twoAtlasRightAffineFrames C a b)) => φ.app ⊤ s)
    (originalOmegaRightCartierRestriction_eq_atlasSheaf C E a b)
  change
    originalOmegaRightChartRestriction C E a b s =
      originalOmegaAtlasSectionChange C E b
        (twoAtlasRightAffineFrames C a b) s at h
  exact h

/-- The actual original S6 omega² a-left coefficient
restriction is precisely its canonical original B-linear
SQUARED atlas-change map, with actual sheafTensorIso
normalization (not merely squared transition functions). -/
theorem originalOmegaSquaredLeftChartRestriction_eq_atlasSections :
    (originalOmegaSquaredLeftChartRestriction C E a b) =
      (originalOmegaSquaredAtlasSectionChange C E a
        (twoAtlasLeftAffineFrames C a b)).toLinearMap := by
  apply LinearMap.ext
  intro s
  have h := congrArg
    (fun φ : chartModule (originalDivisorOpens C E a)
      (originalOmegaSquaredCocycle C E a) ⟶
      chartModule (originalDivisorOpens C E
        (twoAtlasLeftAffineFrames C a b))
        (originalOmegaSquaredCocycle C E
          (twoAtlasLeftAffineFrames C a b)) => φ.app ⊤ s)
    (originalOmegaSquaredLeftCartierRestriction_eq_atlasSheaf C E a b)
  change
    originalOmegaSquaredLeftChartRestriction C E a b s =
      originalOmegaSquaredAtlasSectionChange C E a
        (twoAtlasLeftAffineFrames C a b) s at h
  exact h

/-- The independent original S6 omega² b→right coefficient
restriction likewise agrees with the canonical B-linear
squared-sheaf chart presentation change on the SAME E. -/
theorem originalOmegaSquaredRightChartRestriction_eq_atlasSections :
    (originalOmegaSquaredRightChartRestriction C E a b) =
      (originalOmegaSquaredAtlasSectionChange C E b
        (twoAtlasRightAffineFrames C a b)).toLinearMap := by
  apply LinearMap.ext
  intro s
  have h := congrArg
    (fun φ : chartModule (originalDivisorOpens C E b)
      (originalOmegaSquaredCocycle C E b) ⟶
      chartModule (originalDivisorOpens C E
        (twoAtlasRightAffineFrames C a b))
        (originalOmegaSquaredCocycle C E
          (twoAtlasRightAffineFrames C a b)) => φ.app ⊤ s)
    (originalOmegaSquaredRightCartierRestriction_eq_atlasSheaf C E a b)
  change
    originalOmegaSquaredRightChartRestriction C E a b s =
      originalOmegaSquaredAtlasSectionChange C E b
        (twoAtlasRightAffineFrames C a b) s at h
  exact h

/-- **FIRST original S6 CANONICAL OUTER multiplication square**
on the actual original finite Cartier divisor:
omega² change follows from tensoring the very same
omega sheaf change twice, with the original S6
normalized multiplication map in both chart presentations.
No equality of desired norm lines enters. -/
theorem originalOmegaLeftCanonicalAtlasMultiplication_square :
    (originalOmegaChartMultiplication C E a).trans
      (originalOmegaSquaredAtlasSectionChange C E a
        (twoAtlasLeftAffineFrames C a b)) =
    (TensorProduct.congr
      (originalOmegaAtlasSectionChange C E a
        (twoAtlasLeftAffineFrames C a b))
      (originalOmegaAtlasSectionChange C E a
        (twoAtlasLeftAffineFrames C a b))).trans
      (originalOmegaChartMultiplication C E
        (twoAtlasLeftAffineFrames C a b)) := by
  apply LinearEquiv.ext
  intro z
  have h := LinearMap.congr_fun
    (originalOmegaLeftChartRestriction_linearSquare C E a b) z
  rw [originalOmegaLeftChartRestriction_eq_atlasSections,
    originalOmegaSquaredLeftChartRestriction_eq_atlasSections] at h
  simpa only [LinearMap.comp_apply, LinearEquiv.trans_apply,
    LinearEquiv.coe_coe] using h

/-- **SECOND canonical original S6 OUTER multiplication square**.
It is independent of the first atlas's choice of frames and
holds on the actual b→right Cartier chart modules. -/
theorem originalOmegaRightCanonicalAtlasMultiplication_square :
    (originalOmegaChartMultiplication C E b).trans
      (originalOmegaSquaredAtlasSectionChange C E b
        (twoAtlasRightAffineFrames C a b)) =
    (TensorProduct.congr
      (originalOmegaAtlasSectionChange C E b
        (twoAtlasRightAffineFrames C a b))
      (originalOmegaAtlasSectionChange C E b
        (twoAtlasRightAffineFrames C a b))).trans
      (originalOmegaChartMultiplication C E
        (twoAtlasRightAffineFrames C a b)) := by
  apply LinearEquiv.ext
  intro z
  have h := LinearMap.congr_fun
    (originalOmegaRightChartRestriction_linearSquare C E a b) z
  rw [originalOmegaRightChartRestriction_eq_atlasSections,
    originalOmegaSquaredRightChartRestriction_eq_atlasSections] at h
  simpa only [LinearMap.comp_apply, LinearEquiv.trans_apply,
    LinearEquiv.coe_coe] using h

end ArithCoh.Mumford.OriginalS6Divisor
