module

public import RequestProject.Mumford.OriginalS6HeightOneAtlasChangeGroupoid
public import RequestProject.Mumford.OriginalS6CanonicalDivisorNormInput
public import RequestProject.DRR.Divisor.AffineChartSections

/-!
# G1.9: original atlas section maps are forced by ONE intrinsic sheaf

The preceding G1.9 work constructed height-one B_v-linear chart changes
for arbitrary original omega atlases a,b.  The obstruction is to ensure
that those chart arrows are the true restriction of ONE original sheaf,
rather than an independent family of gauge maps.

Here we prove the comparison at the level of the native
`appLinearEquiv` on actual module-sheaf global sections:

For any two genuine isomorphisms
    f : L ≅ Chart(a),   g : L ≅ Chart(b),
the resulting section equivalence of f.symm ≫ g is EXACTLY
    (appLinearEquiv f).symm ; (appLinearEquiv g).

In particular, if an intrinsic section x of the original
restricted omega or omega-squared sheaf is expressed in a's
coordinates, the original atlas section arrow takes it to the
coordinates of THE SAME x in b.  This fixes all original section
scalars before determinants and does not assume a norm square.

We then instantiate this for the ACTUAL original dualizing sheaf
and its tensor square on the SAME finite-flat Cartier divisor E.
The outer maps a -> mixed(a,b) and mixed'(a,b) -> b in G1.9
are therefore genuine changes of coordinates of the same
intrinsic global section.

This module is still only the SHEAF/SECTION presentation identity.
It does not prove multiplication-natural squares or global norm gluing.
No Lean compilation, Lake, Actions or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor

namespace ArithCoh.Mumford.OriginalS6Divisor

/-- The actual section functor takes two original sheaf presentations
through the same intrinsic module sheaf to exactly their forced
chart-to-chart comparison.  The proof uses the real sheaf morphism
composition, not a rank-one Picard argument. -/
theorem originalAppLinearEquiv_intrinsic_change
    {Y : Scheme.{0}} {L M N : Y.Modules}
    (f : L ≅ M) (g : L ≅ N) (W : Y.Opens) :
    (appLinearEquiv f W).symm.trans (appLinearEquiv g W) =
      appLinearEquiv (f.symm ≪≫ g) W := by
  apply LinearEquiv.ext
  intro x
  change g.hom.app W (f.inv.app W x) =
    ((f.symm ≪≫ g).hom.app W) x
  rw [Scheme.Modules.Hom.comp_app]
  rfl

/-- The ORIGINAL omega|E section comparison a -> b is the
conjugate of the identity on the actual sheaf
(E.ι)^*(omegaLine C). No freely chosen transition scalar. -/
theorem originalOmegaAtlasRawSections_intrinsic
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    (appLinearEquiv (originalOmegaRestrictedChartIso C E a) ⊤).symm.trans
      (appLinearEquiv (originalOmegaRestrictedChartIso C E b) ⊤) =
    appLinearEquiv (originalOmegaAtlasSheafChange C E a b) ⊤ :=
  originalAppLinearEquiv_intrinsic_change
    (originalOmegaRestrictedChartIso C E a)
    (originalOmegaRestrictedChartIso C E b) ⊤

/-- Exact normalization for EACH true original restricted omega
section x: the canonical atlas arrow sends its a-coordinate to
the b-coordinate of the SAME x, before any exterior determinant. -/
theorem originalOmegaAtlasRawSections_same
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
    (x : Γ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf, ⊤)) :
    appLinearEquiv (originalOmegaAtlasSheafChange C E a b) ⊤
      (appLinearEquiv (originalOmegaRestrictedChartIso C E a) ⊤ x) =
    appLinearEquiv (originalOmegaRestrictedChartIso C E b) ⊤ x := by
  have h := originalOmegaAtlasRawSections_intrinsic C E a b
  have hx := LinearEquiv.congr_fun h
    (appLinearEquiv (originalOmegaRestrictedChartIso C E a) ⊤ x)
  simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using hx.symm

/-- The SAME exact intrinsic-section comparison for the actual
omega² sheaf, using its ORIGINAL tensor-square sheaf and NOT an
unrelated second line. -/
theorem originalOmegaSquaredAtlasRawSections_intrinsic
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    (appLinearEquiv (originalOmegaSquaredRestrictedChartIso C E a) ⊤).symm.trans
      (appLinearEquiv (originalOmegaSquaredRestrictedChartIso C E b) ⊤) =
    appLinearEquiv (originalOmegaSquaredAtlasSheafChange C E a b) ⊤ :=
  originalAppLinearEquiv_intrinsic_change
    (originalOmegaSquaredRestrictedChartIso C E a)
    (originalOmegaSquaredRestrictedChartIso C E b) ⊤

/-- Each true original squared differential section also has
EXACTLY the same intrinsic coordinate value before and after
the geometric atlas comparison. -/
theorem originalOmegaSquaredAtlasRawSections_same
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
    (x : Γ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C), ⊤)) :
    appLinearEquiv (originalOmegaSquaredAtlasSheafChange C E a b) ⊤
      (appLinearEquiv (originalOmegaSquaredRestrictedChartIso C E a) ⊤ x) =
    appLinearEquiv (originalOmegaSquaredRestrictedChartIso C E b) ⊤ x := by
  have h := originalOmegaSquaredAtlasRawSections_intrinsic C E a b
  have hx := LinearEquiv.congr_fun h
    (appLinearEquiv (originalOmegaSquaredRestrictedChartIso C E a) ⊤ x)
  simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using hx.symm

end ArithCoh.Mumford.OriginalS6Divisor
