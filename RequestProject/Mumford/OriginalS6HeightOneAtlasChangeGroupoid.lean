module

public import RequestProject.Mumford.OriginalS6HeightOneMultiplicationNaturality
public import RequestProject.Mumford.OriginalS6DivisorAtlasChanges

/-!
# G1.9 — genuine height-one atlas-change groupoid for the original Cartier sheaf

The original project already constructs B=Gamma(E,O_E)-linear maps
of ACTUAL Cartier-divisor section modules for arbitrary original
omega atlases a,b:
  originalOmegaAtlasSectionChange C E a b,
  originalOmegaSquaredAtlasSectionChange C E a b.
Both come from the *same original restricted sheaf*, not from
comparison of Picard classes or free rank-one test objects.

We now base change those ACTUAL B-linear maps to the true
height-one algebra B_v=(O_K)_v tensor_(O_K) B.
This produces canonical B_v-linear morphisms on the same
localized P'_v/T'_v that appear in the previously constructed
G1.8 positive norm.

The native `LinearEquiv.baseChange_tmul` proves their exact
action on original chart-section generators; no coordinate
scalar is introduced. The section maps already come from the
original sheaf isomorphisms
  chart(a) ≅ omega|E ≅ chart(b),
and the already proved three-atlas sheaf cocycle.
We transport that cocycle to sections and then use the pinned
Mathlib `LinearEquiv.baseChange_trans` to obtain the
localized coefficient groupoid and its identity law.

These results identify the genuine OUTER a->mixed and
mixed->b atlas arrows on the exact B_v-coefficient modules
needed for G1.9. Their MULTIPLICATION naturality, including
the comparison with the squared omega map on those outer
arrows, is a separate mathematical obligation. Defining
the atlas arrows does not assert it. The middle mixed-refinement
multiplication and positive norm naturality are constructed
in the preceding modules.

Source candidates only. No Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

/-- The native global-section linear equivalence takes a genuine
composition of original module-sheaf isomorphisms to the exact
composition of their section maps. This is the project-native
`Scheme.Modules.Hom.comp_app`, not a class-level comparison. -/
private theorem originalAppLinearEquiv_comp
    {X : Scheme.{0}} {F G H : X.Modules}
    (f : F ≅ G) (g : G ≅ H) (W : X.Opens) :
    (appLinearEquiv f W).trans (appLinearEquiv g W) =
      appLinearEquiv (f ≪≫ g) W := by
  apply LinearEquiv.ext
  intro x
  change (f.hom.app W ≫ g.hom.app W) x =
    (f.hom ≫ g.hom).app W x
  rw [Scheme.Modules.Hom.comp_app]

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

/-- The ACTUAL original B-linear omega chart-section comparison
between arbitrary unrelated geometric atlases, extended to
the original height-one Cartier coefficient algebra B_v. -/
noncomputable def originalOmegaHeightOneAtlasChange :
    originalPOverLocalB C E a v
      ≃ₗ[originalBAtPrime C E a v]
        originalPOverLocalB C E b v :=
  coefficientChangeBaseChange (A := originalBAtPrime C E a v)
    (originalOmegaAtlasSectionChange C E a b)

/-- The true omega² comparison on the SAME original Cartier E.
Its B_v-algebra is literally the same object as above; no
independently chosen squared-multiplication frame is required. -/
noncomputable def originalOmegaSquaredHeightOneAtlasChange :
    originalTOverLocalB C E a v
      ≃ₗ[originalBAtPrime C E a v]
        originalTOverLocalB C E b v :=
  coefficientChangeBaseChange (A := originalBAtPrime C E a v)
    (originalOmegaSquaredAtlasSectionChange C E a b)

/-- The localized original omega atlas arrow on an actual pure
Cartier section. This records the coefficient exactly, rather
than working only with its exterior determinant or Picard class. -/
@[simp] theorem originalOmegaHeightOneAtlasChange_tmul
    (s : originalBAtPrime C E a v)
    (p : originalOmegaCoefficientModule C E a) :
    originalOmegaHeightOneAtlasChange C E a b v
      (s ⊗ₜ[Γ(E.D, ⊤)] p) =
      s ⊗ₜ[Γ(E.D, ⊤)]
        (originalOmegaAtlasSectionChange C E a b p) := by
  exact LinearEquiv.baseChange_tmul _ _ _ _ _ _ _

/-- Same pure-tensor formula for the original S6 omega²|E
coefficient section module. -/
@[simp] theorem originalOmegaSquaredHeightOneAtlasChange_tmul
    (s : originalBAtPrime C E a v)
    (t : originalOmegaSquaredCoefficientModule C E a) :
    originalOmegaSquaredHeightOneAtlasChange C E a b v
      (s ⊗ₜ[Γ(E.D, ⊤)] t) =
      s ⊗ₜ[Γ(E.D, ⊤)]
        (originalOmegaSquaredAtlasSectionChange C E a b t) := by
  exact LinearEquiv.baseChange_tmul _ _ _ _ _ _ _

/-- The global original omega chart SECTION comparisons form
the same three-atlas cocycle as the actual original sheaf
comparisons used to construct them. -/
theorem originalOmegaAtlasSectionChange_trans
    (c : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    (originalOmegaAtlasSectionChange C E a b).trans
      (originalOmegaAtlasSectionChange C E b c) =
      originalOmegaAtlasSectionChange C E a c := by
  apply LinearEquiv.ext
  intro x
  simp [originalOmegaAtlasSectionChange,
    originalAppLinearEquiv_comp, originalOmegaAtlasSheafChange,
    Category.assoc, LinearEquiv.trans_assoc]

/-- The SAME genuine triple-chart section cocycle for
omega², not merely the tensor-square class in Pic(B). -/
theorem originalOmegaSquaredAtlasSectionChange_trans
    (c : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    (originalOmegaSquaredAtlasSectionChange C E a b).trans
      (originalOmegaSquaredAtlasSectionChange C E b c) =
      originalOmegaSquaredAtlasSectionChange C E a c := by
  apply LinearEquiv.ext
  intro x
  simp [originalOmegaSquaredAtlasSectionChange,
    originalAppLinearEquiv_comp, originalOmegaSquaredAtlasSheafChange,
    Category.assoc, LinearEquiv.trans_assoc]

/-- The REAL original B_v-localized omega comparison is a
three-atlas groupoid: changes from a to b and b to c
multiply to the direct a-to-c map. Native scalar
base change preserves the actual composition strictly. -/
theorem originalOmegaHeightOneAtlasChange_trans
    (c : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    (originalOmegaHeightOneAtlasChange C E a b v).trans
      (originalOmegaHeightOneAtlasChange C E b c v) =
        originalOmegaHeightOneAtlasChange C E a c v := by
  unfold originalOmegaHeightOneAtlasChange coefficientChangeBaseChange
  rw [← LinearEquiv.baseChange_trans]
  rw [originalOmegaAtlasSectionChange_trans C E a b c]

/-- Same height-one groupoid law for the ACTUAL
omega² original-section maps. -/
theorem originalOmegaSquaredHeightOneAtlasChange_trans
    (c : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    (originalOmegaSquaredHeightOneAtlasChange C E a b v).trans
      (originalOmegaSquaredHeightOneAtlasChange C E b c v) =
        originalOmegaSquaredHeightOneAtlasChange C E a c v := by
  unfold originalOmegaSquaredHeightOneAtlasChange coefficientChangeBaseChange
  rw [← LinearEquiv.baseChange_trans]
  rw [originalOmegaSquaredAtlasSectionChange_trans C E a b c]

end ArithCoh.Mumford.OriginalS6Divisor
