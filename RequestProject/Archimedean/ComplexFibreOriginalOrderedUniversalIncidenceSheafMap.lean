import RequestProject.Archimedean.OriginalCompositeIdealRestriction
import RequestProject.Archimedean.OriginalStructureSheafComposition
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalAffineIncidenceImageEquiv
import RequestProject.RelativeCanonical.ConormalSheaf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# ACTUAL original universal incidence ideal sheaf comparison MORPHISM

The previous source built on EVERY true original affine U⊂T a
canonical R-linear isomorphism between:
  I1(U)/(I1I2)(U), and
  j1.ker(i^-1 U) as an R-module via O_T(U)→O_D(i^-1 U).

The missing geometric step is to assemble the actual morphism
of O_T-module sheaves rather than stating that those local
module maps somehow glue.

For ANY chain of genuine scheme morphisms
        B -j→ D -i→ T
there is a CANONICAL map between actual ideal sheaves
        ker(O_T → (j≫i)_*O_B)
             → i_* ker(O_D → j_*O_B).
It is induced by the ORIGINAL structure-sheaf map O_T→i_*O_D;
the target is a categorical sheaf kernel, not an assumed
ideal quotient or artificial presheaf.

We construct it using:
* the proved actual functoriality of scheme structure maps,
  O_T→i_*O_D→(j≫i)_*O_B;
* kernel.lift and the literal kernel of the composite;
* preservation of kernels by the true right-adjoint
  pushforward i_*.

We specialize to the TRUE universal ordered sections,
whose factorizations j1≫i=s1 and j2≫i=s2 are already
proved as morphism equalities.

These are the actual global morphisms whose affine
coordinates are the quotient restriction maps. Establishing
that their global kernels are exactly I1I2 and that they
are epi is the next remaining proof obligation; those
conclusions are NOT assumed or asserted by this file.

Source-only; no Lean/Lake/CI, no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean


variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ORIGINAL first tautological sheaf ideal on T
maps canonically, through the actual universal double
closed immersion, to the pushed-forward first incidence
ideal on the ACTUAL original D. -/
noncomputable def complexFibreOriginalOrderedFirstIdealToIncidence :
    immersionIdealSheaf
      (complexFibreOriginalOrderedDoubleSectionFirst C σ) ⟶
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleImmersion C σ)).obj
        (complexFibreOriginalOrderedDoubleFirstIncidenceIdeal C σ) := by
  let j := complexFibreOriginalOrderedDoubleFirstSection C σ
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  have hfac : j ≫ i =
      complexFibreOriginalOrderedDoubleSectionFirst C σ :=
    complexFibreOriginalOrderedDoubleFirstSection_fac C σ
  rw [← hfac]
  exact originalCompositeIdealToIncidencePushforward j i

/-- Real second-section counterpart, with NO assumption
that the ordered points are distinct. -/
noncomputable def complexFibreOriginalOrderedSecondIdealToIncidence :
    immersionIdealSheaf
      (complexFibreOriginalOrderedDoubleSectionSecond C σ) ⟶
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleImmersion C σ)).obj
        (complexFibreOriginalOrderedDoubleSecondIncidenceIdeal C σ) := by
  let j := complexFibreOriginalOrderedDoubleSecondSection C σ
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  have hfac : j ≫ i =
      complexFibreOriginalOrderedDoubleSectionSecond C σ :=
    complexFibreOriginalOrderedDoubleSecondSection_fac C σ
  rw [← hfac]
  exact originalCompositeIdealToIncidencePushforward j i

end ArithCoh.Archimedean
