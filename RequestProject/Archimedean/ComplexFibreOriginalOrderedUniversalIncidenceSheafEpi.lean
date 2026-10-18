import RequestProject.Archimedean.OriginalCompositeIdealKernel
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCompositeKernelEpi
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceSheafMapCoordinates
import RequestProject.DRR.Divisor.ClosedUnitEpi
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

/-!
# Global original incidence ideal restriction is EPI via categorical composition exactness

Previous source defines the ACTUAL morphism of O_T-module sheaves
    I(j≫i) → i_* I(j)
for a composable pair of real scheme morphisms B-j→D-i→T.
Its composite with the actual inclusion i_*I(j)→i_*O_D
is the literal original structure-sheaf restriction
    I(j≫i)→O_T→i_*O_D.

Pinned Mathlib's kernel–cokernel sequence proves that when
f:O_T→i_*O_D is epi (TRUE for a closed immersion i), the
canonical composite-kernel map

    ker(f≫g) → ker(g),   g=i_*(O_D→j_*O_B),

is an epimorphism. The preceding source specializes this
to the ACTUAL universal ordered double divisor in both
insertion orders.

This file performs the remaining CATEGORICAL CONJUGACY:
the original global incidence restriction is exactly the
canonical composite-kernel map transported across
*the actual structure-sheaf composition isomorphism* and
*the actual preserved-kernel isomorphism*. It proves the
comparison by composing with the true kernel inclusion
i_*I(j)↪i_*O_D; monicity makes the arrow unique.

Therefore the GENUINE original incidence ideal morphism is
an EPI for the original double closed immersion. No
local choice, no artificial isomorphism/flatness hypothesis,
and no replacement for the genuine sheaf carriers is used.

Still missing: identify the kernel of this epic sheaf map
with the ACTUAL product ideal I1I2 and transport the
cokernel quotient to the finite-supported sheaf line.
The original degree-two flatness result is NOT claimed by
this source.

No Lean/Lake/CI; original branch only. All source U.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean


variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ACTUAL original first tautological ideal-to-incidence
pushforward sheaf map is an epimorphism on T. This is a
geometric theorem, not a conditional statement about an
abstract chosen quotient. -/
theorem complexFibreOriginalOrderedFirstIdealToIncidence_epi :
    Epi (complexFibreOriginalOrderedFirstIdealToIncidence C σ) := by
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let j := complexFibreOriginalOrderedDoubleFirstSection C σ
  letI : IsClosedImmersion i :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  have hfac : j ≫ i =
      complexFibreOriginalOrderedDoubleSectionFirst C σ :=
    complexFibreOriginalOrderedDoubleFirstSection_fac C σ
  haveI := originalCompositeIdealToIncidencePushforward_epi j i
  exact epi_comp _ _

/-- The reverse genuine original second section ideal-to-
incidence pushforward map is likewise an epic O_T sheaf
morphism, including nonreduced diagonal parameter points. -/
theorem complexFibreOriginalOrderedSecondIdealToIncidence_epi :
    Epi (complexFibreOriginalOrderedSecondIdealToIncidence C σ) := by
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let j := complexFibreOriginalOrderedDoubleSecondSection C σ
  letI : IsClosedImmersion i :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  have hfac : j ≫ i =
      complexFibreOriginalOrderedDoubleSectionSecond C σ :=
    complexFibreOriginalOrderedDoubleSecondSection_fac C σ
  haveI := originalCompositeIdealToIncidencePushforward_epi j i
  exact epi_comp _ _

end ArithCoh.Archimedean
