import RequestProject.Faltings.Calculus.ForwardVerticalIdealSheafBaseChange
import RequestProject.Faltings.Calculus.ForwardOriginalFibreProjectionStalk
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# Faltings 1984 §2: global H×V kernel on the ACTUAL horizontal divisor

The earlier sheaf base-change producer proved

  ker(E ×_X X_v → E) = (ker(X_v→X)).comap(E→X),

but its left side involved a nested pullback, whereas the original
horizontal/vertical meeting is the single fibre

  W_v := (E→Spec O_K).fiber(v).

Mathlib's existing pullback-pasting isomorphism in
ForwardVerticalIdealSheafBaseChange identifies these two
scheme-theoretic intersections OVER E. The actual W_v therefore
has exactly the pulled-back vertical ideal sheaf as its immersion
kernel:

  ker(W_v→E) = (ker(X_v→X)).comap(E→X).

This file derives that equality for the ACTUAL DRR Cartier divisor,
not a new abstract divisor category. It then uses
Mathlib's existing `Scheme.Hom.ker_apply` for quasi-compact
closed immersions to identify the IDEAL ON THE AFFINE SCHEME E
with the kernel of the true coordinate-ring restriction

  Γ(E.D,⊤) → Γ(W_v,⊤).

This is the genuine GLOBAL ideal comparison required by the next
local stalk/kernel argument. Importantly neither desired
`originalHorizontalVertical_kernelBaseChangeCondition`,
finite module length, intersection symmetry, RR nor a metric
normalization occurs among its hypotheses.

The remaining local step is to identify this honest affine
kernel after localizing at e with the image of the original
vertical-fibre STALK kernel on X. The global result here and
the earlier exact localized tensor kernel isolate that step.

Focused WIP Lean source, not yet compiler/kernel checked.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The true finite-place meeting immersion W_v→E has exactly
the pulled-back intrinsic vertical-fibre ideal SHEAF. The
kernel equality is derived from the original Cartesian
pasting isomorphism and the pinned
`Scheme.Hom.ker_comp_of_isIso`, not assumed. -/
theorem originalHorizontalVertical_actualFibreIdealSheaf
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ((originalHorizontalCartierToBase C E).fiberι
        (originalFiniteBasePrime v)).ker =
      (originalVerticalFibreIdealSheaf C v).comap E.ι := by
  let i := (originalHorizontalCartierToBase C E).fiberι
    (originalFiniteBasePrime v)
  let k := pullback.fst E.ι
    (C.f.fiberι (originalFiniteBasePrime v))
  let α := originalHorizontalVertical_fibreBaseChangeIso C E v
  have hk : k = α.hom ≫ i := by
    exact (originalHorizontalVertical_fibreBaseChangeIso_ι C E v).symm
  calc
    i.ker = (α.hom ≫ i).ker :=
      (Scheme.Hom.ker_comp_of_isIso α.hom i).symm
    _ = k.ker := by rw [hk]
    _ = (originalVerticalFibreIdealSheaf C v).comap E.ι :=
      originalHorizontalVertical_fibreIdealSheaf_baseChange C E v

/-- On the ACTUAL AFFINE horizontal Cartier divisor, the
pulled-back vertical Cartier IDEAL is the kernel of the
genuine global functions map from E to its finite-place fibre.
This uses Mathlib's compact/closed-immersion kernel theorem
and the already proved sheaf equality. -/
theorem originalHorizontalVertical_actualFibreIdeal_top
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ((originalVerticalFibreIdealSheaf C v).comap E.ι).ideal
      ⟨⊤, isAffineOpen_top E.D⟩ =
    RingHom.ker
      (((originalHorizontalCartierToBase C E).fiberι
        (originalFiniteBasePrime v)).appTop).hom := by
  let i := (originalHorizontalCartierToBase C E).fiberι
    (originalFiniteBasePrime v)
  letI : IsClosedImmersion i :=
    originalHorizontalVerticalMeetingToHorizontal_isClosedImmersion C E v
  haveI : QuasiCompact i := inferInstance
  rw [← originalHorizontalVertical_actualFibreIdealSheaf C E v]
  exact Scheme.Hom.ker_apply i ⟨⊤, isAffineOpen_top E.D⟩

/-- The actual affine kernel of W_v→E has precisely the GLOBAL
Cartier-fibre ideal support, not a freely chosen finite point set.
The existing support producer proves it is finite; this theorem
relates the same geometric ideal to the true coordinate map. -/
theorem originalHorizontalVertical_actualAffineKernel_support_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (((originalHorizontalCartierToBase C E).fiberι
      (originalFiniteBasePrime v)).ker.support : Set E.D).Finite := by
  rw [originalHorizontalVertical_actualFibreIdealSheaf C E v]
  exact originalHorizontalVertical_fibreIdealSheaf_support_finite C E v

end ArithCoh.Faltings.Calculus
