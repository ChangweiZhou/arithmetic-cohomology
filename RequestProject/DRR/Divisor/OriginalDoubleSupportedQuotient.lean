module

public import RequestProject.DRR.Divisor.OriginalDoubleKernelExchange
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Global ORIGINAL double-Cartier supported quotient and its order symmetry

The actual two-Cartier inclusion N(-F)(-E) -> N now has its ORIGINAL
sheaf-morphism exchange, with no assumption on H¹ of either kernel
or of N. Its cokernel is an honest global O_X-module sheaf; unlike
an arbitrary affine restricted Cartier quotient, its formation
does not presume R-finiteness of affine chart section modules.

For the two insertion orders we construct the SAME global
geometric quotient up to the uniquely induced cokernel
isomorphism. The isomorphism is forced by the previously
constructed original double-kernel sheaf-inclusion square:
no isomorphism between abstract Picard classes or chosen
determinant-line scalar is used.

Crucially, the actual supported restriction N -> i_{F*} i_F^* N
factors through this global total quotient. The opposite support
restriction factors through it by the constructed cokernel swap.

This is a needed GLOBAL geometric producer for the next S6
supported quotient determinant filtration. The quotient is
not yet identified with a finite-flat effective Cartier SUM
divisor; its finite-projective H⁰, H¹ vanishing, and comparison
of the two quotient exact sequences with the ORIGINAL S6
integral models and Koszul signs remain OPEN.

Lean SOURCE CANDIDATE. No compilation/axiom printing/CI run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The actual global module-sheaf quotient of the ORIGINAL geometric
double kernel inclusion, not an abstract line or a quotient of
cohomology groups. It retains all source/target geometry and all H¹. -/
def originalDoubleSupportedQuotient
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) : C.X.Modules :=
  cokernel (originalOrderedSheafInjection C E F N)

/-- The true quotient map N -> originalDoubleSupportedQuotient. -/
def originalDoubleSupportedQuotientProjection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    N ⟶ originalDoubleSupportedQuotient C E F N :=
  cokernel.π (originalOrderedSheafInjection C E F N)

/-- The two ORIGINAL orders of double Cartier insertion give
canonically isomorphic GLOBAL quotient SHEAVES: use the actual
source-kernel interchange over the IDENTITY map on N, and
functoriality of the original cokernel. -/
def originalDoubleSupportedQuotientSwap
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalDoubleSupportedQuotient C E F N ≅
      originalDoubleSupportedQuotient C F E N :=
  cokernel.mapIso
    (originalOrderedSheafInjection C E F N)
    (originalOrderedSheafInjection C F E N)
    (doubleTwistNormalizedSwapIso C E F N hN)
    (Iso.refl N)
    (by
      simpa only [Category.comp_id] using
        (originalDoubleKernelSheafInsertion_exchange C E F N hN).symm)

/-- The ORDER-CHANGE isomorphism preserves the actual original quotient
map out of N, rather than only the isomorphism class of the quotient. -/
theorem originalDoubleSupportedQuotientSwap_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalDoubleSupportedQuotientProjection C E F N ≫
      (originalDoubleSupportedQuotientSwap C E F N hN).hom =
        originalDoubleSupportedQuotientProjection C F E N := by
  dsimp [originalDoubleSupportedQuotientProjection,
    originalDoubleSupportedQuotientSwap]
  simp only [cokernel.mapIso_hom]
  change cokernel.π _ ≫ cokernel.map _ _ _ _ _ = cokernel.π _
  simp only [cokernel.map, cokernel.π_desc, Category.id_comp]

/-- The quotient by the ACTUAL double kernel admits a genuine map to
the original supported F-quotient. Its existence follows from
the ORIGINAL last-divisor short complex and the universal cokernel,
not from an assumed finite-flat sum divisor. -/
def originalDoubleSupportedQuotientToLast
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    originalDoubleSupportedQuotient C E F N ⟶ restrictQuot F.ι N :=
  cokernel.desc (originalOrderedSheafInjection C E F N)
    (insertionSequence F.ι N).g
    (by
      change ((insertionSequence E.ι (twistDown F.ι N)).f ≫
        (insertionSequence F.ι N).f) ≫
          (insertionSequence F.ι N).g = 0
      rw [Category.assoc, (insertionSequence F.ι N).zero, comp_zero])

/-- The F-restriction of N is literally the composite of the
global total quotient map and its last-support projection. -/
theorem originalDoubleSupportedQuotientToLast_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) :
    originalDoubleSupportedQuotientProjection C E F N ≫
      originalDoubleSupportedQuotientToLast C E F N =
        (insertionSequence F.ι N).g := by
  exact cokernel.π_desc _ _ _

/-- The other supported restriction is obtained through the SAME
actual total global quotient, using the geometric order-swap
isomorphism, not a separate quotient object or scalar. -/
def originalDoubleSupportedQuotientToFirst
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalDoubleSupportedQuotient C E F N ⟶ restrictQuot E.ι N :=
  (originalDoubleSupportedQuotientSwap C E F N hN).hom ≫
    originalDoubleSupportedQuotientToLast C F E N

/-- BOTH original supported restrictions factor through the same
global total quotient of the original double kernel. -/
theorem originalDoubleSupportedQuotientToFirst_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalDoubleSupportedQuotientProjection C E F N ≫
      originalDoubleSupportedQuotientToFirst C E F N hN =
        (insertionSequence E.ι N).g := by
  unfold originalDoubleSupportedQuotientToFirst
  rw [← Category.assoc,
    originalDoubleSupportedQuotientSwap_projection C E F N hN]
  exact originalDoubleSupportedQuotientToLast_projection C F E N

end ArithCoh.DRR.Divisor
