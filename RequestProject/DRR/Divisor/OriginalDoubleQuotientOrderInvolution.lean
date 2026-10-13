module

public import RequestProject.DRR.Divisor.OriginalDoubleQuotientOrderH0

/-!
# DRR R28: intrinsic original cokernel order swaps are ACTUAL inverses

The original double-kernel E/F↔F/E isomorphism induces the
geometric total quotient sheaf isomorphism
  Q_EF(N) ≅ Q_FE(N).
The reverse F/E swap is independently constructed using
the original opposite Cartier source model. Its equality with
the INVERSE of the first quotient isomorphism is not a
formal consequence of how the frame-based source swaps
are written.

But BOTH original geometric quotient swaps are normalized
by the SAME ACTUAL cokernel projection out of N:
  π_EF ≫ swap(E,F) = π_FE,
  π_FE ≫ swap(F,E) = π_EF.

The original cokernel projections are EPIMORPHISMS.
Therefore the two consecutive total-cokernel swaps are
the identity, as REAL original O_X-module sheaf maps.
No Picard equality, chosen scalar, or tensor-chart
involutivity hypothesis is used.

We transport this equality through the ORIGINAL fixed S6
commonCechTruncation functor to obtain inverse
O_K-linear order-swap maps on full original total quotient
H0 (and also a literal identity on the full two-term S6
complexes, preserving degree-one cokernels).

This closes the independent 'is the geometric total
quotient order identification symmetric?' bisection leaf.
It does NOT prove the separately chosen R27 quotient
defect automorphisms are trivial or conjugate on all Q:
the original nonacyclic connecting obstruction remains.

All new Lean sources are UNCOMPILED and not certified.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Two independently produced ORIGINAL order swaps of the
GEOMETRIC total Cartier cokernel compose to identity, because
both are over the identity of N and the original cokernel
projection is an epimorphism. No original source braiding
involutivity is assumed. -/
theorem originalDoubleSupportedQuotientSwap_involution
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleSupportedQuotientSwap C E F N hN).hom ≫
      (originalDoubleSupportedQuotientSwap C F E N hN).hom =
        𝟙 (originalDoubleSupportedQuotient C E F N) := by
  haveI : Epi (originalDoubleSupportedQuotientProjection C E F N) :=
    inferInstance
  apply (cancel_epi (originalDoubleSupportedQuotientProjection C E F N)).1
  calc
    originalDoubleSupportedQuotientProjection C E F N ≫
        ((originalDoubleSupportedQuotientSwap C E F N hN).hom ≫
          (originalDoubleSupportedQuotientSwap C F E N hN).hom) =
      (originalDoubleSupportedQuotientProjection C E F N ≫
        (originalDoubleSupportedQuotientSwap C E F N hN).hom) ≫
          (originalDoubleSupportedQuotientSwap C F E N hN).hom := by
            rw [← Category.assoc]
    _ = originalDoubleSupportedQuotientProjection C F E N ≫
          (originalDoubleSupportedQuotientSwap C F E N hN).hom := by
            rw [originalDoubleSupportedQuotientSwap_projection
              C E F N hN]
    _ = originalDoubleSupportedQuotientProjection C E F N :=
      originalDoubleSupportedQuotientSwap_projection C F E N hN
    _ = originalDoubleSupportedQuotientProjection C E F N ≫
          𝟙 (originalDoubleSupportedQuotient C E F N) := by
            rw [Category.comp_id]

/-- The REVERSE original cokernel order-swap morphism is
exactly the inverse of the FORWARD original geometric
cokernel isomorphism, with no sign or comparison scalar. -/
theorem originalDoubleSupportedQuotientSwap_reverse_eq_inv
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleSupportedQuotientSwap C F E N hN).hom =
      (originalDoubleSupportedQuotientSwap C E F N hN).inv := by
  haveI : Epi (originalDoubleSupportedQuotientProjection C F E N) :=
    inferInstance
  let σ := originalDoubleSupportedQuotientSwap C E F N hN
  apply (cancel_epi (originalDoubleSupportedQuotientProjection C F E N)).1
  calc
    originalDoubleSupportedQuotientProjection C F E N ≫
        (originalDoubleSupportedQuotientSwap C F E N hN).hom =
      originalDoubleSupportedQuotientProjection C E F N :=
        originalDoubleSupportedQuotientSwap_projection C F E N hN
    _ = (originalDoubleSupportedQuotientProjection C E F N ≫ σ.hom) ≫
          σ.inv := by
          rw [Category.assoc, σ.hom_inv_id, Category.comp_id]
    _ = originalDoubleSupportedQuotientProjection C F E N ≫ σ.inv := by
          rw [originalDoubleSupportedQuotientSwap_projection
            C E F N hN]

/-- The two ORIGINAL full S6 quotient order swaps are
literal inverses as actual chain maps, including the original
degree-one cycle term, not just on geometric H0. -/
theorem originalDoubleQuotientCechSwap_involution
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleQuotientCechSwap C F E N hN).comp
      (originalDoubleQuotientCechSwap C E F N hN) =
        TwoTermHom.id (commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N)) := by
  change
    (commonCechTruncationMap C
      (originalDoubleSupportedQuotientSwap C F E N hN).hom).comp
      (commonCechTruncationMap C
        (originalDoubleSupportedQuotientSwap C E F N hN).hom) =
    TwoTermHom.id _
  rw [← commonCechTruncationMap_comp,
    originalDoubleSupportedQuotientSwap_involution C E F N hN,
    commonCechTruncationMap_id]

/-- On full integral total-supported S6 H0 the ORIGINAL
E/F and F/E order equivalences are actual mutual inverses.
This is derived from the GEOMETRIC cokernel universal property,
not postulated as a change of determinant classes. -/
theorem originalDoubleQuotientOrderH0_involution
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleQuotientOrderH0Equiv C E F N hN).trans
      (originalDoubleQuotientOrderH0Equiv C F E N hN) =
        LinearEquiv.refl (𝓞 K)
          (TwoTermH0 (commonCechTruncation C
            (originalDoubleSupportedQuotient C E F N))) := by
  apply LinearEquiv.ext
  intro x
  have h := originalDoubleQuotientCechSwap_involution C E F N hN
  have hh := congrArg (fun f => f.H0map x) h
  change
    (originalDoubleQuotientOrderH0Equiv C F E N hN)
      ((originalDoubleQuotientOrderH0Equiv C E F N hN) x) = x
  simpa only [TwoTermHom.H0map_comp, TwoTermHom.H0map_id,
    LinearMap.comp_apply, LinearMap.id_apply] using hh

end ArithCoh.DRR.Divisor
