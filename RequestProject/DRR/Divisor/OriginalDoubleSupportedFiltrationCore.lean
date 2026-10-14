module

public import RequestProject.DRR.Divisor.OriginalDoubleInsertionCokernelCore
public import RequestProject.DRR.Divisor.InsertionSupportedQuotient
public import RequestProject.DRR.Divisor.TwistLocalFramesCore

/-! Original C/E/F/N supported restriction diagram, reusing accepted kernel/cokernel maps. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.DRR.Divisor
variable {K : Type} [Field K] [NumberField K]

/-- The original F-supported quotient sheaf is the COKERNEL of
the true original inclusion N(-F) -> N; this follows from the
previously proved genuine short-exact insertion, not a
freely chosen isomorphism of line/determinant classes. -/
noncomputable def originalOuterSupportIsCokernel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IsColimit
      (CokernelCofork.ofπ
        (insertionSequence F.ι N).g
        (insertionSequence F.ι N).zero) :=
  insertionSupportedQuotientIsColimit F.ι N hN

/-- Likewise the original E-supported quotient sheaf of N(-F)
is genuinely the cokernel of the INNER kernel inclusion. -/
noncomputable def originalInnerSupportIsCokernel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IsColimit
      (CokernelCofork.ofπ
        (insertionSequence E.ι (twistDown F.ι N)).g
        (insertionSequence E.ι (twistDown F.ι N)).zero) :=
  insertionSupportedQuotientIsColimit E.ι (twistDown F.ι N)
    (locallyRankOne_twistDown F.ι N F.cartier hN)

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

/-- Exact identification of the original INNER Cartier cokernel with
the ACTUAL supported E-quotient sheaf of N(-F), using uniqueness
of the original cokernel colimit. Both source and target are
the original O_X-module sheaf objects. -/
noncomputable def originalInnerCokernelIsoSupport
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    cokernel (originalDoubleKernelInnerMap C E F N) ≅
      restrictQuot E.ι (twistDown F.ι N) :=
  (cokernelIsCokernel (originalDoubleKernelInnerMap C E F N)).coconePointUniqueUpToIso
    (originalInnerSupportIsCokernel C E F N hN)

/-- The original E-supported restriction is exactly the cokernel
projection, followed by the forced original sheaf isomorphism. -/
theorem originalInnerCokernelIsoSupport_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    cokernel.π (originalDoubleKernelInnerMap C E F N) ≫
      (originalInnerCokernelIsoSupport C E F N hN).hom =
        (insertionSequence E.ι (twistDown F.ι N)).g := by
  exact (cokernelIsCokernel
    (originalDoubleKernelInnerMap C E F N)).comp_coconePointUniqueUpToIso_hom
      (originalInnerSupportIsCokernel C E F N hN) WalkingParallelPair.one

/-- The converse original support map returns to the
original categorical cokernel projection, with NO scalar. -/
theorem originalInnerCokernelIsoSupport_inv_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (insertionSequence E.ι (twistDown F.ι N)).g ≫
      (originalInnerCokernelIsoSupport C E F N hN).inv =
        cokernel.π (originalDoubleKernelInnerMap C E F N) := by
  exact (cokernelIsCokernel
    (originalDoubleKernelInnerMap C E F N)).comp_coconePointUniqueUpToIso_inv
      (originalInnerSupportIsCokernel C E F N hN) WalkingParallelPair.one

/-- The actual inner supported E quotient maps INTO the common
global double-supported quotient, via the unique original cokernel
map induced by the real inclusion N(-F) -> N. Neither finite-flat
sum divisor nor an abstract comparison unit is assumed. -/
noncomputable def originalInnerSupportToDoubleQuotient
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    restrictQuot E.ι (twistDown F.ι N) ⟶
      originalDoubleSupportedQuotient C E F N :=
  (originalInnerCokernelIsoSupport C E F N hN).inv ≫
    cokernel.map
      (originalDoubleKernelInnerMap C E F N)
      (originalOrderedSheafInjection C E F N)
      (𝟙 _) (originalDoubleKernelOuterMap C E F N)
      (by
        simpa only [Category.id_comp] using
          originalDoubleKernelInnerOuter_comp C E F N)

/-- The composite of original inner restriction N(-F) -> Q_E(N(-F))
with the actual Q_E -> Q_{E,F} map equals the original
N(-F) -> N -> Q_{E,F} arrow. This is the explicit ORIGINAL
sheaf filtration square required for its S6 realization. -/
theorem originalInnerSupportToDoubleQuotient_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (insertionSequence E.ι (twistDown F.ι N)).g ≫
      originalInnerSupportToDoubleQuotient C E F N hN =
        originalDoubleKernelOuterMap C E F N ≫
          originalDoubleSupportedQuotientProjection C E F N := by
  unfold originalInnerSupportToDoubleQuotient
  rw [← Category.assoc,
    originalInnerCokernelIsoSupport_inv_projection C E F N hN]
  change cokernel.π _ ≫ cokernel.map _ _ _ _ _ = _
  simp only [cokernel.map, cokernel.π_desc]
  rfl

/-- The original supported quotient filtration is a GENUINE complex
of O_X-module sheaves:
   Q_E(N(-F)) -> Q_{E,F}(N) -> Q_F(N)
with zero composite. The proof reduces through the original
surjective E restriction to the actual short complex
N(-F) -> N -> Q_F(N), whose composite is already zero.
All maps and their source/targets are the genuine original
sheaf objects, not freely chosen cohomology lattices. -/
theorem originalDoubleSupportedFiltration_zero
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalInnerSupportToDoubleQuotient C E F N hN ≫
      originalDoubleSupportedQuotientToLast C E F N = 0 := by
  letI : Epi (insertionSequence E.ι (twistDown F.ι N)).g :=
    closedImmersion_unit_epi E.ι (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN)
  apply (cancel_epi (insertionSequence E.ι (twistDown F.ι N)).g).1
  calc
    (insertionSequence E.ι (twistDown F.ι N)).g ≫
      (originalInnerSupportToDoubleQuotient C E F N hN ≫
        originalDoubleSupportedQuotientToLast C E F N) =
      ((insertionSequence E.ι (twistDown F.ι N)).g ≫
        originalInnerSupportToDoubleQuotient C E F N hN) ≫
          originalDoubleSupportedQuotientToLast C E F N := by
            rw [Category.assoc]
    _ = (originalDoubleKernelOuterMap C E F N ≫
          originalDoubleSupportedQuotientProjection C E F N) ≫
          originalDoubleSupportedQuotientToLast C E F N := by
            rw [originalInnerSupportToDoubleQuotient_projection
              C E F N hN]
    _ = originalDoubleKernelOuterMap C E F N ≫
          (originalDoubleSupportedQuotientProjection C E F N ≫
            originalDoubleSupportedQuotientToLast C E F N) := by
            rw [Category.assoc]
    _ = (insertionSequence F.ι N).f ≫ (insertionSequence F.ι N).g := by
            rw [originalDoubleSupportedQuotientToLast_projection C E F N]
            rfl
    _ = 0 := (insertionSequence F.ι N).zero

end ArithCoh.DRR.Divisor
