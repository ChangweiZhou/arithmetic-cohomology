import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionSetup
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapTotalSequence

/-! The two supported quotient filtrations compare through the actual total
cokernel isomorphism. Their crossing maps are the original cross restrictions,
as proved by cancellation of the original restriction epimorphism. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor

namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualSupportedQuotientSwap
open PointPair

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (p q : ComplexRationalPoint C σ) (hne : p ≠ q)
  (N : (complexFibre C σ).Modules)

include hne in
lemma point_val_ne : p.val ≠ q.val := fun h => hne (Subtype.ext h)

/-- The already constructed total cokernel comparison at the actual complex points. -/
abbrev totalQuotientSwap : QT C σ p q N ≅ QT C σ q p N :=
  ActualSwapTotalSequence.quotientSwap (complexFibreMap C σ) p.val q.val
    p.property q.property (point_val_ne C σ p q hne) N

@[reassoc (attr := simp)] theorem totalQuotientSwap_projection :
    cokernel.π (first C σ p q N ≫ second C σ q N) ≫
        (totalQuotientSwap C σ p q hne N).hom =
      cokernel.π (first C σ q p N ≫ second C σ p N) :=
  ActualSwapTotalSequence.quotientSwap_projection (complexFibreMap C σ) p.val q.val
    p.property q.property (point_val_ne C σ p q hne) N

/-- The opposite supported projection composed with the first supported injection
is exactly the actual restriction of the other kernel inclusion. -/
theorem supportedFiltration_swap_cross
    (hN : LocallyRankOne N)
    (hMq : LocallyRankOne (middle C σ q N))
    (hMp : LocallyRankOne (middle C σ p N)) :
    (SQ C σ p q N hN hMq).f ≫ (totalQuotientSwap C σ p q hne N).hom ≫
        (SQ C σ q p N hN hMp).g =
      GenericPairedKernelSwap.crossRestriction p.val q.val N := by
  letI : Epi (S1 C σ p q N).g := (first_shortExact C σ p q N hMq).epi_g
  have hfirst : (S1 C σ p q N).g ≫ (SQ C σ p q N hN hMq).f =
      second C σ q N ≫ cokernel.π (first C σ p q N ≫ second C σ q N) :=
    (OriginalCokernel.firstOriginalToTotal (first_shortExact C σ p q N hMq)
      (second_shortExact C σ q N hN)).comm₂₃.symm
  have hlast :
      cokernel.π (first C σ q p N ≫ second C σ p N) ≫
        (SQ C σ q p N hN hMp).g = (S2 C σ p N).g := by
    simpa only [Category.id_comp] using
      (OriginalCokernel.totalToSecondOriginal (first_shortExact C σ q p N hMp)
        (second_shortExact C σ p N hN)).comm₂₃.symm
  apply (cancel_epi (S1 C σ p q N).g).1
  calc
    (S1 C σ p q N).g ≫
        ((SQ C σ p q N hN hMq).f ≫ (totalQuotientSwap C σ p q hne N).hom ≫
          (SQ C σ q p N hN hMp).g) =
        (second C σ q N ≫ cokernel.π (first C σ p q N ≫ second C σ q N)) ≫
          (totalQuotientSwap C σ p q hne N).hom ≫ (SQ C σ q p N hN hMp).g := by
      simp only [← Category.assoc, hfirst]
    _ = second C σ q N ≫
        (cokernel.π (first C σ q p N ≫ second C σ p N) ≫
          (SQ C σ q p N hN hMp).g) := by
      rw [Category.assoc, totalQuotientSwap_projection_assoc]
    _ = second C σ q N ≫ (S2 C σ p N).g := by rw [hlast]
    _ = (S1 C σ p q N).g ≫
        GenericPairedKernelSwap.crossRestriction p.val q.val N :=
      (GenericPairedKernelSwap.restriction_naturality p.val q.val N).symm

/-- The inverse comparison is the opposite original cokernel comparison. -/
theorem totalQuotientSwap_inv :
    (totalQuotientSwap C σ p q hne N).inv =
      (totalQuotientSwap C σ q p hne.symm N).hom := rfl

/-- Symmetric crossing identity, retaining the inverse of the original total swap. -/
theorem supportedFiltration_swap_inv_cross
    (hN : LocallyRankOne N)
    (hMq : LocallyRankOne (middle C σ q N))
    (hMp : LocallyRankOne (middle C σ p N)) :
    (SQ C σ q p N hN hMp).f ≫ (totalQuotientSwap C σ p q hne N).inv ≫
        (SQ C σ p q N hN hMq).g =
      GenericPairedKernelSwap.crossRestriction q.val p.val N := by
  rw [totalQuotientSwap_inv]
  exact supportedFiltration_swap_cross C σ q p hne.symm N hN hMp hMq

end ArithCoh.Archimedean.ComplexPointInsertion.ActualSupportedQuotientSwap
