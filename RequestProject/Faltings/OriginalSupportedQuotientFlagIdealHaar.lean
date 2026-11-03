import RequestProject.Faltings.OriginalSupportedQuotientFlagIdeal
import RequestProject.Faltings.ActualArithmeticChiFinite
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! Rank-one Haar evaluation for the literal ideal image in the original
supported-H0 flag. The general ideal determinant formula is already checked
in CanonicalEmbedding.Basic; it is applied here to this exact image only. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open scoped TensorProduct nonZeroDivisors Classical
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- A unit structure on the actual coordinate image, not another ideal class representative. -/
def originalQuotientFlagIdealUnit
    (i : Fin (originalSupportedQDetData C E N hN).rank) : (Submodule (𝓞 K) K)ˣ :=
  (originalQuotientFlagIdeal_isUnit C E N hN i).unit

def originalQuotientFlagFractionalIdeal
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ActualRR.fractionalCoordinates (originalQuotientFlagIdealUnit C E N hN i)

theorem originalQuotientFlagFractionalIdeal_submodule
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    ((originalQuotientFlagFractionalIdeal C E N hN i : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K) = originalQuotientFlagIdeal C E N hN i :=
  (originalQuotientFlagIdeal_isUnit C E N hN i).unit_spec

/-- This Haar lattice is precisely the mixed image of the actual flag quotient ideal. -/
theorem originalQuotientFlagIdealLattice_mem
    (i : Fin (originalSupportedQDetData C E N hN).rank) (z : mixedEmbedding.mixedSpace K) :
    z ∈ mixedEmbedding.idealLattice K (originalQuotientFlagFractionalIdeal C E N hN i) ↔
      ∃ x : K, x ∈ originalQuotientFlagIdeal C E N hN i ∧ mixedEmbedding K x = z := by
  rw [mixedEmbedding.mem_idealLattice]
  change (∃ x : K, x ∈
    ((originalQuotientFlagFractionalIdeal C E N hN i : FractionalIdeal (𝓞 K)⁰ K) :
      Submodule (𝓞 K) K) ∧ mixedEmbedding K x = z) ↔ _
  rw [originalQuotientFlagFractionalIdeal_submodule]

/-- Exact rank-one finite norm factor in the actual coordinate-flag Haar row. -/
theorem originalQuotientFlagIdealHaar
    (i : Fin (originalSupportedQDetData C E N hN).rank) :
    ZLattice.covolume
        (mixedEmbedding.idealLattice K (originalQuotientFlagFractionalIdeal C E N hN i)) volume =
      (FractionalIdeal.absNorm
        (originalQuotientFlagFractionalIdeal C E N hN i : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
          ZLattice.covolume (mixedEmbedding.integerLattice K) volume := by
  let I := originalQuotientFlagFractionalIdeal C E N hN i
  let e : (Module.Free.ChooseBasisIndex ℤ I) ≃ (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) := by
    refine Fintype.equivOfCardEq ?_
    rw [← finrank_eq_card_chooseBasisIndex, ← finrank_eq_card_chooseBasisIndex,
      fractionalIdeal_rank]
  change ZLattice.covolume (mixedEmbedding.idealLattice K I) volume =
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
      ZLattice.covolume (mixedEmbedding.integerLattice K) volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (mixedEmbedding.fundamentalDomain_idealLattice K I),
    ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (mixedEmbedding.fundamentalDomain_integerLattice K),
    ← ZSpan.fundamentalDomain_reindex (mixedEmbedding.fractionalIdealLatticeBasis K I) e,
    ZSpan.measureReal_fundamentalDomain
      ((mixedEmbedding.fractionalIdealLatticeBasis K I).reindex e) volume
      (mixedEmbedding.latticeBasis K)]
  rw [show (mixedEmbedding.fractionalIdealLatticeBasis K I).reindex e =
      (mixedEmbedding K) ∘ (basisOfFractionalIdeal K I) ∘ e.symm by
    ext1
    simp only [Basis.coe_reindex, Function.comp_apply,
      mixedEmbedding.fractionalIdealLatticeBasis_apply]]
  rw [mixedEmbedding.det_basisOfFractionalIdeal_eq_norm]

#print axioms originalQuotientFlagFractionalIdeal_submodule
#print axioms originalQuotientFlagIdealLattice_mem
#print axioms originalQuotientFlagIdealHaar
end ArithCoh.Faltings.RiemannRochConstruction
