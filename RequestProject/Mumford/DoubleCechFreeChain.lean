module

public import RequestProject.Mumford.DoubleCechFreeResolution
public import Mathlib.Algebra.Homology.Augment

/-! The actual free rectangle boundaries form a double chain complex. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.PNSerre

namespace ArithCoh.Mumford.DoubleCechFreeChain

open DoubleCechFreeResolution
universe u
variable {X : TopCat.{u}} {ι κ : Type u}
  [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ]
  (O : OpenSys X ι) (V : OpenSys X κ)

theorem horizontalBoundary_squared (p q : ℕ) :
    horizontalBoundary O V (p + 1) q ≫ horizontalBoundary O V p q = 0 := by
  apply (freeToCoch O V (freeTerm O V p q) (p + 2) q).injective
  rw [map_zero, freeToCoch_horizontal]
  have h : freeToCoch O V (freeTerm O V p q) (p + 1) q
      (horizontalBoundary O V p q) =
    (horizontalDifferentialSystemMap O V (freeTerm O V p q) p).concentrated (q + 1)
      (freeToCoch O V (freeTerm O V p q) p q (𝟙 _)) := by
    simpa only [Category.comp_id] using
      freeToCoch_horizontal O V (freeTerm O V p q) p q (𝟙 _)
  rw [h]
  apply Subtype.ext
  funext J
  apply Subtype.ext
  exact (horizontalSystem O V (freeTerm O V p q) J).d_d _

theorem verticalBoundary_squared (p q : ℕ) :
    verticalBoundary O V p (q + 1) ≫ verticalBoundary O V p q = 0 := by
  apply (freeToCoch O V (freeTerm O V p q) p (q + 2)).injective
  rw [map_zero, freeToCoch_vertical]
  have h : freeToCoch O V (freeTerm O V p q) p (q + 1)
      (verticalBoundary O V p q) =
    concentratedDifferential (verticalSystem O V (freeTerm O V p q) p) (q + 1)
      (freeToCoch O V (freeTerm O V p q) p q (𝟙 _)) := by
    simpa only [Category.comp_id] using
      freeToCoch_vertical O V (freeTerm O V p q) p q (𝟙 _)
  rw [h]
  apply Subtype.ext
  exact (verticalSystem O V (freeTerm O V p q) p).d_d _

/-- Both face orders are the same actual rectangle restriction. -/
theorem boundaries_commute (p q : ℕ) :
    horizontalBoundary O V p (q + 1) ≫ verticalBoundary O V p q =
      verticalBoundary O V (p + 1) q ≫ horizontalBoundary O V p q := by
  apply (freeToCoch O V (freeTerm O V p q) (p + 1) (q + 1)).injective
  rw [freeToCoch_horizontal, freeToCoch_vertical]
  have hv : freeToCoch O V (freeTerm O V p q) p (q + 1)
      (verticalBoundary O V p q) =
    concentratedDifferential (verticalSystem O V (freeTerm O V p q) p) (q + 1)
      (freeToCoch O V (freeTerm O V p q) p q (𝟙 _)) := by
    simpa only [Category.comp_id] using
      freeToCoch_vertical O V (freeTerm O V p q) p q (𝟙 _)
  have hh : freeToCoch O V (freeTerm O V p q) (p + 1) q
      (horizontalBoundary O V p q) =
    (horizontalDifferentialSystemMap O V (freeTerm O V p q) p).concentrated (q + 1)
      (freeToCoch O V (freeTerm O V p q) p q (𝟙 _)) := by
    simpa only [Category.comp_id] using
      freeToCoch_horizontal O V (freeTerm O V p q) p q (𝟙 _)
  rw [hv, hh]
  apply Subtype.ext
  exact (horizontalDifferentialSystemMap O V (freeTerm O V p q) p).comm_d _

def freeRow (p : ℕ) : ChainComplex (CechRes.Sh X) ℕ :=
  ChainComplex.of (freeTerm O V p) (verticalBoundary O V p)
    (verticalBoundary_squared O V p)

def freeHorizontalMap (p : ℕ) : freeRow O V (p + 1) ⟶ freeRow O V p :=
  ChainComplex.ofHom _ _ _ _ _ _ (horizontalBoundary O V p)
    (boundaries_commute O V p)

/-- A genuine double chain complex of actual free rectangle sheaves. -/
def freeBicomplex : HomologicalComplex₂ (CechRes.Sh X) (.down ℕ) (.down ℕ) :=
  ChainComplex.of (freeRow O V) (freeHorizontalMap O V)
    (fun p => by
      apply HomologicalComplex.Hom.ext
      funext q
      exact horizontalBoundary_squared O V p q)

end ArithCoh.Mumford.DoubleCechFreeChain
