module

public import RequestProject.PNSerreDuality.Multiplication
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.GroupWithZero.Regular

/-!
# Actual Cartier multiplication and restriction quotient on projective space

A section of the existing projective twist gives the actual multiplication
map `O(-d) → O`. Its monomorphism is proved from regular actual chart coefficients.
The restriction object is its sheaf
cokernel, and the resulting sheaf row is short exact. No determinant comparison,
monomorphism, or exact row is an input.

This is one Cartier restriction. A proper intersection of two divisors and its
finite coordinate algebra are additional geometric constructions.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Projective ArithCoh.PNSerre

namespace ArithCoh.Mumford.SurfaceCartierRestriction

variable (R : Type) [CommRing R] (N : ℕ) {d : ℤ}

/-- Regularity of the actual chart coefficients on every open, including empty opens. -/
def RegularChartSection (s : Γ(PNTwist R N d, ⊤)) : Prop :=
  ∀ (W : (space R N).Opens) (i : Fin (N + 1)),
    IsRegular (((PNTwist R N d).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s).1 i)

/-- Actual multiplication into `O(0)`, proved mono by cancellation in actual local frames. -/
theorem globalSectionMul_mono_of_regular
    (s : Γ(PNTwist R N d, ⊤)) (hs : RegularChartSection R N s) :
    Mono (globalSectionMul R N (add_neg_cancel d) s) := by
  apply (SheafOfModules.forget _).mono_of_mono_map
  apply PresheafOfModules.mono_of_injective
  intro W t t' h
  apply ChartSec.ext'
  intro i
  apply (hs W.unop i).left
  exact congrArg (fun z => z.1 i) h

/-- The actual Cartier multiplication map lands in the actual structure-module sheaf. -/
def cartierMultiplication (s : Γ(PNTwist R N d, ⊤)) :
    PNTwist R N (-d) ⟶ SheafOfModules.unit (space R N).ringCatSheaf :=
  globalSectionMul R N (add_neg_cancel d) s ≫ (PNTwist_zero_iso R N).hom

/-- Regular actual coefficients give an actual monomorphism into the structure sheaf. -/
theorem cartierMultiplication_mono_of_regular
    (s : Γ(PNTwist R N d, ⊤)) (hs : RegularChartSection R N s) :
    Mono (cartierMultiplication R N s) := by
  letI := globalSectionMul_mono_of_regular R N s hs
  dsimp [cartierMultiplication]
  infer_instance

/-- The actual restriction quotient sheaf, formed as a categorical sheaf cokernel. -/
def cartierQuotient (s : Γ(PNTwist R N d, ⊤)) : (space R N).Modules :=
  cokernel (cartierMultiplication R N s)

/-- The actual sheaf row `O(-d) → O → O/s` contains the genuine multiplication map. -/
def cartierRestrictionRow (s : Γ(PNTwist R N d, ⊤)) :
    ShortComplex ((space R N).Modules) :=
  ShortComplex.cokernelSequence (cartierMultiplication R N s)

/-- Exactness is produced from the actual cokernel and the chartwise monomorphism proof. -/
theorem cartierRestrictionRow_shortExact_of_regular
    (s : Γ(PNTwist R N d, ⊤)) (hs : RegularChartSection R N s) :
    (cartierRestrictionRow R N s).ShortExact := by
  refine { exact := ShortComplex.cokernelSequence_exact _
           mono_f := ?_
           epi_g := ?_ }
  · change Mono (cartierMultiplication R N s)
    exact cartierMultiplication_mono_of_regular R N s hs
  · change Epi (cokernel.π (cartierMultiplication R N s))
    infer_instance

end ArithCoh.Mumford.SurfaceCartierRestriction
