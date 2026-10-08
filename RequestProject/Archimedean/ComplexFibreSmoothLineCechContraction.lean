module

public import RequestProject.Archimedean.ComplexFibreSmoothLineCechPrimitive
public import RequestProject.Archimedean.ComplexFibreSmoothPartitions
public import RequestProject.Archimedean.ComplexFibreAdditiveDolbeault
public import RequestProject.SheafCohomology.CompactCechCriterion
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# An actual finite Čech contraction for smooth line coefficients

Every finite analytic-open cover admits the genuine smooth partition constructed
on the actual compact complex fibre. Multiplication followed by the supported
zero-extension gives the explicit primitive `b i = - ∑ j, extend (ρ j) (c i j)`.
The cocycle identity is checked in the unchanged coefficient charts. Compactness
then supplies vanishing of actual derived first cohomology, not merely of a
chosen Čech complex.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.SheafCoh
open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance smoothLineCechPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Every finite analytic-open cover has trivial degree-one Čech cocycles for
the actual additive sheaf of smooth line coefficients. -/
theorem complexFibreSmoothLineZero_cechH1Trivial {ι : Type} [Fintype ι]
    (U : ι → Opens (ComplexRationalPoint C σ)) (hU : (⨆ i, U i) = ⊤) :
    CechH1Trivial (X := TopCat.of (ComplexRationalPoint C σ))
      (complexFibreSmoothLineZeroAdditiveSheaf C σ hSmooth L) U := by
  classical
  letI := complexFibreChartedSpace C σ hSmooth
  obtain ⟨ρ, hs⟩ := complexFibre_exists_smoothPartition C σ hSmooth U hU
  have hρ (j : ι) : ComplexFibreFrameSmoothWeight C σ hSmooth L (ρ j) :=
    complexFibre_contMDiff_frame_pullback C σ hSmooth L (ρ j) (ρ j).contMDiff
  have hSum (x : ComplexRationalPoint C σ) : ∑ j, ρ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ x)
  intro c hc
  exact ⟨complexFibreSmoothLineCechPrimitive C σ hSmooth L U (fun j => ρ j) hρ hs c,
    complexFibreSmoothLineCechPrimitive_coboundary C σ hSmooth L U
      (fun j => ρ j) hρ hs hSum c hc⟩

/-- The actual small analytic site has the canonical Grothendieck abelian
category of additive sheaves, obtained from ordinary integer modules. This
provides genuine injective resolutions and Ext with no geometric assumption. -/
instance complexFibreAdditiveSheaves_isGrothendieckAbelian :
    IsGrothendieckAbelian.{0}
      (Sheaf (Opens.grothendieckTopology (ComplexRationalPoint C σ)) AddCommGrpCat) := by
  letI : IsGrothendieckAbelian.{0} AddCommGrpCat :=
    IsGrothendieckAbelian.of_equivalence
      (forget₂ (ModuleCat ℤ) AddCommGrpCat).asEquivalence
  infer_instance

/-- Smooth line coefficients have vanishing genuine derived first cohomology
on the actual compact complex fibre. No acyclicity or injective-resolution
hypothesis is used. -/
theorem complexFibreSmoothLineZero_H1_subsingleton :
    Subsingleton ((complexFibreSmoothLineZeroAdditiveSheaf C σ hSmooth L).H' 1 ⊤) := by
  letI := complexRationalPoint_compactSpace C σ
  exact H1_top_subsingleton_of_finite_cover
    (X := TopCat.of (ComplexRationalPoint C σ))
    (complexFibreSmoothLineZeroAdditiveSheaf C σ hSmooth L)
    (fun U hU => complexFibreSmoothLineZero_cechH1Trivial C σ hSmooth L U hU)

end ArithCoh.Archimedean
