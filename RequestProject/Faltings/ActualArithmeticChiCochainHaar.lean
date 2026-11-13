module

public import RequestProject.Faltings.ActualArithmeticChiCanonicalSections
public import RequestProject.Faltings.ActualArithmeticChiBoundaryVolume
public import Mathlib.LinearAlgebra.Basis.Prod

/-! Internal calculation for the original arithmetic RR application.
The realizations of the two cochain terms are constructed from the actual
integral cohomology rows. No volume identity or torsion correction is supplied.
This file alone is not the original point-metric attachment or RR. -/

@[expose] public section
noncomputable section
open MeasureTheory Module

namespace ArithCoh.Faltings.ActualRR

private theorem cochain_span_prod_basis
    {E F ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Basis ι ℝ E) (c : Basis κ ℝ F) :
    Submodule.span ℤ (Set.range (b.prod c)) =
      (Submodule.span ℤ (Set.range b)).prod (Submodule.span ℤ (Set.range c)) := by
  rw [show Set.range (b.prod c) =
    (LinearMap.inl ℝ E F) '' Set.range b ∪
      (LinearMap.inr ℝ E F) '' Set.range c by
        rw [show (b.prod c : ι ⊕ κ → E × F) =
          Sum.elim (LinearMap.inl ℝ E F ∘ b) (LinearMap.inr ℝ E F ∘ c) from
            funext (Basis.prod_apply b c), Set.Sum.elim_range, Set.range_comp, Set.range_comp]]
  exact LinearMap.span_inl_union_inr

private theorem cochain_fundamentalDomain_prod
    {E F ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Basis ι ℝ E) (c : Basis κ ℝ F) :
    ZSpan.fundamentalDomain (b.prod c) =
      ZSpan.fundamentalDomain b ×ˢ ZSpan.fundamentalDomain c := by
  ext x
  simp only [ZSpan.mem_fundamentalDomain, Set.mem_prod, Sum.forall,
    Basis.prod_repr_inl, Basis.prod_repr_inr]

private theorem cochain_covolume_prod
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (A : Submodule ℤ E) (B : Submodule ℤ F)
    [DiscreteTopology A] [IsZLattice ℝ A]
    [DiscreteTopology B] [IsZLattice ℝ B]
    (μ : Measure E) (ν : Measure F)
    [Measure.IsAddHaarMeasure μ] [Measure.IsAddHaarMeasure ν] :
    ZLattice.covolume (A.prod B) (μ.prod ν) =
      ZLattice.covolume A μ * ZLattice.covolume B ν := by
  classical
  let b := (Module.Free.chooseBasis ℤ A).ofZLatticeBasis ℝ
  let c := (Module.Free.chooseBasis ℤ B).ofZLatticeBasis ℝ
  have hb : Submodule.span ℤ (Set.range b) = A :=
    (Module.Free.chooseBasis ℤ A).ofZLatticeBasis_span ℝ
  have hc : Submodule.span ℤ (Set.range c) = B :=
    (Module.Free.chooseBasis ℤ B).ofZLatticeBasis_span ℝ
  have hp : Submodule.span ℤ (Set.range (b.prod c)) = A.prod B := by
    rw [cochain_span_prod_basis, hb, hc]
  have hA : ZLattice.covolume A μ = μ.real (ZSpan.fundamentalDomain b) :=
    ZLattice.covolume_eq_measure_fundamentalDomain A μ
      (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ A) μ)
  have hB : ZLattice.covolume B ν = ν.real (ZSpan.fundamentalDomain c) :=
    ZLattice.covolume_eq_measure_fundamentalDomain B ν
      (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ B) ν)
  rw [← hp, ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (ZSpan.isAddFundamentalDomain (b.prod c) (μ.prod ν)), hA, hB,
    cochain_fundamentalDomain_prod, measureReal_prod_prod]

section ActualRows

variable {R P0 P1 : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [Module.Finite R P1] [Module.Projective R P1] (d : P0 →ₗ[R] P1)
  {E0 EB E1 : Type*}
  [NormedAddCommGroup E0] [NormedSpace ℝ E0] [FiniteDimensional ℝ E0]
  [MeasurableSpace E0] [BorelSpace E0]
  [NormedAddCommGroup EB] [InnerProductSpace ℝ EB] [FiniteDimensional ℝ EB]
  [MeasurableSpace EB] [BorelSpace EB]
  [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
  [MeasurableSpace E1] [BorelSpace E1]
  (j0 : LinearMap.ker d →ₗ[ℤ] E0)
  (jB : saturatedBoundaries d →ₗ[ℤ] EB)
  (j1 : integralH1Free d →ₗ[ℤ] E1)

/-- Literal realization of P0 through its constructed integral row. The
boundary enters the saturation by the actual inclusion, not by an isomorphism. -/
def actualZeroCochainRealization : P0 →ₗ[ℤ] E0 × EB :=
  (j0.prodMap (jB ∘ₗ (actualBoundaryInclusion d).restrictScalars ℤ)) ∘ₗ
    (((cohomologyKernelRow d).split (actualKernelRowSection d)).symm.restrictScalars ℤ).toLinearMap

/-- Literal realization of P1 through its constructed integral row. -/
def actualOneCochainRealization : P1 →ₗ[ℤ] EB × E1 :=
  (jB.prodMap j1) ∘ₗ
    (((cohomologyFreeRow d).split (actualFreeRowSection d)).symm.restrictScalars ℤ).toLinearMap

private theorem actualBoundaryInclusion_range :
    LinearMap.range ((actualBoundaryInclusion d).restrictScalars ℤ) =
      integralBoundarySublattice d := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact b.2
  · intro hx
    exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩

/-- The two displayed factors are exactly the image of the actual cochain
module. This is proved from the row map, not assumed as a lattice decomposition. -/
theorem actualZeroCochainRealization_range :
    LinearMap.range (actualZeroCochainRealization d j0 jB) =
      (LinearMap.range j0).prod (embeddedBoundaries d jB) := by
  rw [actualZeroCochainRealization, LinearMap.range_comp_of_range_eq_top _
    (LinearEquiv.range _), LinearMap.range_prodMap, LinearMap.range_comp,
    actualBoundaryInclusion_range]
  rfl

theorem actualOneCochainRealization_range :
    LinearMap.range (actualOneCochainRealization d jB j1) =
      (embeddedSaturatedBoundaries d jB).prod (LinearMap.range j1) := by
  rw [actualOneCochainRealization, LinearMap.range_comp_of_range_eq_top _
    (LinearEquiv.range _), LinearMap.range_prodMap]
  rfl

variable [DiscreteTopology (LinearMap.range j0)] [IsZLattice ℝ (LinearMap.range j0)]
  [DiscreteTopology (LinearMap.range j1)] [IsZLattice ℝ (LinearMap.range j1)]
  [DiscreteTopology (embeddedBoundaries d jB)] [IsZLattice ℝ (embeddedBoundaries d jB)]
  [DiscreteTopology (embeddedSaturatedBoundaries d jB)]
  [IsZLattice ℝ (embeddedSaturatedBoundaries d jB)]
  (μ0 : Measure E0) (μ1 : Measure E1)
  [Measure.IsAddHaarMeasure μ0] [Measure.IsAddHaarMeasure μ1]

/-- Exact actual cochain/cohomology Haar calculation. Both H1-free and its
torsion remain. There is no determinant or metric compatibility premise. -/
theorem actualCochainHaar_eq_cohomology (hjB : Function.Injective jB) :
    -Real.log (ZLattice.covolume (LinearMap.range
        (actualZeroCochainRealization d j0 jB)) (μ0.prod volume)) +
      Real.log (ZLattice.covolume (LinearMap.range
        (actualOneCochainRealization d jB j1)) (volume.prod μ1)) =
      -Real.log (ZLattice.covolume (LinearMap.range j0) μ0) +
        Real.log (ZLattice.covolume (LinearMap.range j1) μ1) -
          Real.log (Nat.card (integralH1Torsion d) : ℝ) := by
  rw [actualZeroCochainRealization_range, actualOneCochainRealization_range,
    cochain_covolume_prod, cochain_covolume_prod,
    Real.log_mul (ZLattice.covolume_ne_zero (LinearMap.range j0) μ0)
      (ZLattice.covolume_ne_zero (embeddedBoundaries d jB) volume),
    Real.log_mul (ZLattice.covolume_ne_zero (embeddedSaturatedBoundaries d jB) volume)
      (ZLattice.covolume_ne_zero (LinearMap.range j1) μ1)]
  have ht := actualBoundary_log_covolume d jB hjB
  linarith

end ActualRows
end ArithCoh.Faltings.ActualRR
