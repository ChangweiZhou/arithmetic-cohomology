module

public import RequestProject.Archimedean.ComplexFibreBergmanPartitionIndependence
public import RequestProject.Archimedean.ComplexFibreCanonicalUnitPartition
public import RequestProject.Archimedean.ComplexFibreCompact
public import RequestProject.Archimedean.ComplexFibreHausdorff
public import RequestProject.Theta.Surface.FiniteDimensional

/-!
# M3 (G01), part 1: finite-dimensionality of the actual holomorphic one-forms

The finitely many frame charts of any finite frame partition form a
`FiniteHolAtlas` on the actual compact Hausdorff point space `X_σ`. Restricting
the coefficients of an actual (unit-corrected) holomorphic one-form to these
charts is an injective linear map into the junk-free holomorphic forms
`ArithCoh.Theta.holForms` of that atlas. The theta package proves
(`ArithCoh.Theta.holForms_finiteDimensional`) that the latter space is
finite-dimensional, hence so is the actual form space.

This replaces the finite-dimensionality route through the (unbuilt) Hodge/Serre
chain used by `ComplexFibreHolomorphicOneFormFinite`. The instances below have
names distinct from the ones there.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped ContDiff Manifold

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance arakelovAreaFinitePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Every actual frame transition lies in the holomorphic groupoid. -/
theorem complexFibreLineFrameChart_transition_mem_complexGroupoid (i j : I) :
    ArithCoh.Jorgenson.Degeneration.Conformal.transition φ i j ∈
      ArithCoh.Jorgenson.Degeneration.Plumbing.complexGroupoid := by
  obtain ⟨h1, h2⟩ := complexFibreLineFrameChart_transition_analyticOnNhd_both C σ hSmooth O i j
  apply mem_groupoid_of_pregroupoid.mpr
  refine ⟨?_, ?_⟩
  · simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
      using h1.contDiffOn_of_completeSpace (n := ∞)
  · simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
      using h2.contDiffOn_of_completeSpace (n := ∞)

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The finite holomorphic atlas formed by the frames of a finite partition. -/
def complexFibrePartitionHolAtlas :
    ArithCoh.Jorgenson.Surface.FiniteHolAtlas (ComplexRationalPoint C σ) where
  ι := P.frames
  fintype := inferInstance
  chart k := φ k.val
  cover p := by
    obtain ⟨i, hi, hp⟩ := P.cover p
    exact ⟨⟨i, hi⟩, hp⟩
  holo k l := complexFibreLineFrameChart_transition_mem_complexGroupoid C σ hSmooth k.val l.val

/-- Restriction of an actual form to the partition atlas. -/
def complexFibreFormsToPartitionHolForms :
    Forms →ₗ[ℂ] ArithCoh.Theta.holForms (complexFibrePartitionHolAtlas C σ hSmooth P) where
  toFun w := ⟨fun k z => w.val k.val z, by
    refine ⟨fun k => (w.property.1 k.val).differentiableOn, fun k z hz => w.property.2.2 k.val z hz,
      fun k l z hz => ?_⟩
    rw [ArithCoh.Theta.canonicalCocycle_coeff_of_mem _ hz, mul_comm]
    exact w.property.2.1 k.val l.val z hz⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem complexFibreFormsToPartitionHolForms_injective :
    Function.Injective (complexFibreFormsToPartitionHolForms C σ hSmooth P) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have h0 : ∀ k : P.frames, ∀ z, w.val k.val z = 0 := fun k z =>
    congrFun (congrFun (congrArg Subtype.val hw) k) z
  refine Subtype.ext (funext fun i => funext fun z => ?_)
  change w.val i z = 0
  by_cases hz : z ∈ (φ i).target
  · obtain ⟨k, hk, hks⟩ := P.cover ((φ i).symm z)
    have hsrc : z ∈ ((φ i).symm.trans (φ k)).source := ⟨hz, hks⟩
    rw [w.property.2.1 i k z hsrc, h0 ⟨k, hk⟩, zero_mul]
  · exact w.property.2.2 i z hz

/-- **Finite-dimensionality of the actual holomorphic one-forms**, from the
theta package's finite-dimensionality theorem on a finite holomorphic atlas. -/
theorem complexFibreUnitCorrectedHolomorphicOneForms_finiteDimensional_ofTheta :
    FiniteDimensional ℂ Forms := by
  letI : CompactSpace (ComplexRationalPoint C σ) := complexRationalPoint_compactSpace C σ
  letI : T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ
  haveI := ArithCoh.Theta.holForms_finiteDimensional
    (complexFibrePartitionHolAtlas C σ hSmooth (complexFibreCanonicalUnitPartition C σ hSmooth))
  exact Module.Finite.of_injective _
    (complexFibreFormsToPartitionHolForms_injective C σ hSmooth
      (complexFibreCanonicalUnitPartition C σ hSmooth))

instance complexFibreUnitCorrectedHolomorphicOneForms_finiteDimensional_theta :
    FiniteDimensional ℂ Forms :=
  complexFibreUnitCorrectedHolomorphicOneForms_finiteDimensional_ofTheta C σ hSmooth

instance complexFibreHolomorphicOneFormEnergySection_finiteDimensional_theta
    (Q : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)) :
    FiniteDimensional ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth Q) :=
  Module.Finite.equiv (complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth Q)

end ArithCoh.Archimedean
